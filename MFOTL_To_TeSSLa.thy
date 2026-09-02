theory MFOTL_To_TeSSLa
  imports TeSSLa MFOTL_To_TeSSLa_Streams
begin

section \<open>The compiler mfotl2tessla as a function into TeSSLa syntax\<close>

text \<open>
  This theory defines the code generator of mfotl2tessla.py as a function from MFOTL
  formulas to TeSSLa specifications (the deep embedding of TeSSLa.thy), mirroring the
  compile_* methods of the Python class _CodeGen construct by construct, including the
  value-level lambda bodies (Set.fold, Set.map, List.get, ...), the fresh-name counter and
  the order in which definitions are emitted.  The theory MFOTL_To_TeSSLa_Streams provides
  the relational reference streams (tsl, t_root); here we prove that every model of the
  generated specification computes exactly the encodings of those streams, and hence, by
  the correctness theorems of the reference layer, the MFOTL semantics.

  Variable names in de Bruijn style are natural numbers; the compiler's column order
  (sorted variable names) is the sorted list of free variables.  Relation elements are
  TeSSLa values List[Int]; MFOTL event data are encoded as integers (the tool's signature
  check admits integer columns only).
\<close>

subsection \<open>Names, literals and encodings\<close>

abbreviation mf_ts :: tname where "mf_ts \<equiv> N ''mf_ts''"
abbreviation mf_eof :: tname where "mf_eof \<equiv> N ''mf_eof''"
abbreviation mf_tick :: tname where "mf_tick \<equiv> N ''mf_tick''"
abbreviation mf_v :: tname where "mf_v \<equiv> N ''mf_v''"
abbreviation mf_closed :: tname where "mf_closed \<equiv> N ''mf_closed''"
abbreviation mf_setout :: tname where "mf_setout \<equiv> N ''mf_setout''"
abbreviation mf_set :: tname where "mf_set \<equiv> N ''mf_set''"

definition pname :: "Formula.name \<Rightarrow> tname" where
  "pname p = N (''mf_p_'' @ String.explode p)"

text \<open>The variable names of the generated lambda bodies.\<close>

abbreviation v_s :: tname where "v_s \<equiv> N ''s''"
abbreviation v_acc :: tname where "v_acc \<equiv> N ''acc''"
abbreviation v_acc2 :: tname where "v_acc2 \<equiv> N ''acc2''"
abbreviation v_t :: tname where "v_t \<equiv> N ''t''"
abbreviation v_x :: tname where "v_x \<equiv> N ''x''"
abbreviation v_y :: tname where "v_y \<equiv> N ''y''"
abbreviation v_a :: tname where "v_a \<equiv> N ''a''"
abbreviation v_b :: tname where "v_b \<equiv> N ''b''"
abbreviation v_p :: tname where "v_p \<equiv> N ''p''"
abbreviation v_k :: tname where "v_k \<equiv> N ''k''"
abbreviation v_r :: tname where "v_r \<equiv> N ''r''"
abbreviation v_al :: tname where "v_al \<equiv> N ''al''"
abbreviation v_be :: tname where "v_be \<equiv> N ''be''"
abbreviation v_tau :: tname where "v_tau \<equiv> N ''tau''"
abbreviation v_pts :: tname where "v_pts \<equiv> N ''pts''"
abbreviation v_kept :: tname where "v_kept \<equiv> N ''kept''"
abbreviation v_kacc :: tname where "v_kacc \<equiv> N ''kacc''"
abbreviation v_e :: tname where "v_e \<equiv> N ''e''"
abbreviation v_e2 :: tname where "v_e2 \<equiv> N ''e2''"
abbreviation v_aacc :: tname where "v_aacc \<equiv> N ''aacc''"
abbreviation v_v :: tname where "v_v \<equiv> N ''v''"
abbreviation v_found :: tname where "v_found \<equiv> N ''found''"
abbreviation v_oacc :: tname where "v_oacc \<equiv> N ''oacc''"
abbreviation v_eo :: tname where "v_eo \<equiv> N ''eo''"

definition ed_int :: "event_data \<Rightarrow> int" where
  "ed_int d = (case d of EInt n \<Rightarrow> int_of_integer n | _ \<Rightarrow> 0)"

abbreviation lit_int :: "int \<Rightarrow> vexp" where "lit_int n \<equiv> Lit (VInt n)"
abbreviation lit_nat :: "nat \<Rightarrow> vexp" where "lit_nat n \<equiv> Lit (VInt (int n))"
abbreviation empty_set :: vexp where "empty_set \<equiv> Lit (VSet {||})"
abbreviation empty_list :: vexp where "empty_list \<equiv> Lit (VList [])"
abbreviation vtrue :: vexp where "vtrue \<equiv> Lit (VBool True)"
abbreviation vfalse :: vexp where "vfalse \<equiv> Lit (VBool False)"

text \<open>_list_expr and _tuple_from.\<close>

definition list_expr :: "vexp list \<Rightarrow> vexp" where
  "list_expr es = foldl ListAppend empty_list es"

definition idx :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "idx cs c = length (takeWhile (\<lambda>x. x \<noteq> c) cs)"

definition tuple_from :: "tname \<Rightarrow> nat list \<Rightarrow> vexp" where
  "tuple_from src is = list_expr (map (\<lambda>i. ListGet (Var src) (lit_nat i)) is)"

definition cols :: "Formula.formula \<Rightarrow> nat list" where
  "cols \<phi> = sorted_list_of_set (Formula.fv \<phi>)"

fun conj :: "vexp list \<Rightarrow> vexp" where
  "conj [] = vtrue"
| "conj [c] = c"
| "conj (c # cs) = VAnd c (conj cs)"

text \<open>_window_cond, for closed intervals: low <= delta (&& delta <= high).\<close>

definition window :: "\<I> \<Rightarrow> vexp \<Rightarrow> vexp" where
  "window I d = (case right I of \<infinity> \<Rightarrow> VGe d (lit_nat (left I))
     | enat r \<Rightarrow> VAnd (VGe d (lit_nat (left I))) (VLe d (lit_nat r)))"

subsection \<open>The compile_* methods\<close>

text \<open>compile_pred: arity guard, constant filters, repeated-variable equalities, and the
  projection to the sorted free variables read at their first positions.\<close>

definition first_pos :: "Formula.trm list \<Rightarrow> nat \<Rightarrow> nat" where
  "first_pos ts x = length (takeWhile (\<lambda>tm. tm \<noteq> Formula.Var x) ts)"

definition pred_conds :: "Formula.trm list \<Rightarrow> vexp list" where
  "pred_conds ts = VEq (ListSize (Var v_t)) (lit_nat (length ts)) #
     concat (map (\<lambda>k. case ts ! k of
         Formula.Const c \<Rightarrow> [VEq (ListGet (Var v_t) (lit_nat k)) (lit_int (ed_int c))]
       | Formula.Var x \<Rightarrow> (if first_pos ts x < k
           then [VEq (ListGet (Var v_t) (lit_nat k)) (ListGet (Var v_t) (lit_nat (first_pos ts x)))]
           else [])
       | _ \<Rightarrow> []) [0 ..< length ts])"

definition comp_pred :: "Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> nat list \<Rightarrow> sexp" where
  "comp_pred p ts cs = SLift [SMerge (SRef (pname p)) (SRef mf_tick)] [v_s]
     (SetFold (Var v_s) empty_set v_acc v_t
        (If (conj (pred_conds ts))
            (SetAdd (Var v_acc) (tuple_from v_t (map (first_pos ts) cs)))
            (Var v_acc)))"

text \<open>compile_eq: var = const is the constant singleton relation, const = const the 0-ary
  constant relation.\<close>

definition comp_eq :: "Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> sexp" where
  "comp_eq t1 t2 = (case (t1, t2) of
      (Formula.Var x, Formula.Const c) \<Rightarrow>
        SConst (SetAdd empty_set (list_expr [lit_int (ed_int c)])) (SRef mf_ts)
    | (Formula.Const c, Formula.Var x) \<Rightarrow>
        SConst (SetAdd empty_set (list_expr [lit_int (ed_int c)])) (SRef mf_ts)
    | (Formula.Const c, Formula.Const d) \<Rightarrow>
        SConst (if c = d then SetAdd empty_set empty_list else empty_set) (SRef mf_ts)
    | _ \<Rightarrow> SNil)"

text \<open>compile_closed_not.\<close>

definition comp_not :: "tname \<Rightarrow> sexp" where
  "comp_not sub = SLift [SRef sub] [v_s]
     (If (VEq (SetSize (Var v_s)) (lit_nat 0)) (SetAdd empty_set empty_list) empty_set)"

text \<open>compile_join, compile_antijoin, compile_or.\<close>

definition comp_join :: "tname \<Rightarrow> nat list \<Rightarrow> tname \<Rightarrow> nat list \<Rightarrow> sexp" where
  "comp_join l lc r rc = (let
      cs = sorted_list_of_set (set lc \<union> set rc);
      shared = filter (\<lambda>c. c \<in> set lc \<and> c \<in> set rc) cs;
      cond = (if shared = [] then vtrue else conj (map (\<lambda>c.
          VEq (ListGet (Var v_x) (lit_nat (idx lc c))) (ListGet (Var v_y) (lit_nat (idx rc c)))) shared));
      merged = list_expr (map (\<lambda>c. if c \<in> set lc then ListGet (Var v_x) (lit_nat (idx lc c))
          else ListGet (Var v_y) (lit_nat (idx rc c))) cs)
    in SLift [SRef l, SRef r] [v_a, v_b]
         (SetFold (Var v_a) empty_set v_acc v_x
            (SetFold (Var v_b) (Var v_acc) v_acc2 v_y
               (If cond (SetAdd (Var v_acc2) merged) (Var v_acc2)))))"

definition comp_antijoin :: "tname \<Rightarrow> nat list \<Rightarrow> tname \<Rightarrow> nat list \<Rightarrow> sexp" where
  "comp_antijoin l lc r rc = SLift [SRef l, SRef r] [v_a, v_b]
     (SetFold (Var v_a) empty_set v_acc v_x
        (If (SetContains (Var v_b) (tuple_from v_x (map (idx lc) rc)))
            (Var v_acc) (SetAdd (Var v_acc) (Var v_x))))"

definition comp_or :: "tname \<Rightarrow> tname \<Rightarrow> sexp" where
  "comp_or l r = SLift [SRef l, SRef r] [v_a, v_b] (SetUnion (Var v_a) (Var v_b))"

text \<open>compile_exists: projection to the kept columns.\<close>

definition comp_exists :: "tname \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> sexp" where
  "comp_exists sub sc keep = SLift [SRef sub] [v_s]
     (SetMap (Var v_s) v_t (tuple_from v_t (map (idx sc) keep)))"

text \<open>compile_prev.\<close>

definition comp_prev_all :: "tname \<Rightarrow> sexp" where
  "comp_prev_all sub = SMerge (SLast (SRef sub) (SRef mf_ts)) (SRef mf_tick)"

definition pts_def :: "tname \<Rightarrow> tname \<times> sexp" where
  "pts_def name = (Sfx name ''pts'',
     SMerge (SLast (SRef mf_ts) (SRef mf_ts)) (SConst (lit_int (- 1)) (SRef mf_ts)))"

definition comp_prev_metric :: "\<I> \<Rightarrow> tname \<Rightarrow> tname \<Rightarrow> sexp" where
  "comp_prev_metric I sub name = SLift
     [SMerge (SLast (SRef sub) (SRef mf_ts)) (SRef mf_tick), SRef (Sfx name ''pts''), SRef mf_ts]
     [v_p, v_pts, v_tau]
     (If (VAnd (VGe (Var v_pts) (lit_nat 0)) (window I (VSub (Var v_tau) (Var v_pts))))
         (Var v_p) empty_set)"

text \<open>compile_since, interval [0, oo): the recursion through _prev and _keep.\<close>

definition since_all_defs :: "bool \<Rightarrow> tname \<Rightarrow> tname \<Rightarrow> nat list \<Rightarrow> tname \<Rightarrow> nat list \<Rightarrow>
    (tname \<times> sexp) list" where
  "since_all_defs neg name al alc be bec = (let
      proj = tuple_from v_t (map (idx bec) alc);
      keep = (if neg then If (SetContains (Var v_a) proj) (Var v_acc) (SetAdd (Var v_acc) (Var v_t))
                     else If (SetContains (Var v_a) proj) (SetAdd (Var v_acc) (Var v_t)) (Var v_acc))
    in [(Sfx name ''prev'', SMerge (SLast (SRef name) (SRef mf_ts)) (SRef mf_tick)),
        (Sfx name ''keep'', SLift [SRef (Sfx name ''prev''), SRef al] [v_p, v_a]
           (SetFold (Var v_p) empty_set v_acc v_t keep)),
        (name, SLift [SRef be, SRef (Sfx name ''keep'')] [v_b, v_k] (SetUnion (Var v_b) (Var v_k)))])"

text \<open>compile_since, metric case: the anchor register (_anchor_prune, _anchor_add,
  _anchor_output).\<close>

definition anchor_prune :: "\<I> \<Rightarrow> vexp" where
  "anchor_prune I = (case right I of \<infinity> \<Rightarrow> vtrue
     | enat r \<Rightarrow> VLe (VSub (Var v_tau) (ListGet (Var v_e) (lit_nat 0))) (lit_nat r))"

definition anchor_add :: "\<I> \<Rightarrow> tname \<Rightarrow> vexp" where
  "anchor_add I target = (let add = SetAdd (Var target) (ListPrepend (Var v_tau) (Var v_v)) in
     case right I of enat _ \<Rightarrow> add
     | \<infinity> \<Rightarrow> If (SetFold (Var target) vfalse v_found v_e2
                     (VOr (Var v_found) (VEq (ListTail (Var v_e2)) (Var v_v))))
                  (Var target) add)"

definition anchor_output :: "tname \<Rightarrow> \<I> \<Rightarrow> tname \<times> sexp" where
  "anchor_output name I = (name, SLift [SRef (Sfx name ''reg''), SRef mf_ts] [v_r, v_tau]
     (SetFold (Var v_r) empty_set v_oacc v_eo
        (If (VGe (VSub (Var v_tau) (ListGet (Var v_eo) (lit_nat 0))) (lit_nat (left I)))
            (SetAdd (Var v_oacc) (ListTail (Var v_eo))) (Var v_oacc))))"

definition since_metric_defs :: "bool \<Rightarrow> tname \<Rightarrow> \<I> \<Rightarrow> tname \<Rightarrow> nat list \<Rightarrow> tname \<Rightarrow> nat list \<Rightarrow>
    (tname \<times> sexp) list" where
  "since_metric_defs neg name I al alc be bec = (let
      c = SetContains (Var v_al) (tuple_from v_e (map (\<lambda>c. idx bec c + 1) alc));
      cont = (if neg then VNot c else c)
    in [(Sfx name ''pv'', SMerge (SLast (SRef (Sfx name ''reg'')) (SRef mf_ts)) (SRef mf_tick)),
        (Sfx name ''reg'', SLift [SRef (Sfx name ''pv''), SRef al, SRef be, SRef mf_ts]
           [v_r, v_al, v_be, v_tau]
           (Let v_kept (SetFold (Var v_r) empty_set v_kacc v_e
                (If (VAnd (anchor_prune I) cont) (SetAdd (Var v_kacc) (Var v_e)) (Var v_kacc)))
              (SetFold (Var v_be) (Var v_kept) v_aacc v_v (anchor_add I v_aacc)))),
        anchor_output name I])"

subsection \<open>The recursive code generator\<close>

text \<open>
  comp c phi returns the stream name of phi, its column list, the updated fresh-name
  counter, and the emitted definitions in emission order.  As in _CodeGen, operands are
  compiled first (left before right) and the fresh name of the node is drawn afterwards.
\<close>

fun comp :: "nat \<Rightarrow> Formula.formula \<Rightarrow> tname \<times> nat list \<times> nat \<times> (tname \<times> sexp) list" where
  "comp c (Formula.Pred p ts) = (let n = Suc c; cs = cols (Formula.Pred p ts)
     in (F n, cs, n, [(F n, comp_pred p ts cs)]))"
| "comp c (Formula.Eq t1 t2) = (let n = Suc c
     in (F n, cols (Formula.Eq t1 t2), n, [(F n, comp_eq t1 t2)]))"
| "comp c (Formula.Neg \<phi>) = (let (sn, sc, c1, D) = comp c \<phi>; n = Suc c1
     in (F n, [], n, D @ [(F n, comp_not sn)]))"
| "comp c (Formula.Or \<phi> \<psi>) = (let (l, lc, c1, D1) = comp c \<phi>; (r, rc, c2, D2) = comp c1 \<psi>; n = Suc c2
     in (F n, lc, n, D1 @ D2 @ [(F n, comp_or l r)]))"
| "comp c (Formula.And \<phi> \<psi>) =
    (if is_neg \<psi> \<and> Formula.fv (un_neg \<psi>) \<noteq> {}
     then (let (l, lc, c1, D1) = comp c \<phi>; (r, rc, c2, D2) = comp c1 (un_neg \<psi>); n = Suc c2
           in (F n, lc, n, D1 @ D2 @ [(F n, comp_antijoin l lc r rc)]))
     else if is_neg \<phi> \<and> Formula.fv (un_neg \<phi>) \<noteq> {}
     then (let (l, lc, c1, D1) = comp c \<psi>; (r, rc, c2, D2) = comp c1 (un_neg \<phi>); n = Suc c2
           in (F n, lc, n, D1 @ D2 @ [(F n, comp_antijoin l lc r rc)]))
     else (let (l, lc, c1, D1) = comp c \<phi>; (r, rc, c2, D2) = comp c1 \<psi>; n = Suc c2
           in (F n, sorted_list_of_set (set lc \<union> set rc), n, D1 @ D2 @ [(F n, comp_join l lc r rc)])))"
| "comp c (Formula.Exists \<phi>) = (let (sn, sc, c1, D) = comp c \<phi>;
       keep = filter (\<lambda>x. x \<noteq> 0) sc; nc = map (\<lambda>x. x - 1) keep
     in if keep = sc then (sn, nc, c1, D)
        else (let n = Suc c1 in (F n, nc, n, D @ [(F n, comp_exists sn sc keep)])))"
| "comp c (Formula.Prev I \<phi>) = (let (sn, sc, c1, D) = comp c \<phi>; n = Suc c1
     in if I = all then (F n, sc, n, D @ [(F n, comp_prev_all sn)])
        else (F n, sc, n, D @ [pts_def (F n), (F n, comp_prev_metric I sn (F n))]))"
| "comp c (Formula.Since \<phi> I \<psi>) = (let
       neg = (is_neg \<phi> \<and> Formula.fv (un_neg \<phi>) \<noteq> {});
       (al, alc, c1, D1) = (if neg then comp c (un_neg \<phi>) else comp c \<phi>);
       (be, bec, c2, D2) = comp c1 \<psi>; n = Suc c2
     in (F n, bec, n, D1 @ D2 @ (if I = all then since_all_defs neg (F n) al alc be bec
                                  else since_metric_defs neg (F n) I al alc be bec)))"
| "comp c _ = (F 0, [], c, [])"

subsection \<open>compile_policy (phases 0 and 1)\<close>

text \<open>
  Header: the inputs mf_ts, mf_eof and one mf_p_<name> per predicate of the signature, and
  mf_tick.  Footer: the existential closure mf_closed (for open formulas), the boolean
  verdict mf_v, and the valuation output mf_set = filter(root, mf_v).  The constant string
  stream mf_cols, which only announces the column order, is not modeled.
\<close>

definition compile_policy :: "Formula.name list \<Rightarrow> Formula.formula \<Rightarrow> tspec" where
  "compile_policy preds \<phi> = (let
     (root, cs, c, D) = comp 0 \<phi>;
     closed = (mf_closed, SLift [SRef root] [v_s] (SetMap (Var v_s) v_t empty_list));
     vsrc = (if cs = [] then root else mf_closed);
     verdict = (mf_v, SLift [SRef vsrc] [v_s] (VGt (SetSize (Var v_s)) (lit_nat 0)));
     setout = (mf_setout, SFilter (SRef root) (SRef mf_v))
   in \<lparr> tins = [mf_ts, mf_eof] @ map pname preds,
        tdefs = (mf_tick, SConst empty_set (SRef mf_ts)) # D @
                (if cs = [] then [verdict] else [closed, verdict, setout]),
        touts = (mf_v, SRef mf_v) # (if cs = [] then [] else [(mf_set, SRef mf_setout), (mf_ts, SRef mf_ts)]) \<rparr>)"

subsection \<open>Encoding of traces and relations\<close>

definition is_int :: "event_data \<Rightarrow> bool" where
  "is_int d \<longleftrightarrow> (\<exists>n. d = EInt n)"

definition enc_list :: "event_data list \<Rightarrow> val" where
  "enc_list as = VList (map (\<lambda>d. VInt (ed_int d)) as)"

definition enc_tuple :: "nat list \<Rightarrow> tuple \<Rightarrow> val" where
  "enc_tuple cs w = VList (map (\<lambda>x. VInt (ed_int (the (w x)))) cs)"

definition enc_rel :: "nat list \<Rightarrow> trel \<Rightarrow> val" where
  "enc_rel cs R = VSet (Abs_fset (enc_tuple cs ` R))"

text \<open>
  The input environment produced by the trace converter: mf_ts carries the timestamps,
  mf_eof never fires (traces are infinite), and mf_p_<p> carries the encoded argument
  tuples of p, possibly omitting the event when the relation is empty.
\<close>

definition input_ok :: "Formula.trace \<Rightarrow> senv \<Rightarrow> bool" where
  "input_ok \<sigma> ins \<longleftrightarrow>
     (\<forall>t. ins mf_ts t = Some (VInt (int (\<tau> \<sigma> t)))) \<and>
     (\<forall>t. ins mf_eof t = None) \<and>
     (\<forall>p t. ins (pname p) t = Some (VSet (Abs_fset (enc_list ` pstream \<sigma> p t))) \<or>
            (pstream \<sigma> p t = {} \<and> ins (pname p) t = None))"

definition fin_trace :: "Formula.trace \<Rightarrow> bool" where
  "fin_trace \<sigma> \<longleftrightarrow> (\<forall>t. finite (\<Gamma> \<sigma> t))"

definition int_trace :: "Formula.trace \<Rightarrow> bool" where
  "int_trace \<sigma> \<longleftrightarrow> (\<forall>t e. e \<in> \<Gamma> \<sigma> t \<longrightarrow> (\<forall>d \<in> set (snd e). is_int d))"


section \<open>Correctness of the generated specifications\<close>

subsection \<open>Ticking streams and the degenerate signal lift\<close>

text \<open>
  Every stream the compiler defines has an event at every time-point, so slift is a
  pointwise lift and last(s, mf_ts) is the previous value.
\<close>

lemma fset_Abs_fset[simp]: "finite A \<Longrightarrow> fset (Abs_fset A) = A"
  by (rule Abs_fset_inverse) simp

definition ticks :: "tstream \<Rightarrow> bool" where
  "ticks s \<longleftrightarrow> (\<forall>t. s t \<noteq> None)"

lemma ticks_Some: "ticks s \<Longrightarrow> s t = Some (the (s t))"
  by (auto simp: ticks_def)

lemma sig_ticks[simp]:
  assumes "ticks s"
  shows "sig s t = s t"
  using assms[unfolded ticks_def, THEN spec, of t] by (auto simp: sig_def split: option.splits)

lemma last_before_0[simp]: "last_before s 0 = None"
  by (simp add: last_before_def)

lemma last_before_ticks[simp]:
  assumes "ticks s"
  shows "last_before s (Suc t) = s t"
proof -
  have "(GREATEST t'. t' < Suc t \<and> s t' \<noteq> None) = t"
    using assms by (intro Greatest_equality) (auto simp: ticks_def)
  then show ?thesis using assms by (auto simp: last_before_def ticks_def)
qed

lemma seval_SLift1:
  assumes "ticks (seval \<rho> s)"
  shows "seval \<rho> (SLift [s] [x] b) t = Some (veval (cenv(x := the (seval \<rho> s t))) b)"
  using assms by (auto simp: Let_def ticks_def)

lemma seval_SLift2:
  assumes "ticks (seval \<rho> s1)" "ticks (seval \<rho> s2)"
  shows "seval \<rho> (SLift [s1, s2] [x, y] b) t =
    Some (veval (cenv(y := the (seval \<rho> s2 t), x := the (seval \<rho> s1 t))) b)"
  using assms by (auto simp: Let_def ticks_def)

lemma seval_SLift3:
  assumes "ticks (seval \<rho> s1)" "ticks (seval \<rho> s2)" "ticks (seval \<rho> s3)"
  shows "seval \<rho> (SLift [s1, s2, s3] [x, y, z] b) t =
    Some (veval (cenv(z := the (seval \<rho> s3 t), y := the (seval \<rho> s2 t), x := the (seval \<rho> s1 t))) b)"
  using assms by (auto simp: Let_def ticks_def)

lemma seval_SLift4:
  assumes "ticks (seval \<rho> s1)" "ticks (seval \<rho> s2)" "ticks (seval \<rho> s3)" "ticks (seval \<rho> s4)"
  shows "seval \<rho> (SLift [s1, s2, s3, s4] [x, y, z, u] b) t =
    Some (veval (cenv(u := the (seval \<rho> s4 t), z := the (seval \<rho> s3 t), y := the (seval \<rho> s2 t),
                      x := the (seval \<rho> s1 t))) b)"
  using assms by (auto simp: Let_def ticks_def)

lemma seval_last_merge:
  assumes ts: "ticks (\<rho> mf_ts)" and x: "ticks (\<rho> x)"
  shows "seval \<rho> (SMerge (SLast (SRef x) (SRef mf_ts)) d) t = (if t = 0 then seval \<rho> d 0 else \<rho> x (t - 1))"
proof (cases t)
  case 0
  then show ?thesis by (auto split: option.splits)
next
  case (Suc t')
  then show ?thesis
    using ts[unfolded ticks_def, THEN spec, of "Suc t'"] x[unfolded ticks_def, THEN spec, of t']
      last_before_ticks[OF x, of t']
    by (auto split: option.splits)
qed

lemma model_def: "is_model ins S \<rho> \<Longrightarrow> (x, e) \<in> set (tdefs S) \<Longrightarrow> \<rho> x = seval \<rho> e"
  by (auto simp: is_model_def)

lemma model_in: "is_model ins S \<rho> \<Longrightarrow> x \<in> set (tins S) \<Longrightarrow> \<rho> x = ins x"
  by (auto simp: is_model_def)

subsection \<open>Well-formed relations and their encodings\<close>

definition wf_rel :: "nat list \<Rightarrow> trel \<Rightarrow> bool" where
  "wf_rel cs R \<longleftrightarrow> finite R \<and> (\<forall>w \<in> R. dom w = set cs \<and> (\<forall>x \<in> set cs. is_int (the (w x))))"

lemma ed_int_inj: "is_int d \<Longrightarrow> is_int d' \<Longrightarrow> ed_int d = ed_int d' \<Longrightarrow> d = d'"
  by (auto simp: is_int_def ed_int_def int_of_integer_inject)

lemma enc_tuple_inj:
  assumes "wf_rel cs R" "w \<in> R" "w' \<in> R" "enc_tuple cs w = enc_tuple cs w'"
  shows "w = w'"
proof
  fix x
  have d: "dom w = set cs" "dom w' = set cs" using assms(1-3) by (auto simp: wf_rel_def)
  show "w x = w' x"
  proof (cases "x \<in> set cs")
    case True
    have ints: "is_int (the (w x))" "is_int (the (w' x))"
      using assms(1-3) True by (auto simp: wf_rel_def)
    have "ed_int (the (w x)) = ed_int (the (w' x))"
      using assms(4) True unfolding enc_tuple_def by (auto simp: map_eq_conv)
    then have eq: "the (w x) = the (w' x)" by (rule ed_int_inj[OF ints])
    obtain a where a: "w x = Some a" using d(1) True by auto
    obtain b where b: "w' x = Some b" using d(2) True by auto
    show ?thesis using eq a b by simp
  next
    case False
    then have "w x = None" "w' x = None" using d by (auto simp: dom_def)
    then show ?thesis by simp
  qed
qed

lemma enc_rel_mem:
  assumes "wf_rel cs R"
  shows "enc_tuple cs w |\<in>| vset (enc_rel cs R) \<longleftrightarrow> (\<exists>w' \<in> R. enc_tuple cs w = enc_tuple cs w')"
  using assms by (auto simp: enc_rel_def wf_rel_def)

lemma vset_enc_rel: "wf_rel cs R \<Longrightarrow> fset (vset (enc_rel cs R)) = enc_tuple cs ` R"
  by (simp add: enc_rel_def wf_rel_def)

lemma enc_rel_eq:
  assumes "wf_rel cs R" "wf_rel cs R'"
  shows "enc_rel cs R = enc_rel cs R' \<longleftrightarrow> R = R'"
proof
  assume e: "enc_rel cs R = enc_rel cs R'"
  have fin: "finite (enc_tuple cs ` R)" "finite (enc_tuple cs ` R')"
    using assms by (auto simp: wf_rel_def)
  have "Abs_fset (enc_tuple cs ` R) = Abs_fset (enc_tuple cs ` R')"
    using e by (simp add: enc_rel_def)
  then have img: "enc_tuple cs ` R = enc_tuple cs ` R'"
    using fin by (metis fset_Abs_fset)
  have wfU: "wf_rel cs (R \<union> R')"
  proof -
    have "dom w = set cs \<and> (\<forall>x\<in>set cs. is_int (the (w x)))" if "w \<in> R \<union> R'" for w
      using that assms[unfolded wf_rel_def, THEN conjunct2] by (elim UnE) (drule bspec, assumption, assumption)+
    then show ?thesis
      using assms unfolding wf_rel_def by (intro conjI ballI) auto
  qed
  show "R = R'"
  proof (intro set_eqI iffI)
    fix w assume w: "w \<in> R"
    then obtain w' where w': "w' \<in> R'" "enc_tuple cs w = enc_tuple cs w'"
      using img by (auto simp: image_iff)
    then have "w = w'" using enc_tuple_inj[OF wfU, of w w'] w by blast
    then show "w \<in> R'" using w'(1) by simp
  next
    fix w assume w: "w \<in> R'"
    then obtain w' where w': "w' \<in> R" "enc_tuple cs w = enc_tuple cs w'"
      using img by (auto simp: image_iff)
    then have "w = w'" using enc_tuple_inj[OF wfU, of w w'] w by blast
    then show "w \<in> R" using w'(1) by simp
  qed
qed simp

subsection \<open>Free variables of value expressions\<close>

primrec vfv :: "vexp \<Rightarrow> tname set" where
  "vfv (Lit v) = {}"
| "vfv (Var x) = {x}"
| "vfv (If c a b) = vfv c \<union> vfv a \<union> vfv b"
| "vfv (VAnd a b) = vfv a \<union> vfv b"
| "vfv (VOr a b) = vfv a \<union> vfv b"
| "vfv (VEq a b) = vfv a \<union> vfv b"
| "vfv (VLe a b) = vfv a \<union> vfv b"
| "vfv (VLt a b) = vfv a \<union> vfv b"
| "vfv (VGe a b) = vfv a \<union> vfv b"
| "vfv (VGt a b) = vfv a \<union> vfv b"
| "vfv (VAdd a b) = vfv a \<union> vfv b"
| "vfv (VSub a b) = vfv a \<union> vfv b"
| "vfv (ListGet a b) = vfv a \<union> vfv b"
| "vfv (ListAppend a b) = vfv a \<union> vfv b"
| "vfv (ListPrepend a b) = vfv a \<union> vfv b"
| "vfv (SetAdd a b) = vfv a \<union> vfv b"
| "vfv (SetContains a b) = vfv a \<union> vfv b"
| "vfv (SetUnion a b) = vfv a \<union> vfv b"
| "vfv (SetMinus a b) = vfv a \<union> vfv b"
| "vfv (VNot a) = vfv a"
| "vfv (ListSize a) = vfv a"
| "vfv (ListTail a) = vfv a"
| "vfv (SetSize a) = vfv a"
| "vfv (SetMap s x body) = vfv s \<union> (vfv body - {x})"
| "vfv (SetFold s z acc x body) = vfv s \<union> vfv z \<union> (vfv body - {acc, x})"
| "vfv (Tup es) = \<Union> (set (map vfv es))"
| "vfv (Proj i a) = vfv a"
| "vfv (Let x e b) = vfv e \<union> (vfv b - {x})"

lemma veval_cong:
  assumes "\<And>y. y \<in> vfv e \<Longrightarrow> E y = E' y"
  shows "veval E e = veval E' e"
  using assms
proof (induct e arbitrary: E E')
  case (Lit v)
  then show ?case by simp
next
  case (Var x)
  then show ?case by simp
next
  case (If c a b)
  have 1: "veval E c = veval E' c" by (rule If.hyps(1)) (use If.prems in auto)
  have 2: "veval E a = veval E' a" by (rule If.hyps(2)) (use If.prems in auto)
  have 3: "veval E b = veval E' b" by (rule If.hyps(3)) (use If.prems in auto)
  show ?case by (simp add: 1 2 3)
next
  case (VAnd a b)
  have 1: "veval E a = veval E' a" by (rule VAnd.hyps(1)) (use VAnd.prems in auto)
  have 2: "veval E b = veval E' b" by (rule VAnd.hyps(2)) (use VAnd.prems in auto)
  show ?case by (simp add: 1 2)
next
  case (VOr a b)
  have 1: "veval E a = veval E' a" by (rule VOr.hyps(1)) (use VOr.prems in auto)
  have 2: "veval E b = veval E' b" by (rule VOr.hyps(2)) (use VOr.prems in auto)
  show ?case by (simp add: 1 2)
next
  case (VEq a b)
  have 1: "veval E a = veval E' a" by (rule VEq.hyps(1)) (use VEq.prems in auto)
  have 2: "veval E b = veval E' b" by (rule VEq.hyps(2)) (use VEq.prems in auto)
  show ?case by (simp add: 1 2)
next
  case (VLe a b)
  have 1: "veval E a = veval E' a" by (rule VLe.hyps(1)) (use VLe.prems in auto)
  have 2: "veval E b = veval E' b" by (rule VLe.hyps(2)) (use VLe.prems in auto)
  show ?case by (simp add: 1 2)
next
  case (VLt a b)
  have 1: "veval E a = veval E' a" by (rule VLt.hyps(1)) (use VLt.prems in auto)
  have 2: "veval E b = veval E' b" by (rule VLt.hyps(2)) (use VLt.prems in auto)
  show ?case by (simp add: 1 2)
next
  case (VGe a b)
  have 1: "veval E a = veval E' a" by (rule VGe.hyps(1)) (use VGe.prems in auto)
  have 2: "veval E b = veval E' b" by (rule VGe.hyps(2)) (use VGe.prems in auto)
  show ?case by (simp add: 1 2)
next
  case (VGt a b)
  have 1: "veval E a = veval E' a" by (rule VGt.hyps(1)) (use VGt.prems in auto)
  have 2: "veval E b = veval E' b" by (rule VGt.hyps(2)) (use VGt.prems in auto)
  show ?case by (simp add: 1 2)
next
  case (VAdd a b)
  have 1: "veval E a = veval E' a" by (rule VAdd.hyps(1)) (use VAdd.prems in auto)
  have 2: "veval E b = veval E' b" by (rule VAdd.hyps(2)) (use VAdd.prems in auto)
  show ?case by (simp add: 1 2)
next
  case (VSub a b)
  have 1: "veval E a = veval E' a" by (rule VSub.hyps(1)) (use VSub.prems in auto)
  have 2: "veval E b = veval E' b" by (rule VSub.hyps(2)) (use VSub.prems in auto)
  show ?case by (simp add: 1 2)
next
  case (ListGet a b)
  have 1: "veval E a = veval E' a" by (rule ListGet.hyps(1)) (use ListGet.prems in auto)
  have 2: "veval E b = veval E' b" by (rule ListGet.hyps(2)) (use ListGet.prems in auto)
  show ?case by (simp add: 1 2)
next
  case (ListAppend a b)
  have 1: "veval E a = veval E' a" by (rule ListAppend.hyps(1)) (use ListAppend.prems in auto)
  have 2: "veval E b = veval E' b" by (rule ListAppend.hyps(2)) (use ListAppend.prems in auto)
  show ?case by (simp add: 1 2)
next
  case (ListPrepend a b)
  have 1: "veval E a = veval E' a" by (rule ListPrepend.hyps(1)) (use ListPrepend.prems in auto)
  have 2: "veval E b = veval E' b" by (rule ListPrepend.hyps(2)) (use ListPrepend.prems in auto)
  show ?case by (simp add: 1 2)
next
  case (SetAdd a b)
  have 1: "veval E a = veval E' a" by (rule SetAdd.hyps(1)) (use SetAdd.prems in auto)
  have 2: "veval E b = veval E' b" by (rule SetAdd.hyps(2)) (use SetAdd.prems in auto)
  show ?case by (simp add: 1 2)
next
  case (SetContains a b)
  have 1: "veval E a = veval E' a" by (rule SetContains.hyps(1)) (use SetContains.prems in auto)
  have 2: "veval E b = veval E' b" by (rule SetContains.hyps(2)) (use SetContains.prems in auto)
  show ?case by (simp add: 1 2)
next
  case (SetUnion a b)
  have 1: "veval E a = veval E' a" by (rule SetUnion.hyps(1)) (use SetUnion.prems in auto)
  have 2: "veval E b = veval E' b" by (rule SetUnion.hyps(2)) (use SetUnion.prems in auto)
  show ?case by (simp add: 1 2)
next
  case (SetMinus a b)
  have 1: "veval E a = veval E' a" by (rule SetMinus.hyps(1)) (use SetMinus.prems in auto)
  have 2: "veval E b = veval E' b" by (rule SetMinus.hyps(2)) (use SetMinus.prems in auto)
  show ?case by (simp add: 1 2)
next
  case (VNot a)
  have 1: "veval E a = veval E' a" by (rule VNot.hyps) (use VNot.prems in auto)
  show ?case by (simp add: 1)
next
  case (ListSize a)
  have 1: "veval E a = veval E' a" by (rule ListSize.hyps) (use ListSize.prems in auto)
  show ?case by (simp add: 1)
next
  case (ListTail a)
  have 1: "veval E a = veval E' a" by (rule ListTail.hyps) (use ListTail.prems in auto)
  show ?case by (simp add: 1)
next
  case (SetSize a)
  have 1: "veval E a = veval E' a" by (rule SetSize.hyps) (use SetSize.prems in auto)
  show ?case by (simp add: 1)
next
  case (Proj i a)
  have 1: "veval E a = veval E' a" by (rule Proj.hyps) (use Proj.prems in auto)
  show ?case by (simp add: 1)
next
  case (SetMap s x body)
  have 1: "veval E s = veval E' s" by (rule SetMap.hyps(1)) (use SetMap.prems in auto)
  have 2: "veval (E(x := v)) body = veval (E'(x := v)) body" for v
    by (rule SetMap.hyps(2)) (use SetMap.prems in auto)
  show ?case by (simp add: 1 2)
next
  case (SetFold s z acc x body)
  have 1: "veval E s = veval E' s" by (rule SetFold.hyps(1)) (use SetFold.prems in auto)
  have 2: "veval E z = veval E' z" by (rule SetFold.hyps(2)) (use SetFold.prems in auto)
  have 3: "veval (E(acc := a, x := v)) body = veval (E'(acc := a, x := v)) body" for a v
    by (rule SetFold.hyps(3)) (use SetFold.prems in auto)
  show ?case by (simp add: 1 2 3)
next
  case (Tup es)
  have "map (veval E) es = map (veval E') es"
  proof (rule map_cong[OF refl])
    fix e assume e: "e \<in> set es"
    show "veval E e = veval E' e" by (rule Tup.hyps[OF e]) (use Tup.prems e in auto)
  qed
  then show ?case by simp
next
  case (Let x e b)
  have 1: "veval E e = veval E' e" by (rule Let.hyps(1)) (use Let.prems in auto)
  have 2: "veval (E(x := w)) b = veval (E'(x := w)) b" for w
    by (rule Let.hyps(2)) (use Let.prems in auto)
  show ?case by (simp add: 1 2)
qed

lemma veval_upd_notin: "y \<notin> vfv e \<Longrightarrow> veval (E(y := w)) e = veval E e"
  by (rule veval_cong) auto

subsection \<open>Evaluation of the generated list and tuple expressions\<close>

lemma veval_foldl_append:
  "veval E acc = VList l \<Longrightarrow> veval E (foldl ListAppend acc es) = VList (l @ map (veval E) es)"
  by (induct es arbitrary: acc l) auto

lemma veval_list_expr[simp]: "veval E (list_expr es) = VList (map (veval E) es)"
  by (simp add: list_expr_def veval_foldl_append)

lemma veval_ListGet_nth:
  "vlist (veval E src) = l \<Longrightarrow> i < length l \<Longrightarrow> veval E (ListGet src (lit_nat i)) = l ! i"
  by (simp add: Let_def)

lemma veval_tuple_from:
  assumes "E src = VList l" "\<forall>i \<in> set is. i < length l"
  shows "veval E (tuple_from src is) = VList (map (nth l) is)"
  using assms by (auto simp: tuple_from_def Let_def intro!: map_cong[OF refl])

lemma idx_nth: "y \<in> set cs \<Longrightarrow> idx cs y < length cs \<and> cs ! idx cs y = y"
proof -
  assume "y \<in> set cs"
  then have lt: "length (takeWhile (\<lambda>x. x \<noteq> y) cs) < length cs"
    by (intro length_takeWhile_less) auto
  then have "\<not> (cs ! length (takeWhile (\<lambda>x. x \<noteq> y) cs) \<noteq> y)"
    by (rule nth_length_takeWhile)
  then show ?thesis using lt by (simp add: idx_def)
qed

lemma enc_tuple_nth_idx:
  "y \<in> set cs \<Longrightarrow> vlist (enc_tuple cs w) ! idx cs y = VInt (ed_int (the (w y)))"
  using idx_nth[of y cs] by (simp add: enc_tuple_def)

lemma proj_enc_tuple:
  assumes "set ys \<subseteq> set cs"
  shows "veval (E(src := enc_tuple cs w)) (tuple_from src (map (idx cs) ys)) = enc_tuple ys w"
proof -
  have "veval (E(src := enc_tuple cs w)) (tuple_from src (map (idx cs) ys))
      = VList (map (nth (vlist (enc_tuple cs w))) (map (idx cs) ys))"
    using assms idx_nth by (intro veval_tuple_from) (auto simp: enc_tuple_def)
  also have "\<dots> = enc_tuple ys w"
    using assms by (auto simp: enc_tuple_def intro!: map_cong[OF refl] dest: enc_tuple_nth_idx[of _ cs w])
       (simp add: enc_tuple_nth_idx[unfolded enc_tuple_def, simplified] subsetD)
  finally show ?thesis .
qed


subsection \<open>The setting of the correctness proof\<close>

text \<open>Predicate names and integer constants of a formula.\<close>

fun pnames :: "Formula.formula \<Rightarrow> Formula.name set" where
  "pnames (Formula.Pred p ts) = {p}"
| "pnames (Formula.Neg \<phi>) = pnames \<phi>"
| "pnames (Formula.Or \<phi> \<psi>) = pnames \<phi> \<union> pnames \<psi>"
| "pnames (Formula.And \<phi> \<psi>) = pnames \<phi> \<union> pnames \<psi>"
| "pnames (Formula.Exists \<phi>) = pnames \<phi>"
| "pnames (Formula.Prev I \<phi>) = pnames \<phi>"
| "pnames (Formula.Next I \<phi>) = pnames \<phi>"
| "pnames (Formula.Since \<phi> I \<psi>) = pnames \<phi> \<union> pnames \<psi>"
| "pnames (Formula.Until \<phi> I \<psi>) = pnames \<phi> \<union> pnames \<psi>"
| "pnames _ = {}"

fun int_trm :: "Formula.trm \<Rightarrow> bool" where
  "int_trm (Formula.Const c) = is_int c"
| "int_trm _ = True"

fun int_consts :: "Formula.formula \<Rightarrow> bool" where
  "int_consts (Formula.Pred p ts) = (\<forall>t \<in> set ts. int_trm t)"
| "int_consts (Formula.Eq t1 t2) = (int_trm t1 \<and> int_trm t2)"
| "int_consts (Formula.Neg \<phi>) = int_consts \<phi>"
| "int_consts (Formula.Or \<phi> \<psi>) = (int_consts \<phi> \<and> int_consts \<psi>)"
| "int_consts (Formula.And \<phi> \<psi>) = (int_consts \<phi> \<and> int_consts \<psi>)"
| "int_consts (Formula.Exists \<phi>) = int_consts \<phi>"
| "int_consts (Formula.Prev I \<phi>) = int_consts \<phi>"
| "int_consts (Formula.Next I \<phi>) = int_consts \<phi>"
| "int_consts (Formula.Since \<phi> I \<psi>) = (int_consts \<phi> \<and> int_consts \<psi>)"
| "int_consts (Formula.Until \<phi> I \<psi>) = (int_consts \<phi> \<and> int_consts \<psi>)"
| "int_consts _ = True"

text \<open>
  The setting: an integer trace with finite databases, an input environment produced by
  the trace converter, and a model of a specification that declares the inputs mf_ts and
  mf_p_<p> (for the predicates in P) and defines mf_tick.
\<close>

locale compiled =
  fixes \<sigma> :: Formula.trace and ins :: senv and S :: tspec and \<rho> :: senv and P :: "Formula.name set"
  assumes fin: "fin_trace \<sigma>" and ints: "int_trace \<sigma>"
    and inp: "input_ok \<sigma> ins" and model: "is_model ins S \<rho>"
    and ts_in: "mf_ts \<in> set (tins S)" and p_in: "\<And>p. p \<in> P \<Longrightarrow> pname p \<in> set (tins S)"
    and tick_def: "(mf_tick, SConst empty_set (SRef mf_ts)) \<in> set (tdefs S)"
begin

lemma \<rho>_ts[simp]: "\<rho> mf_ts t = Some (VInt (int (\<tau> \<sigma> t)))"
  using model_in[OF model ts_in] inp by (simp add: input_ok_def)

lemma ticks_ts[simp]: "ticks (\<rho> mf_ts)"
  by (simp add: ticks_def)

lemma \<rho>_tick[simp]: "\<rho> mf_tick t = Some (VSet {||})"
  using model_def[OF model tick_def] by simp

lemma ticks_tick[simp]: "ticks (\<rho> mf_tick)"
  by (simp add: ticks_def)

lemma pstream_finite: "finite (pstream \<sigma> p t)"
proof -
  have sub: "pstream \<sigma> p t \<subseteq> snd ` \<Gamma> \<sigma> t" by (force simp: pstream_def)
  have "finite (\<Gamma> \<sigma> t)" using fin[unfolded fin_trace_def, THEN spec, of t] .
  then have "finite (snd ` \<Gamma> \<sigma> t)" by (rule finite_imageI)
  with sub show ?thesis by (rule finite_subset)
qed

lemma pstream_ints: "as \<in> pstream \<sigma> p t \<Longrightarrow> d \<in> set as \<Longrightarrow> is_int d"
  using ints by (auto simp: pstream_def int_trace_def)

lemma \<rho>_pred:
  assumes "p \<in> P"
  shows "seval \<rho> (SMerge (SRef (pname p)) (SRef mf_tick)) t = Some (VSet (Abs_fset (enc_list ` pstream \<sigma> p t)))"
proof -
  have eq: "\<rho> (pname p) t = ins (pname p) t" using model_in[OF model p_in[OF assms]] by simp
  have e: "Abs_fset {} = ({||} :: val fset)" by (metis bot_fset.rep_eq fset_inverse)
  from inp have "ins (pname p) t = Some (VSet (Abs_fset (enc_list ` pstream \<sigma> p t))) \<or>
      (pstream \<sigma> p t = {} \<and> ins (pname p) t = None)"
    unfolding input_ok_def by blast
  then show ?thesis using eq e by (auto split: option.splits)
qed

text \<open>The correctness invariant of a compiled subformula.\<close>

definition good :: "tname \<Rightarrow> nat list \<Rightarrow> Formula.formula \<Rightarrow> bool" where
  "good nm cs \<phi> \<longleftrightarrow> (\<forall>t. \<rho> nm t = Some (enc_rel cs (tsl \<sigma> \<phi> t)))"

lemma good_ticks: "good nm cs \<phi> \<Longrightarrow> ticks (\<rho> nm)"
  by (auto simp: good_def ticks_def)

lemma good_ticks_ref: "good nm cs \<phi> \<Longrightarrow> ticks (seval \<rho> (SRef nm))"
  by (auto simp: good_def ticks_def)

lemma ticks_ts_ref: "ticks (seval \<rho> (SRef mf_ts))"
  by (simp add: ticks_def)

lemma ticks_tick_ref: "ticks (seval \<rho> (SRef mf_tick))"
  by (simp add: ticks_def)

lemma good_the: "good nm cs \<phi> \<Longrightarrow> the (\<rho> nm t) = enc_rel cs (tsl \<sigma> \<phi> t)"
  by (simp add: good_def)

end


subsection \<open>compile_pred computes the predicate relation\<close>

lemma veval_conj: "vbool (veval E (conj cs)) \<longleftrightarrow> (\<forall>c \<in> set cs. vbool (veval E c))"
  by (induct cs rule: conj.induct) auto

lemma vfv_conj: "vfv (conj cs) = \<Union> (vfv ` set cs)"
  by (induct cs rule: conj.induct) auto

lemma vfv_list_expr: "vfv (list_expr es) = \<Union> (vfv ` set es)"
proof -
  have "vfv (foldl ListAppend acc es) = vfv acc \<union> \<Union> (vfv ` set es)" for acc
    by (induct es arbitrary: acc) auto
  then show ?thesis by (simp add: list_expr_def)
qed

lemma vfv_tuple_from: "vfv (tuple_from src is) \<subseteq> {src}"
  by (auto simp: tuple_from_def vfv_list_expr)

lemma vfv_pred_conds: "vfv (conj (pred_conds ts)) \<subseteq> {v_t}"
proof -
  have "vfv e \<subseteq> {v_t}" if "e \<in> set (pred_conds ts)" for e
  proof -
    from that consider "e = VEq (ListSize (Var v_t)) (lit_nat (length ts))"
      | k where "k < length ts" "e \<in> set (case ts ! k of
         Formula.Const c \<Rightarrow> [VEq (ListGet (Var v_t) (lit_nat k)) (lit_int (ed_int c))]
       | Formula.Var x \<Rightarrow> (if first_pos ts x < k
           then [VEq (ListGet (Var v_t) (lit_nat k)) (ListGet (Var v_t) (lit_nat (first_pos ts x)))]
           else [])
       | _ \<Rightarrow> [])"
      unfolding pred_conds_def by auto
    then show ?thesis
    proof cases
      case 1 then show ?thesis by simp
    next
      case 2 then show ?thesis
        by (cases "ts ! k") (auto split: if_splits)
    qed
  qed
  then show ?thesis by (auto simp: vfv_conj)
qed

lemma first_pos_nth:
  assumes "Formula.Var x \<in> set ts"
  shows "first_pos ts x < length ts \<and> ts ! first_pos ts x = Formula.Var x"
proof -
  have lt: "length (takeWhile (\<lambda>tm. tm \<noteq> Formula.Var x) ts) < length ts"
    using assms by (intro length_takeWhile_less) auto
  then have "\<not> (ts ! length (takeWhile (\<lambda>tm. tm \<noteq> Formula.Var x) ts) \<noteq> Formula.Var x)"
    by (rule nth_length_takeWhile)
  then show ?thesis using lt by (simp add: first_pos_def)
qed

lemma first_pos_le:
  assumes k: "k < length ts" and tk: "ts ! k = Formula.Var x"
  shows "first_pos ts x \<le> k"
proof (rule ccontr)
  let ?tw = "takeWhile (\<lambda>tm. tm \<noteq> Formula.Var x) ts"
  assume "\<not> first_pos ts x \<le> k"
  then have lt: "k < length ?tw" by (simp add: first_pos_def)
  have "?tw ! k \<in> set ?tw" using lt by (rule nth_mem)
  then have "?tw ! k \<noteq> Formula.Var x" by (blast dest: set_takeWhileD)
  moreover have "?tw ! k = ts ! k" using lt by (rule takeWhile_nth)
  ultimately show False using tk by simp
qed

text \<open>The tuple determined by a matching argument list, and the matching condition.\<close>

definition wmatch :: "Formula.trm list \<Rightarrow> event_data list \<Rightarrow> tuple" where
  "wmatch ts as = (\<lambda>x. if Formula.Var x \<in> set ts then Some (as ! first_pos ts x) else None)"

definition pcond :: "Formula.trm list \<Rightarrow> event_data list \<Rightarrow> bool" where
  "pcond ts as \<longleftrightarrow> length as = length ts \<and>
     (\<forall>k < length ts. case ts ! k of Formula.Const c \<Rightarrow> as ! k = c
        | Formula.Var x \<Rightarrow> as ! k = as ! first_pos ts x | _ \<Rightarrow> False)"

abbreviation varconst :: "Formula.trm list \<Rightarrow> bool" where
  "varconst ts \<equiv> \<forall>t \<in> set ts. Formula.is_Var t \<or> Formula.is_Const t"

lemma fvi_trm_varconst:
  "Formula.is_Var tm \<or> Formula.is_Const tm \<Longrightarrow> Formula.fvi_trm 0 tm = {x. tm = Formula.Var x}"
  by (cases tm) auto

lemma fv_pred_varconst:
  assumes "varconst ts"
  shows "Formula.fv (Formula.Pred p ts) = {x. Formula.Var x \<in> set ts}"
proof -
  have "Formula.fvi_trm 0 tm = {x. tm = Formula.Var x}" if "tm \<in> set ts" for tm
    using assms that by (intro fvi_trm_varconst) blast
  then show ?thesis by auto
qed

lemma tmatch_wmatch:
  assumes vc: "varconst ts"
  shows "tmatch ts as (wmatch ts as) \<longleftrightarrow> pcond ts as"
proof -
  have "(case ts ! k of Formula.Var x \<Rightarrow> wmatch ts as x = Some (as ! k)
           | Formula.Const c \<Rightarrow> as ! k = c | _ \<Rightarrow> False)
      \<longleftrightarrow> (case ts ! k of Formula.Const c \<Rightarrow> as ! k = c
           | Formula.Var x \<Rightarrow> as ! k = as ! first_pos ts x | _ \<Rightarrow> False)"
    if k: "k < length ts" for k
  proof -
    have mem: "ts ! k \<in> set ts" using k by (rule nth_mem)
    have "Formula.is_Var (ts ! k) \<or> Formula.is_Const (ts ! k)" by (rule bspec[OF vc mem])
    then have "(\<exists>x. ts ! k = Formula.Var x) \<or> (\<exists>c. ts ! k = Formula.Const c)"
      by (cases "ts ! k") simp_all
    then show ?thesis using mem by (elim disjE exE) (auto simp: wmatch_def)
  qed
  then show ?thesis unfolding tmatch_def pcond_def by auto
qed

lemma tmatch_unique:
  assumes vc: "varconst ts" and tm: "tmatch ts as w" and dw: "dom w = Formula.fv (Formula.Pred p ts)"
  shows "w = wmatch ts as"
proof
  fix x
  show "w x = wmatch ts as x"
  proof (cases "Formula.Var x \<in> set ts")
    case True
    then have "ts ! first_pos ts x = Formula.Var x" "first_pos ts x < length ts"
      using first_pos_nth by auto
    then show ?thesis using tm True unfolding tmatch_def wmatch_def by auto
  next
    case False
    then show ?thesis using dw fv_pred_varconst[OF vc] unfolding wmatch_def by (auto simp: domIff)
  qed
qed

lemma t_pred_wmatch:
  assumes vc: "varconst ts"
  shows "t_pred ts D = wmatch ts ` {as \<in> D. pcond ts as}"
proof (intro set_eqI iffI)
  fix w assume "w \<in> t_pred ts D"
  then obtain "as" where "as \<in> D" "tmatch ts as w" "dom w = (\<Union>t \<in> set ts. Formula.fv_trm t)"
    by (auto simp: t_pred_def)
  then have "w = wmatch ts as" using tmatch_unique[OF vc] by simp
  then show "w \<in> wmatch ts ` {as \<in> D. pcond ts as}"
    using \<open>as \<in> D\<close> \<open>tmatch ts as w\<close> tmatch_wmatch[OF vc] by auto
next
  fix w assume "w \<in> wmatch ts ` {as \<in> D. pcond ts as}"
  then obtain "as" where "as \<in> D" "pcond ts as" "w = wmatch ts as" by auto
  then have "tmatch ts as w" using tmatch_wmatch[OF vc] by simp
  moreover have "dom w = (\<Union>t \<in> set ts. Formula.fv_trm t)"
    using \<open>w = wmatch ts as\<close> fv_pred_varconst[OF vc, of p] by (auto simp: wmatch_def domIff)
  ultimately show "w \<in> t_pred ts D" using \<open>as \<in> D\<close> by (auto simp: t_pred_def)
qed

lemma veval_pred_conds:
  assumes vc: "varconst ts" and ic: "\<forall>t \<in> set ts. int_trm t" and ia: "\<forall>d \<in> set as. is_int d"
  shows "vbool (veval (E(v_t := enc_list as)) (conj (pred_conds ts))) \<longleftrightarrow> pcond ts as"
proof -
  let ?E = "E(v_t := enc_list as)"
  have get: "veval ?E (ListGet (Var v_t) (lit_nat k)) = (if k < length as then VInt (ed_int (as ! k)) else VUnit)" for k
    by (simp add: enc_list_def Let_def)
  have size: "vbool (veval ?E (VEq (ListSize (Var v_t)) (lit_nat (length ts)))) \<longleftrightarrow> length as = length ts"
    by (simp add: enc_list_def)
  define F where "F = (\<lambda>k. case ts ! k of
         Formula.Const c \<Rightarrow> [VEq (ListGet (Var v_t) (lit_nat k)) (lit_int (ed_int c))]
       | Formula.Var x \<Rightarrow> (if first_pos ts x < k
           then [VEq (ListGet (Var v_t) (lit_nat k)) (ListGet (Var v_t) (lit_nat (first_pos ts x)))]
           else [])
       | _ \<Rightarrow> [])"
  have pc: "pred_conds ts = VEq (ListSize (Var v_t)) (lit_nat (length ts)) # concat (map F [0 ..< length ts])"
    unfolding pred_conds_def F_def ..
  have conj_eq: "vbool (veval ?E (conj (pred_conds ts))) \<longleftrightarrow>
      (length as = length ts \<and> (\<forall>k < length ts. \<forall>c \<in> set (F k). vbool (veval ?E c)))"
    unfolding veval_conj pc by (auto simp: enc_list_def)
  show ?thesis
  proof (cases "length as = length ts")
    case False
    then show ?thesis by (simp add: conj_eq pcond_def)
  next
    case True
    have inj: "ed_int (as ! k) = ed_int d \<longleftrightarrow> as ! k = d" if "k < length as" "is_int d" for k d
      using ia that by (auto intro: ed_int_inj dest: nth_mem)
    have step: "(\<forall>c \<in> set (F k). vbool (veval ?E c)) \<longleftrightarrow>
        (case ts ! k of Formula.Const c \<Rightarrow> as ! k = c
          | Formula.Var x \<Rightarrow> as ! k = as ! first_pos ts x | _ \<Rightarrow> False)"
      if k: "k < length ts" for k
    proof -
      have mem: "ts ! k \<in> set ts" using k by (rule nth_mem)
      have "Formula.is_Var (ts ! k) \<or> Formula.is_Const (ts ! k)" by (rule bspec[OF vc mem])
      then have "(\<exists>x. ts ! k = Formula.Var x) \<or> (\<exists>c. ts ! k = Formula.Const c)"
        by (cases "ts ! k") simp_all
      then show ?thesis
      proof (elim disjE exE)
        fix x assume V: "ts ! k = Formula.Var x"
        have fp: "first_pos ts x \<le> k" using k V by (rule first_pos_le)
        have fpl: "first_pos ts x < length as" using fp k True by simp
        have "is_int (as ! first_pos ts x)" using ia fpl by (auto dest: nth_mem)
        then have i: "ed_int (as ! k) = ed_int (as ! first_pos ts x) \<longleftrightarrow> as ! k = as ! first_pos ts x"
          using k True by (intro inj) simp
        show ?thesis
        proof (cases "first_pos ts x < k")
          case True
          then show ?thesis using V k fpl \<open>length as = length ts\<close> i
            by (simp add: F_def enc_list_def Let_def)
        next
          case False
          then have "first_pos ts x = k" using fp by simp
          then show ?thesis using V False by (simp add: F_def)
        qed
      next
        fix c assume C: "ts ! k = Formula.Const c"
        have "is_int c" using bspec[OF ic mem] C by simp
        then show ?thesis using C k True inj[of k c] by (simp add: F_def enc_list_def Let_def)
      qed
    qed
    show ?thesis unfolding conj_eq pcond_def using True by (simp add: step)
  qed
qed

lemma veval_pred_out:
  assumes vc: "varconst ts" and pc: "pcond ts as"
  shows "veval (E(v_t := enc_list as)) (tuple_from v_t (map (first_pos ts) (cols (Formula.Pred p ts))))
       = enc_tuple (cols (Formula.Pred p ts)) (wmatch ts as)"
proof -
  let ?cs = "cols (Formula.Pred p ts)"
  have cs: "set ?cs = {x. Formula.Var x \<in> set ts}"
  proof -
    have "set ?cs = Formula.fv (Formula.Pred p ts)"
      unfolding cols_def by (rule set_sorted_list_of_set) (rule Formula.finite_fvi)
    then show ?thesis by (simp only: fv_pred_varconst[OF vc])
  qed
  have len: "length as = length ts" using pc by (simp add: pcond_def)
  have "\<forall>i \<in> set (map (first_pos ts) ?cs). i < length (map (\<lambda>d. VInt (ed_int d)) as)"
    using cs first_pos_nth len by auto
  then have "veval (E(v_t := enc_list as)) (tuple_from v_t (map (first_pos ts) ?cs))
      = VList (map (nth (map (\<lambda>d. VInt (ed_int d)) as)) (map (first_pos ts) ?cs))"
    by (intro veval_tuple_from) (auto simp: enc_list_def)
  also have "\<dots> = enc_tuple ?cs (wmatch ts as)"
    unfolding enc_tuple_def wmatch_def using cs first_pos_nth len
    by (auto intro!: map_cong[OF refl])
  finally show ?thesis .
qed

context compiled
begin

lemma comp_pred_good:
  assumes p: "p \<in> P" and vc: "varconst ts" and ic: "\<forall>t \<in> set ts. int_trm t"
    and D: "(nm, comp_pred p ts (cols (Formula.Pred p ts))) \<in> set (tdefs S)"
  shows "good nm (cols (Formula.Pred p ts)) (Formula.Pred p ts)"
  unfolding good_def
proof
  fix t
  let ?cs = "cols (Formula.Pred p ts)" and ?D = "pstream \<sigma> p t"
  let ?ES = "Abs_fset (enc_list ` ?D)"
  let ?P = "\<lambda>v. vbool (veval (cenv(v_t := v)) (conj (pred_conds ts)))"
  let ?g = "\<lambda>v. veval (cenv(v_t := v)) (tuple_from v_t (map (first_pos ts) ?cs))"
  have finD: "finite ?D" by (rule pstream_finite)
  have in_ticks: "ticks (seval \<rho> (SMerge (SRef (pname p)) (SRef mf_tick)))"
    using \<rho>_pred[OF p] by (auto simp: ticks_def)
  have f_eq: "(\<lambda>v a. veval (cenv(v_s := VSet ?ES, v_acc := a, v_t := v))
       (If (conj (pred_conds ts)) (SetAdd (Var v_acc) (tuple_from v_t (map (first_pos ts) ?cs))) (Var v_acc)))
     = (\<lambda>v a. if ?P v then VSet (finsert (?g v) (vset a)) else a)"
  proof (intro ext)
    fix v a
    have "veval (cenv(v_s := VSet ?ES, v_acc := a, v_t := v)) (conj (pred_conds ts)) = veval (cenv(v_t := v)) (conj (pred_conds ts))"
      by (rule veval_cong) (use vfv_pred_conds in auto)
    moreover have "veval (cenv(v_s := VSet ?ES, v_acc := a, v_t := v)) (tuple_from v_t (map (first_pos ts) ?cs))
        = ?g v"
      by (rule veval_cong) (use vfv_tuple_from in auto)
    ultimately show "veval (cenv(v_s := VSet ?ES, v_acc := a, v_t := v))
       (If (conj (pred_conds ts)) (SetAdd (Var v_acc) (tuple_from v_t (map (first_pos ts) ?cs))) (Var v_acc))
     = (if ?P v then VSet (finsert (?g v) (vset a)) else a)" by simp
  qed
  have fold_eq: "veval (cenv(v_s := VSet ?ES)) (SetFold (Var v_s) empty_set v_acc v_t
       (If (conj (pred_conds ts)) (SetAdd (Var v_acc) (tuple_from v_t (map (first_pos ts) ?cs))) (Var v_acc)))
     = VSet (?g |`| ffilter ?P ?ES)"
  proof -
    have "veval (cenv(v_s := VSet ?ES)) (SetFold (Var v_s) empty_set v_acc v_t
       (If (conj (pred_conds ts)) (SetAdd (Var v_acc) (tuple_from v_t (map (first_pos ts) ?cs))) (Var v_acc)))
      = ffold (\<lambda>v a. if ?P v then VSet (finsert (?g v) (vset a)) else a) (VSet {||}) ?ES"
      unfolding f_eq[symmetric] by simp
    then show ?thesis by (simp add: vfold_insert_if)
  qed
  have "\<rho> nm t = seval \<rho> (comp_pred p ts ?cs) t" using model_def[OF model D] by simp
  also have "\<dots> = Some (VSet (?g |`| ffilter ?P ?ES))"
    unfolding comp_pred_def seval_SLift1[OF in_ticks] \<rho>_pred[OF p] option.sel fold_eq ..
  also have "?g |`| ffilter ?P ?ES = Abs_fset (enc_tuple ?cs ` t_pred ts ?D)"
  proof -
    have "fset (?g |`| ffilter ?P ?ES) = ?g ` {e \<in> enc_list ` ?D. ?P e}" using finD by auto
    also have "\<dots> = enc_tuple ?cs ` wmatch ts ` {as \<in> ?D. pcond ts as}"
    proof (intro set_eqI iffI)
      fix y assume "y \<in> ?g ` {e \<in> enc_list ` ?D. ?P e}"
      then obtain "as" where as: "as \<in> ?D" "?P (enc_list as)" "y = ?g (enc_list as)" by blast
      have ints: "\<forall>d \<in> set as. is_int d" using pstream_ints[OF as(1)] by blast
      have pc: "pcond ts as" using as(2) veval_pred_conds[OF vc ic ints, where E = cenv] by simp
      then have "y = enc_tuple ?cs (wmatch ts as)" using as(3) veval_pred_out[OF vc pc] by simp
      then show "y \<in> enc_tuple ?cs ` wmatch ts ` {as \<in> ?D. pcond ts as}" using as(1) pc by blast
    next
      fix y assume "y \<in> enc_tuple ?cs ` wmatch ts ` {as \<in> ?D. pcond ts as}"
      then obtain "as" where as: "as \<in> ?D" "pcond ts as" "y = enc_tuple ?cs (wmatch ts as)" by blast
      have ints: "\<forall>d \<in> set as. is_int d" using pstream_ints[OF as(1)] by blast
      have "?P (enc_list as)" using as(2) veval_pred_conds[OF vc ic ints, where E = cenv] by simp
      moreover have "y = ?g (enc_list as)" using as(3) veval_pred_out[OF vc as(2)] by simp
      ultimately show "y \<in> ?g ` {e \<in> enc_list ` ?D. ?P e}" using as(1) by blast
    qed
    also have "\<dots> = enc_tuple ?cs ` t_pred ts ?D" by (simp add: t_pred_wmatch[OF vc])
    finally show ?thesis by (metis fset_inverse)
  qed
  finally show "\<rho> nm t = Some (enc_rel ?cs (tsl \<sigma> (Formula.Pred p ts) t))"
    by (simp add: enc_rel_def)
qed

end

subsection \<open>Equalities, closed negation, disjunction, projection, previous\<close>

lemma Abs_fset_single: "Abs_fset {a} = {|a|}"
proof -
  have e: "{a} = fset {|a|}" by simp
  show ?thesis unfolding e by (rule fset_inverse)
qed

lemma Abs_fset_empty: "Abs_fset {} = {||}"
proof -
  have e: "{} = fset {||}" by simp
  show ?thesis unfolding e by (rule fset_inverse)
qed

lemma enc_tuple_shift:
  assumes "0 \<notin> set keep"
  shows "enc_tuple (map (\<lambda>x. x - 1) keep) (\<lambda>x. w (Suc x)) = enc_tuple keep w"
proof -
  have "Suc (x - 1) = x" if "x \<in> set keep" for x using assms that by (cases x) auto
  then show ?thesis by (auto simp: enc_tuple_def intro!: map_cong[OF refl])
qed

lemma enc_tuple_shift_image:
  assumes "0 \<notin> set keep"
  shows "enc_tuple (map (\<lambda>x. x - 1) keep) ` (\<lambda>w x. w (Suc x)) ` R = enc_tuple keep ` R"
  unfolding image_image by (intro image_cong[OF refl]) (rule enc_tuple_shift[OF assms])

lemma cols_exists: "cols (Formula.Exists \<phi>) = map (\<lambda>x. x - 1) (filter (\<lambda>x. x \<noteq> 0) (cols \<phi>))"
proof -
  let ?ks = "filter (\<lambda>x. x \<noteq> 0) (cols \<phi>)"
  have fvE: "Formula.fv (Formula.Exists \<phi>) = {x. Suc x \<in> Formula.fv \<phi>}" by (auto simp: fvi_Suc)
  have s1: "sorted ?ks" unfolding cols_def by (intro sorted_wrt_filter) simp
  have s2: "distinct ?ks" by (simp add: cols_def)
  have s3: "0 \<notin> set ?ks" by simp
  have "sorted (map (\<lambda>x. x - 1) ?ks)"
    unfolding sorted_wrt_map by (rule sorted_wrt_mono_rel[OF _ s1]) auto
  moreover have "distinct (map (\<lambda>x. x - 1) ?ks)"
    using s2 s3 by (auto simp: distinct_map intro!: inj_onI)
  moreover have "set (map (\<lambda>x. x - 1) ?ks) = Formula.fv (Formula.Exists \<phi>)"
  proof -
    have "x \<in> set (map (\<lambda>x. x - 1) ?ks) \<longleftrightarrow> Suc x \<in> Formula.fv \<phi>" for x
    proof
      assume "x \<in> set (map (\<lambda>x. x - 1) ?ks)"
      then obtain y where y: "y \<in> Formula.fv \<phi>" "y \<noteq> 0" "x = y - 1" by (auto simp: cols_def)
      then show "Suc x \<in> Formula.fv \<phi>" by (cases y) auto
    next
      assume "Suc x \<in> Formula.fv \<phi>"
      then have "Suc x \<in> set ?ks" by (simp add: cols_def)
      then have "(\<lambda>x. x - 1) (Suc x) \<in> (\<lambda>x. x - 1) ` set ?ks" by (rule imageI)
      then show "x \<in> set (map (\<lambda>x. x - 1) ?ks)" by simp
    qed
    then show ?thesis unfolding fvE by auto
  qed
  ultimately show ?thesis
    unfolding cols_def by (intro sorted_distinct_set_unique[symmetric]) auto
qed

lemma mem_all[simp]: "mem n all"
  by simp

lemma window_sem:
  assumes "b \<le> a" "veval E d = VInt (int a - int b)"
  shows "vbool (veval E (window I d)) \<longleftrightarrow> mem (a - b) I"
  using assms by (cases "right I") (auto simp: window_def of_nat_diff)

context compiled
begin

lemma comp_eq_good:
  assumes vc: "(Formula.is_Var t1 \<or> Formula.is_Const t1) \<and> (Formula.is_Var t2 \<or> Formula.is_Const t2) \<and>
      (Formula.is_Const t1 \<or> Formula.is_Const t2)"
    and D: "(nm, comp_eq t1 t2) \<in> set (tdefs S)"
  shows "good nm (cols (Formula.Eq t1 t2)) (Formula.Eq t1 t2)"
  unfolding good_def
proof
  fix t
  have E: "\<rho> nm t = seval \<rho> (comp_eq t1 t2) t" using model_def[OF model D] by simp
  from vc consider (VC) x c where "t1 = Formula.Var x" "t2 = Formula.Const c"
    | (CV) c x where "t1 = Formula.Const c" "t2 = Formula.Var x"
    | (CC) c d where "t1 = Formula.Const c" "t2 = Formula.Const d"
    by (cases t1; cases t2) (auto simp: Formula.is_Var_def Formula.is_Const_def)
  then show "\<rho> nm t = Some (enc_rel (cols (Formula.Eq t1 t2)) (tsl \<sigma> (Formula.Eq t1 t2) t))"
  proof cases
    case VC
    then show ?thesis unfolding E
      by (simp add: comp_eq_def t_eq_def enc_rel_def enc_tuple_def cols_def Abs_fset_single)
  next
    case CV
    then show ?thesis unfolding E
      by (simp add: comp_eq_def t_eq_def enc_rel_def enc_tuple_def cols_def Abs_fset_single)
  next
    case CC
    then show ?thesis unfolding E
      by (simp add: comp_eq_def t_eq_def enc_rel_def enc_tuple_def cols_def Abs_fset_single Abs_fset_empty)
  qed
qed

lemma comp_not_good:
  assumes sub: "good sn [] \<phi>" and wf: "\<And>t. wf_rel [] (tsl \<sigma> \<phi> t)"
    and D: "(nm, comp_not sn) \<in> set (tdefs S)"
  shows "good nm [] (Formula.Neg \<phi>)"
  unfolding good_def
proof
  fix t
  let ?R = "tsl \<sigma> \<phi> t"
  have fin: "finite ?R" using wf[of t] by (simp add: wf_rel_def)
  have card: "fcard (vset (enc_rel [] ?R)) = 0 \<longleftrightarrow> ?R = {}"
    using fin by (simp add: enc_rel_def fcard.rep_eq)
  have "\<rho> nm t = seval \<rho> (comp_not sn) t" using model_def[OF model D] by simp
  also have "\<dots> = Some (if ?R = {} then VSet {|VList []|} else VSet {||})"
  proof (cases "?R = {}")
    case True
    then show ?thesis
      unfolding comp_not_def seval_SLift1[OF good_ticks_ref[OF sub]]
      by (simp add: good_the[OF sub] enc_rel_def Abs_fset_empty)
  next
    case False
    then have "fcard (vset (enc_rel [] ?R)) \<noteq> 0" using card by simp
    then show ?thesis
      unfolding comp_not_def seval_SLift1[OF good_ticks_ref[OF sub]]
      using False by (simp add: good_the[OF sub])
  qed
  also have "\<dots> = Some (enc_rel [] (tsl \<sigma> (Formula.Neg \<phi>) t))"
    by (auto simp: enc_rel_def enc_tuple_def Abs_fset_single Abs_fset_empty)
  finally show "\<rho> nm t = Some (enc_rel [] (tsl \<sigma> (Formula.Neg \<phi>) t))" .
qed

lemma comp_or_good:
  assumes l: "good lnm cs \<phi>" and r: "good rnm cs \<psi>"
    and wf: "\<And>t. wf_rel cs (tsl \<sigma> \<phi> t)" "\<And>t. wf_rel cs (tsl \<sigma> \<psi> t)"
    and D: "(nm, comp_or lnm rnm) \<in> set (tdefs S)"
  shows "good nm cs (Formula.Or \<phi> \<psi>)"
  unfolding good_def
proof
  fix t
  have fin: "finite (tsl \<sigma> \<phi> t)" "finite (tsl \<sigma> \<psi> t)" using wf by (simp_all add: wf_rel_def)
  have "\<rho> nm t = seval \<rho> (comp_or lnm rnm) t" using model_def[OF model D] by simp
  also have "\<dots> = Some (VSet (vset (enc_rel cs (tsl \<sigma> \<phi> t)) |\<union>| vset (enc_rel cs (tsl \<sigma> \<psi> t))))"
    unfolding comp_or_def seval_SLift2[OF good_ticks_ref[OF l] good_ticks_ref[OF r]]
    by (simp add: good_the[OF l] good_the[OF r])
  also have "\<dots> = Some (enc_rel cs (tsl \<sigma> (Formula.Or \<phi> \<psi>) t))"
    using fin by (simp add: enc_rel_def image_Un fset_eq_iff)
  finally show "\<rho> nm t = Some (enc_rel cs (tsl \<sigma> (Formula.Or \<phi> \<psi>) t))" .
qed

lemma comp_exists_vacuous:
  assumes sub: "good sn (cols \<phi>) \<phi>" and wf: "\<And>t. wf_rel (cols \<phi>) (tsl \<sigma> \<phi> t)"
    and keep: "filter (\<lambda>x. x \<noteq> 0) (cols \<phi>) = cols \<phi>"
  shows "good sn (cols (Formula.Exists \<phi>)) (Formula.Exists \<phi>)"
  unfolding good_def
proof
  fix t
  have fin: "finite (tsl \<sigma> \<phi> t)" using wf by (simp add: wf_rel_def)
  have "0 \<notin> set (cols \<phi>)" using keep[unfolded filter_id_conv] by auto
  then have "enc_tuple (cols (Formula.Exists \<phi>)) ` tsl \<sigma> (Formula.Exists \<phi>) t = enc_tuple (cols \<phi>) ` tsl \<sigma> \<phi> t"
    unfolding cols_exists keep tsl.simps by (rule enc_tuple_shift_image)
  then show "\<rho> sn t = Some (enc_rel (cols (Formula.Exists \<phi>)) (tsl \<sigma> (Formula.Exists \<phi>) t))"
    using sub by (simp add: good_def enc_rel_def)
qed

lemma comp_exists_good:
  assumes sub: "good sn (cols \<phi>) \<phi>" and wf: "\<And>t. wf_rel (cols \<phi>) (tsl \<sigma> \<phi> t)"
    and D: "(nm, comp_exists sn (cols \<phi>) (filter (\<lambda>x. x \<noteq> 0) (cols \<phi>))) \<in> set (tdefs S)"
  shows "good nm (cols (Formula.Exists \<phi>)) (Formula.Exists \<phi>)"
  unfolding good_def
proof
  fix t
  let ?keep = "filter (\<lambda>x. x \<noteq> 0) (cols \<phi>)" and ?R = "tsl \<sigma> \<phi> t"
  have fin: "finite ?R" using wf by (simp add: wf_rel_def)
  let ?F = "\<lambda>v. veval (cenv(v_s := enc_rel (cols \<phi>) ?R, v_t := v)) (tuple_from v_t (map (idx (cols \<phi>)) ?keep))"
  have proj: "?F (enc_tuple (cols \<phi>) w) = enc_tuple ?keep w" for w
    by (rule proj_enc_tuple) auto
  have "fset (?F |`| vset (enc_rel (cols \<phi>) ?R)) = ?F ` enc_tuple (cols \<phi>) ` ?R"
    using fin by (simp add: enc_rel_def fimage.rep_eq)
  also have "\<dots> = enc_tuple ?keep ` ?R"
    unfolding image_image by (intro image_cong[OF refl]) (rule proj)
  finally have img: "?F |`| vset (enc_rel (cols \<phi>) ?R) = Abs_fset (enc_tuple ?keep ` ?R)"
    by (metis fset_inverse)
  have "\<rho> nm t = seval \<rho> (comp_exists sn (cols \<phi>) ?keep) t" using model_def[OF model D] by simp
  also have "\<dots> = Some (VSet (?F |`| vset (enc_rel (cols \<phi>) ?R)))"
    unfolding comp_exists_def seval_SLift1[OF good_ticks_ref[OF sub]]
    by (simp add: good_the[OF sub])
  also have "\<dots> = Some (VSet (Abs_fset (enc_tuple ?keep ` ?R)))" unfolding img ..
  also have "enc_tuple ?keep ` ?R = enc_tuple (cols (Formula.Exists \<phi>)) ` tsl \<sigma> (Formula.Exists \<phi>) t"
    unfolding cols_exists tsl.simps by (rule enc_tuple_shift_image[symmetric]) simp
  finally show "\<rho> nm t = Some (enc_rel (cols (Formula.Exists \<phi>)) (tsl \<sigma> (Formula.Exists \<phi>) t))"
    by (simp add: enc_rel_def)
qed

lemma comp_prev_all_good:
  assumes sub: "good sn sc \<phi>" and D: "(nm, comp_prev_all sn) \<in> set (tdefs S)"
  shows "good nm sc (Formula.Prev all \<phi>)"
  unfolding good_def
proof
  fix t
  have "\<rho> nm t = seval \<rho> (comp_prev_all sn) t" using model_def[OF model D] by simp
  also have "\<dots> = (if t = 0 then \<rho> mf_tick 0 else \<rho> sn (t - 1))"
    unfolding comp_prev_all_def by (subst seval_last_merge[where \<rho> = \<rho> and x = sn, OF ticks_ts good_ticks[OF sub]]) simp
  also have "\<dots> = Some (enc_rel sc (tsl \<sigma> (Formula.Prev all \<phi>) t))"
    using sub by (cases t) (auto simp: good_def enc_rel_def Abs_fset_empty)
  finally show "\<rho> nm t = Some (enc_rel sc (tsl \<sigma> (Formula.Prev all \<phi>) t))" .
qed

lemma comp_prev_metric_good:
  assumes sub: "good sn sc \<phi>" and I: "I \<noteq> all"
    and Dp: "pts_def nm \<in> set (tdefs S)" and D: "(nm, comp_prev_metric I sn nm) \<in> set (tdefs S)"
  shows "good nm sc (Formula.Prev I \<phi>)"
  unfolding good_def
proof
  fix t
  let ?pts = "Sfx nm ''pts''"
  have pts: "\<rho> ?pts t = (if t = 0 then Some (VInt (- 1)) else Some (VInt (int (\<tau> \<sigma> (t - 1)))))" for t
    unfolding model_def[OF model Dp[unfolded pts_def_def]]
    by (subst seval_last_merge[where \<rho> = \<rho> and x = mf_ts, OF ticks_ts ticks_ts]) simp
  have ticks_pts: "ticks (seval \<rho> (SRef ?pts))" by (auto simp: ticks_def pts)
  have prev: "seval \<rho> (SMerge (SLast (SRef sn) (SRef mf_ts)) (SRef mf_tick)) t =
      Some (if t = 0 then VSet {||} else enc_rel sc (tsl \<sigma> \<phi> (t - 1)))" for t
    by (subst seval_last_merge[where \<rho> = \<rho> and x = sn, OF ticks_ts good_ticks[OF sub]]) (simp add: sub[unfolded good_def])
  have ticks_prev: "ticks (seval \<rho> (SMerge (SLast (SRef sn) (SRef mf_ts)) (SRef mf_tick)))"
    unfolding ticks_def prev by simp
  have "\<rho> nm t = seval \<rho> (comp_prev_metric I sn nm) t" using model_def[OF model D] by simp
  also have "\<dots> = Some (enc_rel sc (tsl \<sigma> (Formula.Prev I \<phi>) t))"
  proof (cases t)
    case 0
    then show ?thesis
      unfolding comp_prev_metric_def seval_SLift3[OF ticks_prev ticks_pts ticks_ts_ref] prev
      by (simp add: pts enc_rel_def Abs_fset_empty)
  next
    case (Suc j)
    have w: "vbool (veval (cenv(v_tau := VInt (int (\<tau> \<sigma> (Suc j))), v_pts := VInt (int (\<tau> \<sigma> j)),
        v_p := X)) (window I (VSub (Var v_tau) (Var v_pts))))
      \<longleftrightarrow> mem (\<tau> \<sigma> (Suc j) - \<tau> \<sigma> j) I" for X
      by (rule window_sem) simp_all
    show ?thesis using Suc
      unfolding comp_prev_metric_def seval_SLift3[OF ticks_prev ticks_pts ticks_ts_ref] prev
      by (simp add: pts w enc_rel_def Abs_fset_empty)
  qed
  finally show "\<rho> nm t = Some (enc_rel sc (tsl \<sigma> (Formula.Prev I \<phi>) t))" .
qed

end

end
