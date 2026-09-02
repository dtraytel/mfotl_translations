theory MFOTL_To_TeSSLa
  imports TeSSLa MFOTL_To_TeSSLa_Streams
begin

section \<open>The compiler mfotl2tessla as a function into TeSSLa syntax\<close>

text \<open>
  This theory defines the code generator of mfotl2tessla.py (phases 0 and 1) as a
  function from MFOTL formulas to TeSSLa specifications in the deep embedding of
  TeSSLa.thy, mirroring the compile_* methods of the Python class _CodeGen construct by
  construct, including the value-level lambda bodies (Set.fold, Set.map, List.get, ...),
  the fresh-name counter and the order in which definitions are emitted.  The generated
  specification is TeSSLa source code; its meaning is given solely by the semantics of
  TeSSLa.thy (a model of a specification is an environment satisfying all of its stream
  equations).

  The main theorems are:
  \<^item> comp_sound / compile_policy_sound: in every model of the generated specification,
    the stream of a compiled subformula carries at every time-point the encoding of the
    relation of satisfying assignments (via the reference streams tsl of
    MFOTL_To_TeSSLa_Streams and its theorem tsl_correct); the verdict stream mf_v carries
    the truth value of the existential closure and mf_setout the satisfying valuations;
  \<^item> compile_policy_guarded: the generated specification is guarded, hence (by
    TeSSLa.model_unique and TeSSLa.sem_is_model) it has exactly one model, which is
    computed by the constructive semantics sem; compile_policy_sem instantiates the
    soundness theorem to this canonical model.

  Variable names in de Bruijn style are natural numbers; the compiler's column order
  (sorted variable names) is the sorted list of free variables.  Relation elements are
  TeSSLa values List[Int]; MFOTL event data are encoded as integers (the tool's signature
  check admits integer columns only).  The bounded-future roots of phase 2 are treated in
  the reference layer only (t_root, t_root_correct).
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

subsection \<open>compile_join: the nested fold computes the natural join\<close>

lemma seval_SRef[simp]: "seval \<rho> (SRef x) t = \<rho> x t"
  by simp

lemma veval_SetFold:
  "veval E (SetFold s z acc x body) = ffold (\<lambda>v a. veval (E(acc := a, x := v)) body) (veval E z) (vset (veval E s))"
  by simp

lemma veval_Var: "veval E (Var x) = E x"
  by simp

lemma veval_get_idx:
  assumes "E v = enc_tuple cs w" "c \<in> set cs"
  shows "veval E (ListGet (Var v) (lit_nat (idx cs c))) = VInt (ed_int (the (w c)))"
  using idx_nth[OF assms(2)] assms(1) by (simp add: enc_tuple_def Let_def)

lemma join_cond_sem:
  assumes wl: "dom wl = set lc" "\<forall>x\<in>set lc. is_int (the (wl x))"
    and wr: "dom wr = set rc" "\<forall>x\<in>set rc. is_int (the (wr x))"
    and E: "E v_x = enc_tuple lc wl" "E v_y = enc_tuple rc wr"
    and sh: "set shared \<subseteq> set lc \<inter> set rc"
  shows "vbool (veval E (if shared = [] then vtrue else conj (map (\<lambda>c.
      VEq (ListGet (Var v_x) (lit_nat (idx lc c))) (ListGet (Var v_y) (lit_nat (idx rc c)))) shared)))
    \<longleftrightarrow> (\<forall>c \<in> set shared. wl c = wr c)"
proof -
  have "vbool (veval E (VEq (ListGet (Var v_x) (lit_nat (idx lc c))) (ListGet (Var v_y) (lit_nat (idx rc c)))))
      \<longleftrightarrow> wl c = wr c" if c: "c \<in> set shared" for c
  proof -
    have cl: "c \<in> set lc" and cr: "c \<in> set rc" using sh c by auto
    obtain a where a: "wl c = Some a" using domD[of c wl] wl(1) cl by auto
    obtain b where b: "wr c = Some b" using domD[of c wr] wr(1) cr by auto
    have ia: "is_int a" using bspec[OF wl(2) cl] a by simp
    have ib: "is_int b" using bspec[OF wr(2) cr] b by simp
    have "ed_int a = ed_int b \<longleftrightarrow> a = b" using ed_int_inj[OF ia ib] by auto
    then show ?thesis
      using veval_get_idx[where E = E and v = v_x, OF E(1) cl] veval_get_idx[where E = E and v = v_y, OF E(2) cr] a b
      by simp
  qed
  then show ?thesis by (cases "shared = []") (auto simp: veval_conj)
qed

lemma merged_sem:
  assumes wl: "dom wl = set lc" and wr: "dom wr = set rc"
    and jc: "\<forall>c \<in> dom wl \<inter> dom wr. wl c = wr c"
    and E: "E v_x = enc_tuple lc wl" "E v_y = enc_tuple rc wr"
    and cs: "set cs \<subseteq> set lc \<union> set rc"
  shows "veval E (list_expr (map (\<lambda>c. if c \<in> set lc then ListGet (Var v_x) (lit_nat (idx lc c))
      else ListGet (Var v_y) (lit_nat (idx rc c))) cs)) = enc_tuple cs (wl ++ wr)"
proof -
  have "veval E (if c \<in> set lc then ListGet (Var v_x) (lit_nat (idx lc c))
      else ListGet (Var v_y) (lit_nat (idx rc c))) = VInt (ed_int (the ((wl ++ wr) c)))"
    if c: "c \<in> set cs" for c
  proof (cases "c \<in> set lc")
    case True
    have "(wl ++ wr) c = wl c"
    proof (cases "wr c")
      case None then show ?thesis by (simp add: map_add_def)
    next
      case (Some b)
      then have "c \<in> dom wl \<inter> dom wr" using True wl by auto
      then have "wl c = wr c" using jc by blast
      then show ?thesis using Some by (simp add: map_add_def)
    qed
    then show ?thesis using True veval_get_idx[where E = E and v = v_x, OF E(1) True] by simp
  next
    case False
    then have cr: "c \<in> set rc" using cs c by auto
    then obtain b where "wr c = Some b" using domD[of c wr] wr by auto
    then have "(wl ++ wr) c = wr c" by (simp add: map_add_def)
    then show ?thesis using False veval_get_idx[where E = E and v = v_y, OF E(2) cr] by simp
  qed
  then show ?thesis by (auto simp: enc_tuple_def)
qed

context compiled
begin

lemma comp_join_sem:
  assumes l: "good lnm lc \<phi>" and r: "good rnm rc \<psi>"
    and wfl: "wf_rel lc (tsl \<sigma> \<phi> t)" and wfr: "wf_rel rc (tsl \<sigma> \<psi> t)"
    and D: "(nm, comp_join lnm lc rnm rc) \<in> set (tdefs S)"
  shows "\<rho> nm t = Some (enc_rel (sorted_list_of_set (set lc \<union> set rc)) (tjoin (tsl \<sigma> \<phi> t) (tsl \<sigma> \<psi> t)))"
proof -
  let ?L = "tsl \<sigma> \<phi> t" and ?R = "tsl \<sigma> \<psi> t"
  let ?cs = "sorted_list_of_set (set lc \<union> set rc)"
  let ?shared = "filter (\<lambda>c. c \<in> set lc \<and> c \<in> set rc) ?cs"
  define cond where "cond = (if ?shared = [] then vtrue else conj (map (\<lambda>c.
          VEq (ListGet (Var v_x) (lit_nat (idx lc c))) (ListGet (Var v_y) (lit_nat (idx rc c)))) ?shared))"
  define merged where "merged = list_expr (map (\<lambda>c. if c \<in> set lc then ListGet (Var v_x) (lit_nat (idx lc c))
          else ListGet (Var v_y) (lit_nat (idx rc c))) ?cs)"
  let ?cond = cond and ?merged = merged
  let ?body = "If ?cond (SetAdd (Var v_acc2) ?merged) (Var v_acc2)"
  let ?inner = "SetFold (Var v_b) (Var v_acc) v_acc2 v_y ?body"
  let ?E = "cenv(v_b := enc_rel rc ?R, v_a := enc_rel lc ?L)"
  let ?P = "\<lambda>x y. vbool (veval (cenv(v_x := x, v_y := y)) ?cond)"
  let ?g = "\<lambda>x y. veval (cenv(v_x := x, v_y := y)) ?merged"
  let ?AL = "vset (enc_rel lc ?L)" and ?BR = "vset (enc_rel rc ?R)"
  let ?G = "\<lambda>x. ?g x |`| ffilter (?P x) ?BR"
  have fsAL: "fset ?AL = enc_tuple lc ` ?L" and fsBR: "fset ?BR = enc_tuple rc ` ?R"
    by (rule vset_enc_rel[OF wfl]) (rule vset_enc_rel[OF wfr])
  have vfv_cond: "vfv ?cond \<subseteq> {v_x, v_y}" unfolding cond_def by (auto simp: vfv_conj)
  have vfv_merged: "vfv ?merged \<subseteq> {v_x, v_y}" unfolding merged_def by (auto simp: vfv_list_expr split: if_splits)
  have body_eq: "(\<lambda>y a2. veval (?E(v_acc := a, v_x := x, v_acc2 := a2, v_y := y)) ?body)
      = (\<lambda>y a2. if ?P x y then VSet (finsert (?g x y) (vset a2)) else a2)" for a x
  proof (intro ext)
    fix y a2
    have "veval (?E(v_acc := a, v_x := x, v_acc2 := a2, v_y := y)) ?cond = veval (cenv(v_x := x, v_y := y)) ?cond"
      by (rule veval_cong) (use vfv_cond in auto)
    moreover have "veval (?E(v_acc := a, v_x := x, v_acc2 := a2, v_y := y)) ?merged = ?g x y"
      by (rule veval_cong) (use vfv_merged in auto)
    ultimately show "veval (?E(v_acc := a, v_x := x, v_acc2 := a2, v_y := y)) ?body
        = (if ?P x y then VSet (finsert (?g x y) (vset a2)) else a2)" by simp
  qed
  have inner_eq: "veval (?E(v_acc := a, v_x := x)) ?inner
      = (if ffilter (?P x) ?BR = {||} then a else VSet (vset a |\<union>| ?G x))" for a x
  proof -
    have "veval (?E(v_acc := a, v_x := x)) ?inner
        = ffold (\<lambda>y a2. if ?P x y then VSet (finsert (?g x y) (vset a2)) else a2) a ?BR"
      unfolding veval_SetFold body_eq by simp
    also have "\<dots> = (if ffilter (?P x) ?BR = {||} then a else VSet (vset a |\<union>| ?G x))"
      by (rule vfold_insert_if_gen)
    finally show ?thesis .
  qed
  have outer_eq: "(\<lambda>x a. veval (?E(v_acc := a, v_x := x)) ?inner)
      = (\<lambda>x a. if ?G x = {||} then a else VSet (vset a |\<union>| ?G x))"
    unfolding inner_eq by (simp add: fun_eq_iff)
  have fold: "veval ?E (SetFold (Var v_a) empty_set v_acc v_x ?inner) = VSet ({||} |\<union>| ffUnion (?G |`| ?AL))"
  proof -
    have "veval ?E (SetFold (Var v_a) empty_set v_acc v_x ?inner)
        = ffold (\<lambda>x a. if ?G x = {||} then a else VSet (vset a |\<union>| ?G x)) (VSet {||}) ?AL"
      unfolding veval_SetFold[of ?E "Var v_a"] outer_eq by simp
    also have "\<dots> = VSet ({||} |\<union>| ffUnion (?G |`| ?AL))" by (rule vfold_union_gen)
    finally show ?thesis .
  qed
  have Pj: "?P (enc_tuple lc wl) (enc_tuple rc wr) \<longleftrightarrow> (\<forall>c \<in> dom wl \<inter> dom wr. wl c = wr c)"
    if wl: "wl \<in> ?L" and wr: "wr \<in> ?R" for wl wr
  proof -
    have dl: "dom wl = set lc" "\<forall>x\<in>set lc. is_int (the (wl x))" using wfl wl by (auto simp: wf_rel_def)
    have dr: "dom wr = set rc" "\<forall>x\<in>set rc. is_int (the (wr x))" using wfr wr by (auto simp: wf_rel_def)
    have sh: "set ?shared = dom wl \<inter> dom wr" using dl(1) dr(1) by auto
    have "?P (enc_tuple lc wl) (enc_tuple rc wr) \<longleftrightarrow> (\<forall>c \<in> set ?shared. wl c = wr c)"
      unfolding cond_def by (rule join_cond_sem[OF dl dr]) auto
    then show ?thesis unfolding sh .
  qed
  have gj: "?g (enc_tuple lc wl) (enc_tuple rc wr) = enc_tuple ?cs (wl ++ wr)"
    if wl: "wl \<in> ?L" and wr: "wr \<in> ?R" and jc: "\<forall>c \<in> dom wl \<inter> dom wr. wl c = wr c" for wl wr
  proof -
    have dl: "dom wl = set lc" using wfl wl by (auto simp: wf_rel_def)
    have dr: "dom wr = set rc" using wfr wr by (auto simp: wf_rel_def)
    show ?thesis unfolding merged_def by (rule merged_sem[OF dl dr jc]) auto
  qed
  have img: "fset (ffUnion (?G |`| ?AL)) = enc_tuple ?cs ` tjoin ?L ?R"
  proof (intro set_eqI iffI)
    fix e assume "e \<in> fset (ffUnion (?G |`| ?AL))"
    then obtain x y where x: "x \<in> fset ?AL" and y: "y \<in> fset ?BR" and P: "?P x y" and e: "e = ?g x y"
      by (auto simp: ffUnion.rep_eq fimage.rep_eq ffilter.rep_eq)
    from x obtain wl where wl: "wl \<in> ?L" "x = enc_tuple lc wl" unfolding fsAL by auto
    from y obtain wr where wr: "wr \<in> ?R" "y = enc_tuple rc wr" unfolding fsBR by auto
    have jc: "\<forall>c \<in> dom wl \<inter> dom wr. wl c = wr c" using P Pj[OF wl(1) wr(1)] unfolding wl(2) wr(2) by simp
    have "e = enc_tuple ?cs (wl ++ wr)" using e gj[OF wl(1) wr(1) jc] unfolding wl(2) wr(2) by simp
    then show "e \<in> enc_tuple ?cs ` tjoin ?L ?R" using wl(1) wr(1) jc unfolding tjoin_def by blast
  next
    fix e assume "e \<in> enc_tuple ?cs ` tjoin ?L ?R"
    then obtain wl wr where wl: "wl \<in> ?L" and wr: "wr \<in> ?R" and jc: "\<forall>c \<in> dom wl \<inter> dom wr. wl c = wr c"
      and e: "e = enc_tuple ?cs (wl ++ wr)" unfolding tjoin_def by blast
    have P: "?P (enc_tuple lc wl) (enc_tuple rc wr)" using Pj[OF wl wr] jc by simp
    have e': "e = ?g (enc_tuple lc wl) (enc_tuple rc wr)" using e gj[OF wl wr jc] by simp
    have mem: "enc_tuple lc wl \<in> fset ?AL" "enc_tuple rc wr \<in> fset ?BR" using wl wr unfolding fsAL fsBR by auto
    have "?G (enc_tuple lc wl) \<in> fset (?G |`| ?AL)" using mem(1) by (simp add: fimage.rep_eq)
    moreover have "e \<in> fset (?G (enc_tuple lc wl))" using mem(2) P e' by (auto simp: fimage.rep_eq ffilter.rep_eq)
    ultimately show "e \<in> fset (ffUnion (?G |`| ?AL))" unfolding ffUnion.rep_eq by (rule UN_I)
  qed
  have "\<rho> nm t = seval \<rho> (comp_join lnm lc rnm rc) t" using model_def[OF model D] by simp
  also have "\<dots> = Some (veval ?E (SetFold (Var v_a) empty_set v_acc v_x ?inner))"
    unfolding comp_join_def Let_def seval_SLift2[OF good_ticks_ref[OF l] good_ticks_ref[OF r]]
      seval_SRef good_the[OF l] good_the[OF r] cond_def[symmetric] merged_def[symmetric] ..
  also have "\<dots> = Some (VSet ({||} |\<union>| ffUnion (?G |`| ?AL)))" unfolding fold ..
  also have "\<dots> = Some (enc_rel ?cs (tjoin ?L ?R))"
    unfolding enc_rel_def img[symmetric] by (simp add: fset_inverse)
  finally show ?thesis .
qed

end

subsection \<open>compile_antijoin\<close>

lemma veval_Lit: "veval E (Lit v) = v"
  by simp

lemma enc_tuple_inj':
  assumes "dom w = set cs" "\<forall>x\<in>set cs. is_int (the (w x))"
    and "dom w' = set cs" "\<forall>x\<in>set cs. is_int (the (w' x))"
    and "enc_tuple cs w = enc_tuple cs w'"
  shows "w = w'"
  using enc_tuple_inj[of cs "{w, w'}" w w'] assms by (simp add: wf_rel_def)

lemma enc_tuple_restrict: "set cs \<subseteq> X \<Longrightarrow> enc_tuple cs (w |` X) = enc_tuple cs w"
  by (auto simp: enc_tuple_def restrict_map_def)

context compiled
begin

lemma comp_antijoin_sem:
  assumes l: "good lnm lc \<phi>" and r: "good rnm rc \<psi>"
    and wfl: "wf_rel lc (tsl \<sigma> \<phi> t)" and wfr: "wf_rel rc (tsl \<sigma> \<psi> t)"
    and sub: "set rc \<subseteq> set lc"
    and D: "(nm, comp_antijoin lnm lc rnm rc) \<in> set (tdefs S)"
  shows "\<rho> nm t = Some (enc_rel lc {w \<in> tsl \<sigma> \<phi> t. w |` set rc \<notin> tsl \<sigma> \<psi> t})"
proof -
  let ?L = "tsl \<sigma> \<phi> t" and ?R = "tsl \<sigma> \<psi> t"
  let ?E = "cenv(v_b := enc_rel rc ?R, v_a := enc_rel lc ?L)"
  let ?AL = "vset (enc_rel lc ?L)" and ?BR = "vset (enc_rel rc ?R)"
  let ?proj = "\<lambda>x. veval (cenv(v_x := x)) (tuple_from v_x (map (idx lc) rc))"
  let ?P = "\<lambda>x. \<not> ?proj x |\<in>| ?BR"
  let ?body = "If (SetContains (Var v_b) (tuple_from v_x (map (idx lc) rc))) (Var v_acc) (SetAdd (Var v_acc) (Var v_x))"
  have fsAL: "fset ?AL = enc_tuple lc ` ?L" and fsBR: "fset ?BR = enc_tuple rc ` ?R"
    by (rule vset_enc_rel[OF wfl]) (rule vset_enc_rel[OF wfr])
  have body_eq: "(\<lambda>x a. veval (?E(v_acc := a, v_x := x)) ?body) = (\<lambda>x a. if ?P x then VSet (finsert x (vset a)) else a)"
  proof (intro ext)
    fix x a
    have "veval (?E(v_acc := a, v_x := x)) (tuple_from v_x (map (idx lc) rc)) = ?proj x"
      by (rule veval_cong) (use vfv_tuple_from in auto)
    then show "veval (?E(v_acc := a, v_x := x)) ?body = (if ?P x then VSet (finsert x (vset a)) else a)" by simp
  qed
  have Ea: "?E v_a = enc_rel lc ?L" by simp
  have fold: "veval ?E (SetFold (Var v_a) empty_set v_acc v_x ?body) = VSet ({||} |\<union>| (\<lambda>v. v) |`| ffilter ?P ?AL)"
    unfolding veval_SetFold body_eq veval_Var veval_Lit Ea by (rule vfold_insert_if)
  have memR: "?proj (enc_tuple lc w) |\<in>| ?BR \<longleftrightarrow> w |` set rc \<in> ?R" if w: "w \<in> ?L" for w
  proof -
    have dw: "dom w = set lc" "\<forall>x\<in>set lc. is_int (the (w x))" using wfl w by (auto simp: wf_rel_def)
    have pr: "?proj (enc_tuple lc w) = enc_tuple rc w" by (rule proj_enc_tuple[OF sub])
    have re: "enc_tuple rc w = enc_tuple rc (w |` set rc)" by (simp add: enc_tuple_restrict)
    have dres: "dom (w |` set rc) = set rc" "\<forall>x\<in>set rc. is_int (the ((w |` set rc) x))"
      using dw sub by auto
    show ?thesis
    proof
      assume "?proj (enc_tuple lc w) |\<in>| ?BR"
      then obtain w' where w': "w' \<in> ?R" "enc_tuple rc (w |` set rc) = enc_tuple rc w'"
        unfolding pr re fsBR by auto
      have dw': "dom w' = set rc" "\<forall>x\<in>set rc. is_int (the (w' x))" using wfr w'(1) by (auto simp: wf_rel_def)
      have "w |` set rc = w'" by (rule enc_tuple_inj'[OF dres(1) dres(2) dw'(1) dw'(2) w'(2)])
      then show "w |` set rc \<in> ?R" using w'(1) by simp
    next
      assume "w |` set rc \<in> ?R"
      then have "enc_tuple rc (w |` set rc) \<in> fset ?BR" unfolding fsBR by simp
      then show "?proj (enc_tuple lc w) |\<in>| ?BR" unfolding pr re .
    qed
  qed
  have img: "fset (ffilter ?P ?AL) = enc_tuple lc ` {w \<in> ?L. w |` set rc \<notin> ?R}"
  proof (intro set_eqI iffI)
    fix e assume "e \<in> fset (ffilter ?P ?AL)"
    then have e: "e \<in> fset ?AL" "?P e" by (auto simp: ffilter.rep_eq)
    from e(1) obtain w where w: "w \<in> ?L" "e = enc_tuple lc w" unfolding fsAL by auto
    have "w |` set rc \<notin> ?R" using e(2) memR[OF w(1)] unfolding w(2) by simp
    then show "e \<in> enc_tuple lc ` {w \<in> ?L. w |` set rc \<notin> ?R}" using w by blast
  next
    fix e assume "e \<in> enc_tuple lc ` {w \<in> ?L. w |` set rc \<notin> ?R}"
    then obtain w where w: "w \<in> ?L" "w |` set rc \<notin> ?R" "e = enc_tuple lc w" by blast
    have "?P e" using memR[OF w(1)] w(2) unfolding w(3) by simp
    moreover have "e \<in> fset ?AL" using w(1) unfolding w(3) fsAL by simp
    ultimately show "e \<in> fset (ffilter ?P ?AL)" by (auto simp: ffilter.rep_eq)
  qed
  have "\<rho> nm t = seval \<rho> (comp_antijoin lnm lc rnm rc) t" using model_def[OF model D] by simp
  also have "\<dots> = Some (veval ?E (SetFold (Var v_a) empty_set v_acc v_x ?body))"
    unfolding comp_antijoin_def seval_SLift2[OF good_ticks_ref[OF l] good_ticks_ref[OF r]]
      seval_SRef good_the[OF l] good_the[OF r] ..
  also have "\<dots> = Some (VSet ({||} |\<union>| (\<lambda>v. v) |`| ffilter ?P ?AL))" unfolding fold ..
  also have "\<dots> = Some (VSet (ffilter ?P ?AL))" by simp
  also have "\<dots> = Some (enc_rel lc {w \<in> ?L. w |` set rc \<notin> ?R})"
  proof -
    have "ffilter ?P ?AL = Abs_fset (enc_tuple lc ` {w \<in> ?L. w |` set rc \<notin> ?R})"
      using img by (metis fset_inverse)
    then show ?thesis by (simp add: enc_rel_def)
  qed
  finally show ?thesis .
qed

end

subsection \<open>Pointwise stream lemmas (for recursively defined streams)\<close>

lemma sig_Some: "s t = Some v \<Longrightarrow> sig s t = Some v"
  by (simp add: sig_def)

lemma seval_SLift2_pt:
  assumes "seval \<rho> s1 t = Some v1" "seval \<rho> s2 t = Some v2"
  shows "seval \<rho> (SLift [s1, s2] [x, y] b) t = Some (veval (cenv(y := v2, x := v1)) b)"
  using assms by (auto simp: Let_def sig_Some)

lemma seval_SLift4_pt:
  assumes "seval \<rho> s1 t = Some v1" "seval \<rho> s2 t = Some v2" "seval \<rho> s3 t = Some v3" "seval \<rho> s4 t = Some v4"
  shows "seval \<rho> (SLift [s1, s2, s3, s4] [x, y, z, u] b) t = Some (veval (cenv(u := v4, z := v3, y := v2, x := v1)) b)"
  using assms by (auto simp: Let_def sig_Some)

lemma last_before_Suc:
  assumes "s t \<noteq> None"
  shows "last_before s (Suc t) = s t"
proof -
  have "(GREATEST t'. t' < Suc t \<and> s t' \<noteq> None) = t" using assms by (intro Greatest_equality) auto
  then show ?thesis using assms by (auto simp: last_before_def)
qed

lemma seval_last_merge_pt:
  assumes ts: "ticks (\<rho> mf_ts)" and x: "t = 0 \<or> \<rho> x (t - 1) \<noteq> None"
  shows "seval \<rho> (SMerge (SLast (SRef x) (SRef mf_ts)) d) t = (if t = 0 then seval \<rho> d 0 else \<rho> x (t - 1))"
proof (cases t)
  case 0
  then show ?thesis by (auto split: option.splits)
next
  case (Suc t')
  then have "\<rho> x t' \<noteq> None" using x by simp
  then show ?thesis
    using Suc ts[unfolded ticks_def, THEN spec, of "Suc t'"] last_before_Suc[of "\<rho> x" t']
    by (auto split: option.splits)
qed

lemma wf_rel_Un: "wf_rel cs R \<Longrightarrow> wf_rel cs R' \<Longrightarrow> wf_rel cs (R \<union> R')"
proof -
  assume a: "wf_rel cs R" "wf_rel cs R'"
  have "dom w = set cs \<and> (\<forall>x\<in>set cs. is_int (the (w x)))" if "w \<in> R \<union> R'" for w
    using that a[unfolded wf_rel_def, THEN conjunct2] by (elim UnE) (drule bspec, assumption, assumption)+
  then show ?thesis using a unfolding wf_rel_def by (intro conjI ballI) auto
qed

lemma wf_rel_subset:
  assumes wf: "wf_rel cs R" and sub: "R' \<subseteq> R"
  shows "wf_rel cs R'"
proof -
  have fin: "finite R'" using wf sub by (auto simp: wf_rel_def intro: finite_subset)
  have "dom w = set cs \<and> (\<forall>x\<in>set cs. is_int (the (w x)))" if "w \<in> R'" for w
    using bspec[OF wf[unfolded wf_rel_def, THEN conjunct2] subsetD[OF sub that]] .
  then show ?thesis using fin unfolding wf_rel_def by (intro conjI ballI) auto
qed

lemma wf_rel_empty: "wf_rel cs {}"
  by (simp add: wf_rel_def)

lemma wf_t_since:
  assumes "\<And>t. wf_rel cs (b t)"
  shows "wf_rel cs (t_since neg X a b i)"
proof (induct i)
  case 0
  show ?case using assms by simp
next
  case (Suc i)
  have "wf_rel cs {w \<in> t_since neg X a b i. (w |` X \<in> a (Suc i)) \<noteq> neg}"
    by (rule wf_rel_subset[OF Suc]) auto
  then show ?case unfolding t_since.simps(2) by (rule wf_rel_Un[OF assms])
qed

lemma enc_restrict_mem:
  assumes wf: "wf_rel cs R" and dw: "dom w = set cs'" "\<forall>x\<in>set cs'. is_int (the (w x))"
    and sub: "set cs \<subseteq> set cs'"
  shows "enc_tuple cs w |\<in>| vset (enc_rel cs R) \<longleftrightarrow> w |` set cs \<in> R"
proof -
  have re: "enc_tuple cs w = enc_tuple cs (w |` set cs)" by (simp add: enc_tuple_restrict)
  have dres: "dom (w |` set cs) = set cs" "\<forall>x\<in>set cs. is_int (the ((w |` set cs) x))"
    using dw sub by auto
  show ?thesis
  proof
    assume "enc_tuple cs w |\<in>| vset (enc_rel cs R)"
    then obtain w' where w': "w' \<in> R" "enc_tuple cs (w |` set cs) = enc_tuple cs w'"
      unfolding re vset_enc_rel[OF wf] by auto
    have dw': "dom w' = set cs" "\<forall>x\<in>set cs. is_int (the (w' x))" using wf w'(1) by (auto simp: wf_rel_def)
    have "w |` set cs = w'" by (rule enc_tuple_inj'[OF dres(1) dres(2) dw'(1) dw'(2) w'(2)])
    then show "w |` set cs \<in> R" using w'(1) by simp
  next
    assume "w |` set cs \<in> R"
    then have "enc_tuple cs (w |` set cs) \<in> fset (vset (enc_rel cs R))" unfolding vset_enc_rel[OF wf] by simp
    then show "enc_tuple cs w |\<in>| vset (enc_rel cs R)" unfolding re .
  qed
qed

subsection \<open>compile_since, interval [0, oo)\<close>

context compiled
begin

lemma comp_since_all_sem:
  assumes a: "good al alc \<alpha>" and b: "good be bec \<beta>"
    and wfa: "\<And>t. wf_rel alc (tsl \<sigma> \<alpha> t)" and wfb: "\<And>t. wf_rel bec (tsl \<sigma> \<beta> t)"
    and sub: "set alc \<subseteq> set bec"
    and D: "set (since_all_defs neg nm al alc be bec) \<subseteq> set (tdefs S)"
  shows "\<rho> nm t = Some (enc_rel bec (t_since neg (set alc) (tsl \<sigma> \<alpha>) (tsl \<sigma> \<beta>) t))"
proof -
  let ?A = "tsl \<sigma> \<alpha>" and ?B = "tsl \<sigma> \<beta>"
  let ?TS = "t_since neg (set alc) ?A ?B"
  define PV where "PV = (\<lambda>i. if i = 0 then {} else ?TS (i - 1))"
  let ?prev = "Sfx nm ''prev''" and ?keep = "Sfx nm ''keep''"
  let ?proj = "tuple_from v_t (map (idx bec) alc)"
  define kp where "kp = (if neg then If (SetContains (Var v_a) ?proj) (Var v_acc) (SetAdd (Var v_acc) (Var v_t))
                     else If (SetContains (Var v_a) ?proj) (SetAdd (Var v_acc) (Var v_t)) (Var v_acc))"
  have Dp: "(?prev, SMerge (SLast (SRef nm) (SRef mf_ts)) (SRef mf_tick)) \<in> set (tdefs S)"
    and Dk: "(?keep, SLift [SRef ?prev, SRef al] [v_p, v_a] (SetFold (Var v_p) empty_set v_acc v_t kp)) \<in> set (tdefs S)"
    and Dn: "(nm, SLift [SRef be, SRef ?keep] [v_b, v_k] (SetUnion (Var v_b) (Var v_k))) \<in> set (tdefs S)"
    using D unfolding since_all_defs_def Let_def kp_def by auto
  have wfTS: "wf_rel bec (?TS i)" for i by (rule wf_t_since) (rule wfb)
  have wfPV: "wf_rel bec (PV i)" for i
  proof (cases i)
    case 0 then show ?thesis by (simp add: PV_def wf_rel_empty)
  next
    case (Suc j) then show ?thesis by (simp add: PV_def wfTS)
  qed
  have TS_step: "?TS i = ?B i \<union> {w \<in> PV i. (w |` set alc \<in> ?A i) \<noteq> neg}" for i
    by (cases i) (simp_all add: PV_def)
  have step: "\<rho> nm i = Some (enc_rel bec (?TS i))"
    if ih: "i = 0 \<or> \<rho> nm (i - 1) = Some (enc_rel bec (?TS (i - 1)))" for i
  proof -
    have pv: "\<rho> ?prev i = Some (enc_rel bec (PV i))"
    proof -
      have "\<rho> ?prev i = seval \<rho> (SMerge (SLast (SRef nm) (SRef mf_ts)) (SRef mf_tick)) i"
        using model_def[OF model Dp] by simp
      also have "\<dots> = (if i = 0 then seval \<rho> (SRef mf_tick) 0 else \<rho> nm (i - 1))"
        by (rule seval_last_merge_pt[where \<rho> = \<rho> and x = nm, OF ticks_ts]) (use ih in auto)
      also have "\<dots> = Some (enc_rel bec (PV i))"
        using ih unfolding PV_def by (auto simp: enc_rel_def Abs_fset_empty)
      finally show ?thesis .
    qed
    let ?AL = "vset (enc_rel alc (?A i))" and ?PVS = "vset (enc_rel bec (PV i))"
    let ?P = "\<lambda>x. (veval (cenv(v_t := x)) ?proj |\<in>| ?AL) \<noteq> neg"
    let ?E = "cenv(v_a := enc_rel alc (?A i), v_p := enc_rel bec (PV i))"
    have body_eq: "(\<lambda>x acc. veval (?E(v_acc := acc, v_t := x)) kp)
        = (\<lambda>x acc. if ?P x then VSet (finsert x (vset acc)) else acc)"
    proof (intro ext)
      fix x acc
      have "veval (?E(v_acc := acc, v_t := x)) ?proj = veval (cenv(v_t := x)) ?proj"
        by (rule veval_cong) (use vfv_tuple_from in auto)
      then show "veval (?E(v_acc := acc, v_t := x)) kp = (if ?P x then VSet (finsert x (vset acc)) else acc)"
        by (cases neg) (simp_all add: kp_def)
    qed
    have Ep: "?E v_p = enc_rel bec (PV i)" by simp
    have fold: "veval ?E (SetFold (Var v_p) empty_set v_acc v_t kp) = VSet ({||} |\<union>| (\<lambda>v. v) |`| ffilter ?P ?PVS)"
      unfolding veval_SetFold body_eq veval_Var veval_Lit Ep by (rule vfold_insert_if)
    have memA: "?P (enc_tuple bec w) \<longleftrightarrow> (w |` set alc \<in> ?A i) \<noteq> neg" if w: "w \<in> PV i" for w
    proof -
      have dw: "dom w = set bec" "\<forall>x\<in>set bec. is_int (the (w x))" using wfPV[of i] w by (auto simp: wf_rel_def)
      have pr: "veval (cenv(v_t := enc_tuple bec w)) ?proj = enc_tuple alc w" by (rule proj_enc_tuple[OF sub])
      show ?thesis unfolding pr enc_restrict_mem[OF wfa dw sub] ..
    qed
    let ?K = "{w \<in> PV i. (w |` set alc \<in> ?A i) \<noteq> neg}"
    have img: "fset (ffilter ?P ?PVS) = enc_tuple bec ` ?K"
    proof (intro set_eqI iffI)
      fix e assume "e \<in> fset (ffilter ?P ?PVS)"
      then have e: "e \<in> fset ?PVS" "?P e" by (auto simp: ffilter.rep_eq)
      from e(1) obtain w where w: "w \<in> PV i" "e = enc_tuple bec w" unfolding vset_enc_rel[OF wfPV] by auto
      have "(w |` set alc \<in> ?A i) \<noteq> neg" using e(2) memA[OF w(1)] unfolding w(2) by simp
      then show "e \<in> enc_tuple bec ` ?K" using w by blast
    next
      fix e assume "e \<in> enc_tuple bec ` ?K"
      then obtain w where w: "w \<in> PV i" "(w |` set alc \<in> ?A i) \<noteq> neg" "e = enc_tuple bec w" by blast
      have "?P e" using memA[OF w(1)] w(2) unfolding w(3) by simp
      moreover have "e \<in> fset ?PVS" using w(1) unfolding w(3) vset_enc_rel[OF wfPV] by simp
      ultimately show "e \<in> fset (ffilter ?P ?PVS)" by (auto simp: ffilter.rep_eq)
    qed
    have fi: "ffilter ?P ?PVS = Abs_fset (enc_tuple bec ` ?K)" using img by (metis fset_inverse)
    have finK: "finite ?K"
    proof (rule finite_subset[of _ "PV i"])
      show "?K \<subseteq> PV i" by blast
      show "finite (PV i)" using wfPV[of i] by (simp add: wf_rel_def)
    qed
    have finB: "finite (?B i)" using wfb[of i] by (simp add: wf_rel_def)
    have kp_val: "\<rho> ?keep i = Some (VSet ({||} |\<union>| (\<lambda>v. v) |`| ffilter ?P ?PVS))"
    proof -
      have "\<rho> ?keep i = seval \<rho> (SLift [SRef ?prev, SRef al] [v_p, v_a] (SetFold (Var v_p) empty_set v_acc v_t kp)) i"
        using model_def[OF model Dk] by simp
      also have "\<dots> = Some (veval ?E (SetFold (Var v_p) empty_set v_acc v_t kp))"
        by (rule seval_SLift2_pt) (simp_all add: pv a[unfolded good_def])
      also have "\<dots> = Some (VSet ({||} |\<union>| (\<lambda>v. v) |`| ffilter ?P ?PVS))" unfolding fold ..
      finally show ?thesis .
    qed
    have "\<rho> nm i = seval \<rho> (SLift [SRef be, SRef ?keep] [v_b, v_k] (SetUnion (Var v_b) (Var v_k))) i"
      using model_def[OF model Dn] by simp
    also have "\<dots> = Some (veval (cenv(v_k := VSet ({||} |\<union>| (\<lambda>v. v) |`| ffilter ?P ?PVS), v_b := enc_rel bec (?B i)))
        (SetUnion (Var v_b) (Var v_k)))"
      by (rule seval_SLift2_pt) (simp_all add: kp_val b[unfolded good_def])
    also have "\<dots> = Some (VSet (vset (enc_rel bec (?B i)) |\<union>| ffilter ?P ?PVS))" by simp
    also have "\<dots> = Some (enc_rel bec (?TS i))"
    proof -
      have "fset (vset (enc_rel bec (?B i)) |\<union>| ffilter ?P ?PVS) = enc_tuple bec ` (?B i \<union> ?K)"
        unfolding union_fset img vset_enc_rel[OF wfb] by (simp add: image_Un)
      then have "vset (enc_rel bec (?B i)) |\<union>| ffilter ?P ?PVS = Abs_fset (enc_tuple bec ` (?B i \<union> ?K))"
        by (metis fset_inverse)
      then show ?thesis unfolding TS_step[of i] enc_rel_def by simp
    qed
    finally show ?thesis .
  qed
  show ?thesis
  proof (induct t)
    case 0
    show ?case by (rule step) simp
  next
    case (Suc t)
    show ?case by (rule step) (use Suc in simp)
  qed
qed

end

subsection \<open>compile_since, metric case: the anchor register\<close>

lemma veval_If: "veval E (If c a b) = (if vbool (veval E c) then veval E a else veval E b)"
  by simp

lemma veval_Let: "veval E (Let x e b) = veval (E(x := veval E e)) b"
  by simp

lemma vfold_insert:
  "ffold (\<lambda>v a. VSet (finsert (g v) (vset a))) (VSet A) S = VSet (A |\<union>| g |`| S)"
proof -
  interpret comp_fun_commute "\<lambda>v a. VSet (finsert (g v) (vset a))"
    by unfold_locales (auto simp: fun_eq_iff)
  show ?thesis by (induct S) (auto simp: fset_eq_iff)
qed

text \<open>Anchors (timestamp, tuple) are encoded as lists with the timestamp in front.\<close>

definition enc_anchor :: "nat list \<Rightarrow> nat \<times> tuple \<Rightarrow> val" where
  "enc_anchor cs a = VList (VInt (int (fst a)) # map (\<lambda>x. VInt (ed_int (the (snd a x)))) cs)"

definition enc_areg :: "nat list \<Rightarrow> (nat \<times> tuple) set \<Rightarrow> val" where
  "enc_areg cs R = VSet (Abs_fset (enc_anchor cs ` R))"

definition wf_areg :: "nat list \<Rightarrow> (nat \<times> tuple) set \<Rightarrow> bool" where
  "wf_areg cs R \<longleftrightarrow> finite R \<and> (\<forall>a \<in> R. dom (snd a) = set cs \<and> (\<forall>x \<in> set cs. is_int (the (snd a x))))"

lemma enc_anchor_tail: "VList (tl (vlist (enc_anchor cs a))) = enc_tuple cs (snd a)"
  by (simp add: enc_anchor_def enc_tuple_def)

lemma vset_enc_areg: "wf_areg cs R \<Longrightarrow> fset (vset (enc_areg cs R)) = enc_anchor cs ` R"
  by (simp add: enc_areg_def wf_areg_def)

lemma wf_areg_empty: "wf_areg cs {}"
  by (simp add: wf_areg_def)

lemma wf_areg_subset:
  assumes wf: "wf_areg cs R" and sub: "R' \<subseteq> R"
  shows "wf_areg cs R'"
proof -
  have fin: "finite R'" using wf sub by (auto simp: wf_areg_def intro: finite_subset)
  have "dom (snd a) = set cs \<and> (\<forall>x\<in>set cs. is_int (the (snd a x)))" if "a \<in> R'" for a
    using bspec[OF wf[unfolded wf_areg_def, THEN conjunct2] subsetD[OF sub that]] .
  then show ?thesis using fin unfolding wf_areg_def by (intro conjI ballI) auto
qed

lemma wf_areg_add:
  assumes wf: "wf_areg cs R" and wfB: "wf_rel cs B"
  shows "wf_areg cs (MFOTL_To_TeSSLa_Streams.anchor_add I n B R)"
proof -
  have sub: "MFOTL_To_TeSSLa_Streams.anchor_add I n B R \<subseteq> R \<union> Pair n ` B" by (auto simp: MFOTL_To_TeSSLa_Streams.anchor_add_def)
  have "finite (R \<union> Pair n ` B)" using wf wfB by (simp add: wf_areg_def wf_rel_def)
  then have fin: "finite (MFOTL_To_TeSSLa_Streams.anchor_add I n B R)" using sub by (rule finite_subset[rotated])
  have "dom (snd a) = set cs \<and> (\<forall>x\<in>set cs. is_int (the (snd a x)))" if "a \<in> MFOTL_To_TeSSLa_Streams.anchor_add I n B R" for a
  proof -
    from that sub have "a \<in> R \<or> (\<exists>w \<in> B. a = (n, w))" by auto
    then show ?thesis
    proof (elim disjE bexE)
      assume "a \<in> R"
      then show ?thesis using bspec[OF wf[unfolded wf_areg_def, THEN conjunct2]] by blast
    next
      fix w assume "w \<in> B" "a = (n, w)"
      then show ?thesis using bspec[OF wfB[unfolded wf_rel_def, THEN conjunct2]] by simp
    qed
  qed
  then show ?thesis using fin unfolding wf_areg_def by (intro conjI ballI) auto
qed

lemma wf_t_sinceM_reg:
  assumes "\<And>t. wf_rel cs (b t)"
  shows "wf_areg cs (t_sinceM_reg neg X I ts a b i)"
proof (induct i)
  case 0
  show ?case unfolding t_sinceM_reg.simps(1) by (rule wf_areg_add[OF wf_areg_empty assms])
next
  case (Suc i)
  have "wf_areg cs {tw \<in> t_sinceM_reg neg X I ts a b i.
      t_within I (ts (Suc i)) (fst tw) \<and> (snd tw |` X \<in> a (Suc i)) \<noteq> neg}"
    by (rule wf_areg_subset[OF Suc]) auto
  then show ?case unfolding t_sinceM_reg.simps(2) by (rule wf_areg_add[OF _ assms])
qed

lemma reg_ts_le:
  assumes "e \<in> t_sinceM_reg neg X I ts a b i" and mono: "\<And>j k. j \<le> k \<Longrightarrow> ts j \<le> ts k"
  shows "fst e \<le> ts i"
  using assms(1)
proof (induct i arbitrary: e)
  case 0
  then show ?case by (auto simp: MFOTL_To_TeSSLa_Streams.anchor_add_def)
next
  case (Suc i)
  from Suc.prems have "e \<in> t_sinceM_reg neg X I ts a b i \<or> fst e = ts (Suc i)"
    by (auto simp: MFOTL_To_TeSSLa_Streams.anchor_add_def)
  then show ?case
  proof (elim disjE)
    assume "e \<in> t_sinceM_reg neg X I ts a b i"
    then have "fst e \<le> ts i" by (rule Suc.hyps)
    also have "ts i \<le> ts (Suc i)" by (rule mono) simp
    finally show ?case .
  next
    assume "fst e = ts (Suc i)"
    then show ?case by simp
  qed
qed

lemma anchor_prune_sem:
  assumes "E v_tau = VInt (int n)" "E v_e = enc_anchor cs (m, w)" "m \<le> n"
  shows "vbool (veval E (anchor_prune I)) \<longleftrightarrow> t_within I n m"
  using assms by (cases "right I") (auto simp: anchor_prune_def t_within_def enc_anchor_def of_nat_diff)

lemma cont_sem:
  assumes wf: "wf_rel alc A" and dw: "dom w = set bec" "\<forall>x\<in>set bec. is_int (the (w x))"
    and sub: "set alc \<subseteq> set bec"
    and E: "E v_al = enc_rel alc A" "E v_e = enc_anchor bec (m, w)"
  shows "vbool (veval E (if neg then VNot (SetContains (Var v_al) (tuple_from v_e (map (\<lambda>c. idx bec c + 1) alc)))
      else SetContains (Var v_al) (tuple_from v_e (map (\<lambda>c. idx bec c + 1) alc))))
    \<longleftrightarrow> (w |` set alc \<in> A) \<noteq> neg"
proof -
  let ?l = "VInt (int m) # map (\<lambda>x. VInt (ed_int (the (w x)))) bec"
  have lt: "idx bec c < length bec" if "c \<in> set alc" for c
    using idx_nth[of c bec] sub that by auto
  have nth: "map (\<lambda>x. VInt (ed_int (the (w x)))) bec ! idx bec c = VInt (ed_int (the (w c)))" if "c \<in> set alc" for c
    using idx_nth[of c bec] sub that by (auto simp: nth_map)
  have "veval E (tuple_from v_e (map (\<lambda>c. idx bec c + 1) alc)) = VList (map (nth ?l) (map (\<lambda>c. idx bec c + 1) alc))"
    using E(2) by (intro veval_tuple_from) (auto simp: enc_anchor_def lt)
  also have "\<dots> = enc_tuple alc w"
    unfolding enc_tuple_def by (simp add: nth)
  finally have "veval E (tuple_from v_e (map (\<lambda>c. idx bec c + 1) alc)) = enc_tuple alc w" .
  then show ?thesis using enc_restrict_mem[OF wf dw sub] E(1) by (cases neg) simp_all
qed

context compiled
begin

lemma comp_since_metric_sem:
  assumes a: "good al alc \<alpha>" and b: "good be bec \<beta>"
    and wfa: "\<And>t. wf_rel alc (tsl \<sigma> \<alpha> t)" and wfb: "\<And>t. wf_rel bec (tsl \<sigma> \<beta> t)"
    and sub: "set alc \<subseteq> set bec"
    and D: "set (since_metric_defs neg nm I al alc be bec) \<subseteq> set (tdefs S)"
  shows "\<rho> nm t = Some (enc_rel bec (t_outp I (\<tau> \<sigma> t) (t_sinceM_reg neg (set alc) I (\<tau> \<sigma>) (tsl \<sigma> \<alpha>) (tsl \<sigma> \<beta>) t)))"
proof -
  let ?A = "tsl \<sigma> \<alpha>" and ?B = "tsl \<sigma> \<beta>"
  let ?REG = "t_sinceM_reg neg (set alc) I (\<tau> \<sigma>) ?A ?B"
  define PR where "PR = (\<lambda>i. if i = 0 then {} else ?REG (i - 1))"
  define KEPT where "KEPT = (\<lambda>i. {tw \<in> PR i. t_within I (\<tau> \<sigma> i) (fst tw) \<and> (snd tw |` set alc \<in> ?A i) \<noteq> neg})"
  let ?pv = "Sfx nm ''pv''" and ?reg = "Sfx nm ''reg''"
  define cont where "cont = (if neg then VNot (SetContains (Var v_al) (tuple_from v_e (map (\<lambda>c. idx bec c + 1) alc)))
     else SetContains (Var v_al) (tuple_from v_e (map (\<lambda>c. idx bec c + 1) alc)))"
  let ?KF = "SetFold (Var v_r) empty_set v_kacc v_e
      (If (VAnd (anchor_prune I) cont) (SetAdd (Var v_kacc) (Var v_e)) (Var v_kacc))"
  let ?AF = "SetFold (Var v_be) (Var v_kept) v_aacc v_v (anchor_add I v_aacc)"
  let ?OF = "SetFold (Var v_r) empty_set v_oacc v_eo
      (If (VGe (VSub (Var v_tau) (ListGet (Var v_eo) (lit_nat 0))) (lit_nat (left I)))
          (SetAdd (Var v_oacc) (ListTail (Var v_eo))) (Var v_oacc))"
  let ?key = "\<lambda>e. VList (tl (vlist e))"
  have Dp: "(?pv, SMerge (SLast (SRef ?reg) (SRef mf_ts)) (SRef mf_tick)) \<in> set (tdefs S)"
    and Dr: "(?reg, SLift [SRef ?pv, SRef al, SRef be, SRef mf_ts] [v_r, v_al, v_be, v_tau] (Let v_kept ?KF ?AF)) \<in> set (tdefs S)"
    and Do: "(nm, SLift [SRef ?reg, SRef mf_ts] [v_r, v_tau] ?OF) \<in> set (tdefs S)"
    using D unfolding since_metric_defs_def anchor_output_def Let_def cont_def by auto
  have wfREG: "wf_areg bec (?REG i)" for i by (rule wf_t_sinceM_reg) (rule wfb)
  have wfPR: "wf_areg bec (PR i)" for i
  proof (cases i)
    case 0 then show ?thesis by (simp add: PR_def wf_areg_empty)
  next
    case (Suc j) then show ?thesis by (simp add: PR_def wfREG)
  qed
  have REG_step: "?REG i = MFOTL_To_TeSSLa_Streams.anchor_add I (\<tau> \<sigma> i) (?B i) (KEPT i)" for i
    by (cases i) (simp_all add: PR_def KEPT_def)
  have PR_ts: "fst e \<le> \<tau> \<sigma> i" if "e \<in> PR i" for e i
  proof (cases i)
    case 0 then show ?thesis using that by (simp add: PR_def)
  next
    case (Suc j)
    then have "e \<in> ?REG j" using that by (simp add: PR_def)
    then have "fst e \<le> \<tau> \<sigma> j" by (rule reg_ts_le) simp
    also have "\<tau> \<sigma> j \<le> \<tau> \<sigma> (Suc j)" by simp
    finally show ?thesis using Suc by simp
  qed
  have wfKEPT: "wf_areg bec (KEPT i)" for i by (rule wf_areg_subset[OF wfPR]) (auto simp: KEPT_def)
  have step: "\<rho> ?reg i = Some (enc_areg bec (?REG i))"
    if ih: "i = 0 \<or> \<rho> ?reg (i - 1) = Some (enc_areg bec (?REG (i - 1)))" for i
  proof -
    have pv: "\<rho> ?pv i = Some (enc_areg bec (PR i))"
    proof -
      have "\<rho> ?pv i = seval \<rho> (SMerge (SLast (SRef ?reg) (SRef mf_ts)) (SRef mf_tick)) i"
        using model_def[OF model Dp] by simp
      also have "\<dots> = (if i = 0 then seval \<rho> (SRef mf_tick) 0 else \<rho> ?reg (i - 1))"
        by (rule seval_last_merge_pt[where \<rho> = \<rho> and x = ?reg, OF ticks_ts]) (use ih in auto)
      also have "\<dots> = Some (enc_areg bec (PR i))"
        using ih unfolding PR_def by (auto simp: enc_areg_def Abs_fset_empty)
      finally show ?thesis .
    qed
    let ?tau = "VInt (int (\<tau> \<sigma> i))"
    let ?E = "cenv(v_tau := ?tau, v_be := enc_rel bec (?B i), v_al := enc_rel alc (?A i), v_r := enc_areg bec (PR i))"
    let ?PRS = "vset (enc_areg bec (PR i))"
    let ?PK = "\<lambda>e. vbool (veval (cenv(v_tau := ?tau, v_al := enc_rel alc (?A i), v_e := e)) (VAnd (anchor_prune I) cont))"
    have vfv_prune: "vfv (anchor_prune I) \<subseteq> {v_tau, v_e}" by (cases "right I") (auto simp: anchor_prune_def)
    have vfv_cont: "vfv cont \<subseteq> {v_al, v_e}" unfolding cont_def using vfv_tuple_from[of v_e] by auto
    have kbody: "(\<lambda>e acc. veval (?E(v_kacc := acc, v_e := e))
        (If (VAnd (anchor_prune I) cont) (SetAdd (Var v_kacc) (Var v_e)) (Var v_kacc)))
        = (\<lambda>e acc. if ?PK e then VSet (finsert e (vset acc)) else acc)"
    proof (intro ext)
      fix e acc
      have "veval (?E(v_kacc := acc, v_e := e)) (VAnd (anchor_prune I) cont)
          = veval (cenv(v_tau := ?tau, v_al := enc_rel alc (?A i), v_e := e)) (VAnd (anchor_prune I) cont)"
        by (rule veval_cong) (use vfv_prune vfv_cont in auto)
      then show "veval (?E(v_kacc := acc, v_e := e))
          (If (VAnd (anchor_prune I) cont) (SetAdd (Var v_kacc) (Var v_e)) (Var v_kacc))
          = (if ?PK e then VSet (finsert e (vset acc)) else acc)" by simp
    qed
    have Er: "?E v_r = enc_areg bec (PR i)" by simp
    have kfold: "veval ?E ?KF = VSet ({||} |\<union>| (\<lambda>v. v) |`| ffilter ?PK ?PRS)"
      unfolding veval_SetFold kbody veval_Var veval_Lit Er by (rule vfold_insert_if)
    have PK_iff: "?PK (enc_anchor bec e) \<longleftrightarrow> t_within I (\<tau> \<sigma> i) (fst e) \<and> (snd e |` set alc \<in> ?A i) \<noteq> neg"
      if e: "e \<in> PR i" for e
    proof -
      obtain m w where [simp]: "e = (m, w)" by (cases e)
      have dw: "dom w = set bec" "\<forall>x\<in>set bec. is_int (the (w x))"
        using bspec[OF wfPR[of i, unfolded wf_areg_def, THEN conjunct2] e] by simp_all
      have mle: "m \<le> \<tau> \<sigma> i" using PR_ts[OF e] by simp
      let ?E1 = "cenv(v_tau := ?tau, v_al := enc_rel alc (?A i), v_e := enc_anchor bec (m, w))"
      have p: "vbool (veval ?E1 (anchor_prune I)) \<longleftrightarrow> t_within I (\<tau> \<sigma> i) m"
        by (rule anchor_prune_sem[OF _ _ mle]) simp_all
      have c: "vbool (veval ?E1 cont) \<longleftrightarrow> (w |` set alc \<in> ?A i) \<noteq> neg"
        unfolding cont_def by (rule cont_sem[OF wfa dw sub]) simp_all
      show ?thesis using p c by simp
    qed
    have kimg: "fset (ffilter ?PK ?PRS) = enc_anchor bec ` KEPT i"
    proof (intro set_eqI iffI)
      fix x assume "x \<in> fset (ffilter ?PK ?PRS)"
      then have x: "x \<in> fset ?PRS" "?PK x" by (auto simp: ffilter.rep_eq)
      from x(1) obtain e where e: "e \<in> PR i" "x = enc_anchor bec e" unfolding vset_enc_areg[OF wfPR] by auto
      have "e \<in> KEPT i" using x(2) PK_iff[OF e(1)] e(1) unfolding e(2) KEPT_def by simp
      then show "x \<in> enc_anchor bec ` KEPT i" using e(2) by blast
    next
      fix x assume "x \<in> enc_anchor bec ` KEPT i"
      then obtain e where e: "e \<in> KEPT i" "x = enc_anchor bec e" by blast
      have ePR: "e \<in> PR i" using e(1) by (simp add: KEPT_def)
      have "?PK x" using PK_iff[OF ePR] e(1) unfolding e(2) KEPT_def by simp
      moreover have "x \<in> fset ?PRS" using ePR unfolding e(2) vset_enc_areg[OF wfPR] by simp
      ultimately show "x \<in> fset (ffilter ?PK ?PRS)" by (auto simp: ffilter.rep_eq)
    qed
    have K_eq: "ffilter ?PK ?PRS = Abs_fset (enc_anchor bec ` KEPT i)" using kimg by (metis fset_inverse)
    have Kval: "VSet ({||} |\<union>| (\<lambda>v. v) |`| ffilter ?PK ?PRS) = enc_areg bec (KEPT i)"
      by (subst K_eq) (simp add: enc_areg_def)
    let ?E2 = "?E(v_kept := enc_areg bec (KEPT i))"
    let ?h = "\<lambda>v. VList (?tau # vlist v)"
    let ?KS = "vset (enc_areg bec (KEPT i))" and ?BS = "vset (enc_rel bec (?B i))"
    define ADD where "ADD = (if right I = \<infinity> then ffilter (\<lambda>v. \<not> fBex ?KS (\<lambda>e. ?key e = v)) ?BS else ?BS)"
    have abody: "(\<lambda>v acc. veval (?E2(v_aacc := acc, v_v := v)) (anchor_add I v_aacc))
       = (\<lambda>v acc. if right I = \<infinity> \<and> fBex (vset acc) (\<lambda>e. ?key e = v) then acc else VSet (finsert (?h v) (vset acc)))"
    proof (intro ext)
      fix v acc
      show "veval (?E2(v_aacc := acc, v_v := v)) (anchor_add I v_aacc)
          = (if right I = \<infinity> \<and> fBex (vset acc) (\<lambda>e. ?key e = v) then acc else VSet (finsert (?h v) (vset acc)))"
      proof (cases "right I")
        case (enat r)
        then show ?thesis by (simp add: anchor_add_def Let_def)
      next
        case infinity
        let ?E4 = "?E2(v_aacc := acc, v_v := v)"
        have unf: "anchor_add I v_aacc = If (SetFold (Var v_aacc) vfalse v_found v_e2
              (VOr (Var v_found) (VEq (ListTail (Var v_e2)) (Var v_v))))
            (Var v_aacc) (SetAdd (Var v_aacc) (ListPrepend (Var v_tau) (Var v_v)))"
          using infinity by (simp add: anchor_add_def Let_def)
        have F: "veval ?E4 (SetFold (Var v_aacc) vfalse v_found v_e2
              (VOr (Var v_found) (VEq (ListTail (Var v_e2)) (Var v_v))))
            = VBool (False \<or> fBex (vset acc) (\<lambda>e. ?key e = v))"
          unfolding veval_SetFold by (simp add: vfold_or)
        show ?thesis unfolding unf veval_If F using infinity by simp
      qed
    qed
    have Ekept: "?E2 v_kept = VSet ?KS" "?E2 v_be = enc_rel bec (?B i)" by (simp_all add: enc_areg_def)
    have afold: "veval ?E2 ?AF = VSet (?KS |\<union>| ?h |`| ADD)"
    proof (cases "right I")
      case (enat r)
      have abody': "(\<lambda>v acc. veval (?E2(v_aacc := acc, v_v := v)) (anchor_add I v_aacc))
          = (\<lambda>v acc. VSet (finsert (?h v) (vset acc)))"
        unfolding abody using enat by simp
      show ?thesis unfolding veval_SetFold abody' veval_Var Ekept vfold_insert ADD_def using enat by simp
    next
      case infinity
      have abody'': "(\<lambda>v acc. veval (?E2(v_aacc := acc, v_v := v)) (anchor_add I v_aacc))
          = (\<lambda>v acc. if fBex (vset acc) (\<lambda>e. ?key e = v) then acc else VSet (finsert (?h v) (vset acc)))"
        unfolding abody using infinity by simp
      have ADD': "ADD = ffilter (\<lambda>v. \<not> fBex ?KS (\<lambda>e. ?key e = v)) ?BS" using infinity by (simp add: ADD_def)
      show ?thesis unfolding veval_SetFold abody'' veval_Var Ekept ADD'
        by (rule vfold_insert_dedup) (auto simp: vset_enc_rel[OF wfb] enc_tuple_def)
    qed
    have reg_val: "\<rho> ?reg i = Some (VSet (?KS |\<union>| ?h |`| ADD))"
    proof -
      have "\<rho> ?reg i = seval \<rho> (SLift [SRef ?pv, SRef al, SRef be, SRef mf_ts] [v_r, v_al, v_be, v_tau] (Let v_kept ?KF ?AF)) i"
        using model_def[OF model Dr] by simp
      also have "\<dots> = Some (veval ?E (Let v_kept ?KF ?AF))"
        by (rule seval_SLift4_pt) (simp_all add: pv a[unfolded good_def] b[unfolded good_def])
      also have "\<dots> = Some (veval ?E2 ?AF)" unfolding veval_Let kfold Kval ..
      also have "\<dots> = Some (VSet (?KS |\<union>| ?h |`| ADD))" unfolding afold ..
      finally show ?thesis .
    qed
    have hB: "?h (enc_tuple bec w) = enc_anchor bec (\<tau> \<sigma> i, w)" for w
      by (simp add: enc_anchor_def enc_tuple_def)
    have keyK: "fBex ?KS (\<lambda>e. ?key e = enc_tuple bec w) \<longleftrightarrow> w \<in> snd ` KEPT i" if w: "w \<in> ?B i" for w
    proof -
      have dw: "dom w = set bec" "\<forall>x\<in>set bec. is_int (the (w x))" using wfb[of i] w by (auto simp: wf_rel_def)
      show ?thesis
      proof
        assume "fBex ?KS (\<lambda>e. ?key e = enc_tuple bec w)"
        then obtain e where e: "e \<in> KEPT i" "?key (enc_anchor bec e) = enc_tuple bec w"
          unfolding vset_enc_areg[OF wfKEPT] by auto
        have eq: "enc_tuple bec (snd e) = enc_tuple bec w" using e(2) by (simp add: enc_anchor_tail)
        have de: "dom (snd e) = set bec" "\<forall>x\<in>set bec. is_int (the (snd e x))"
          using bspec[OF wfKEPT[of i, unfolded wf_areg_def, THEN conjunct2] e(1)] by simp_all
        have "snd e = w" by (rule enc_tuple_inj'[OF de(1) de(2) dw(1) dw(2) eq])
        then show "w \<in> snd ` KEPT i" using e(1) by blast
      next
        assume "w \<in> snd ` KEPT i"
        then obtain e where e: "e \<in> KEPT i" "snd e = w" by blast
        then show "fBex ?KS (\<lambda>e. ?key e = enc_tuple bec w)"
          unfolding vset_enc_areg[OF wfKEPT] by (auto intro!: bexI[of _ "enc_anchor bec e"] simp: enc_anchor_tail)
      qed
    qed
    have aimg: "fset (?KS |\<union>| ?h |`| ADD) = enc_anchor bec ` MFOTL_To_TeSSLa_Streams.anchor_add I (\<tau> \<sigma> i) (?B i) (KEPT i)"
    proof (intro set_eqI iffI)
      fix x assume "x \<in> fset (?KS |\<union>| ?h |`| ADD)"
      then consider "x \<in> fset ?KS" | v where "v \<in> fset ADD" "x = ?h v" by (auto simp: fimage.rep_eq)
      then show "x \<in> enc_anchor bec ` MFOTL_To_TeSSLa_Streams.anchor_add I (\<tau> \<sigma> i) (?B i) (KEPT i)"
      proof cases
        case 1
        then show ?thesis unfolding vset_enc_areg[OF wfKEPT] by (auto simp: MFOTL_To_TeSSLa_Streams.anchor_add_def)
      next
        case 2
        have vBc: "v \<in> fset ?BS \<and> (right I = \<infinity> \<longrightarrow> \<not> fBex ?KS (\<lambda>e. ?key e = v))"
        proof (cases "right I = \<infinity>")
          case True then show ?thesis using 2(1) by (simp add: ADD_def ffilter.rep_eq)
        next
          case False
          then obtain r where r: "right I = enat r" by (cases "right I") auto
          then show ?thesis using 2(1) by (simp add: ADD_def r)
        qed
        note vB = vBc[THEN conjunct1] and vc = vBc[THEN conjunct2]
        from vB obtain w where w: "w \<in> ?B i" "v = enc_tuple bec w" unfolding vset_enc_rel[OF wfb] by auto
        have "right I = \<infinity> \<longrightarrow> w \<notin> snd ` KEPT i" using vc keyK[OF w(1)] unfolding w(2) by simp
        then have "(\<tau> \<sigma> i, w) \<in> MFOTL_To_TeSSLa_Streams.anchor_add I (\<tau> \<sigma> i) (?B i) (KEPT i)" using w(1) by (auto simp: MFOTL_To_TeSSLa_Streams.anchor_add_def)
        then show ?thesis unfolding 2(2) w(2) hB by (rule imageI)
      qed
    next
      fix x assume "x \<in> enc_anchor bec ` MFOTL_To_TeSSLa_Streams.anchor_add I (\<tau> \<sigma> i) (?B i) (KEPT i)"
      then obtain e where e: "e \<in> MFOTL_To_TeSSLa_Streams.anchor_add I (\<tau> \<sigma> i) (?B i) (KEPT i)" "x = enc_anchor bec e" by blast
      from e(1) consider "e \<in> KEPT i"
        | w where "e = (\<tau> \<sigma> i, w)" "w \<in> ?B i" "right I = \<infinity> \<longrightarrow> w \<notin> snd ` KEPT i"
        by (auto simp: MFOTL_To_TeSSLa_Streams.anchor_add_def)
      then show "x \<in> fset (?KS |\<union>| ?h |`| ADD)"
      proof cases
        case 1
        then show ?thesis using e(2) by (auto simp: vset_enc_areg[OF wfKEPT])
      next
        case 2
        have "enc_tuple bec w \<in> fset ?BS" using 2(2) unfolding vset_enc_rel[OF wfb] by simp
        moreover have "right I = \<infinity> \<longrightarrow> \<not> fBex ?KS (\<lambda>e. ?key e = enc_tuple bec w)" using 2(3) keyK[OF 2(2)] by simp
        ultimately have "enc_tuple bec w \<in> fset ADD" by (auto simp: ADD_def ffilter.rep_eq)
        then have "?h (enc_tuple bec w) \<in> fset (?h |`| ADD)" by (simp add: fimage.rep_eq)
        then show ?thesis unfolding e(2) 2(1) hB[symmetric] by simp
      qed
    qed
    have "?KS |\<union>| ?h |`| ADD = Abs_fset (enc_anchor bec ` ?REG i)"
      unfolding REG_step[of i] aimg[symmetric] by (rule fset_inverse[symmetric])
    then have "VSet (?KS |\<union>| ?h |`| ADD) = enc_areg bec (?REG i)" by (simp add: enc_areg_def)
    then show ?thesis unfolding reg_val by simp
  qed
  have reg: "\<rho> ?reg t = Some (enc_areg bec (?REG t))" for t
  proof (induct t)
    case 0
    show ?case by (rule step) simp
  next
    case (Suc t)
    show ?case by (rule step) (use Suc in simp)
  qed
  let ?tau = "VInt (int (\<tau> \<sigma> t))"
  let ?E3 = "cenv(v_tau := ?tau, v_r := enc_areg bec (?REG t))"
  let ?PO = "\<lambda>e. vbool (veval (cenv(v_tau := ?tau, v_eo := e))
      (VGe (VSub (Var v_tau) (ListGet (Var v_eo) (lit_nat 0))) (lit_nat (left I))))"
  let ?RS = "vset (enc_areg bec (?REG t))"
  have obody: "(\<lambda>e acc. veval (?E3(v_oacc := acc, v_eo := e))
      (If (VGe (VSub (Var v_tau) (ListGet (Var v_eo) (lit_nat 0))) (lit_nat (left I)))
          (SetAdd (Var v_oacc) (ListTail (Var v_eo))) (Var v_oacc)))
      = (\<lambda>e acc. if ?PO e then VSet (finsert (?key e) (vset acc)) else acc)"
    by (intro ext) simp
  have Er3: "?E3 v_r = enc_areg bec (?REG t)" by simp
  have ofold: "veval ?E3 ?OF = VSet ({||} |\<union>| ?key |`| ffilter ?PO ?RS)"
    unfolding veval_SetFold obody veval_Var veval_Lit Er3 by (rule vfold_insert_if)
  have PO_iff: "?PO (enc_anchor bec e) \<longleftrightarrow> left I \<le> \<tau> \<sigma> t - fst e" if e: "e \<in> ?REG t" for e
  proof -
    obtain m w where [simp]: "e = (m, w)" by (cases e)
    have "fst e \<le> \<tau> \<sigma> t" using e by (rule reg_ts_le) simp
    then have mle: "m \<le> \<tau> \<sigma> t" by simp
    have "int (left I) \<le> int (\<tau> \<sigma> t) - int m \<longleftrightarrow> left I \<le> \<tau> \<sigma> t - m"
      unfolding of_nat_diff[OF mle, symmetric] by (rule of_nat_le_iff)
    then show ?thesis by (simp add: enc_anchor_def)
  qed
  have oimg: "fset (?key |`| ffilter ?PO ?RS) = enc_tuple bec ` t_outp I (\<tau> \<sigma> t) (?REG t)"
  proof (intro set_eqI iffI)
    fix x assume "x \<in> fset (?key |`| ffilter ?PO ?RS)"
    then obtain y where y: "y \<in> fset ?RS" "?PO y" "x = ?key y" by (auto simp: fimage.rep_eq ffilter.rep_eq)
    from y(1) obtain e where e: "e \<in> ?REG t" "y = enc_anchor bec e" unfolding vset_enc_areg[OF wfREG] by auto
    have "left I \<le> \<tau> \<sigma> t - fst e" using y(2) PO_iff[OF e(1)] unfolding e(2) by simp
    then have "snd e \<in> t_outp I (\<tau> \<sigma> t) (?REG t)" using e(1) unfolding t_outp_def by (cases e) auto
    then show "x \<in> enc_tuple bec ` t_outp I (\<tau> \<sigma> t) (?REG t)" unfolding y(3) e(2) enc_anchor_tail by (rule imageI)
  next
    fix x assume "x \<in> enc_tuple bec ` t_outp I (\<tau> \<sigma> t) (?REG t)"
    then obtain w m where w: "(m, w) \<in> ?REG t" "left I \<le> \<tau> \<sigma> t - m" "x = enc_tuple bec w"
      unfolding t_outp_def by blast
    have "?PO (enc_anchor bec (m, w))" using PO_iff[OF w(1)] w(2) by simp
    moreover have "enc_anchor bec (m, w) \<in> fset ?RS" using w(1) unfolding vset_enc_areg[OF wfREG] by simp
    ultimately have "enc_anchor bec (m, w) \<in> fset (ffilter ?PO ?RS)" by (auto simp: ffilter.rep_eq)
    then have "?key (enc_anchor bec (m, w)) \<in> fset (?key |`| ffilter ?PO ?RS)" by (simp add: fimage.rep_eq)
    then show "x \<in> fset (?key |`| ffilter ?PO ?RS)" unfolding w(3) using enc_anchor_tail[of bec "(m, w)"] by simp
  qed
  have "\<rho> nm t = seval \<rho> (SLift [SRef ?reg, SRef mf_ts] [v_r, v_tau] ?OF) t" using model_def[OF model Do] by simp
  also have "\<dots> = Some (veval ?E3 ?OF)" by (rule seval_SLift2_pt) (simp_all add: reg)
  also have "\<dots> = Some (VSet ({||} |\<union>| ?key |`| ffilter ?PO ?RS))" unfolding ofold ..
  also have "\<dots> = Some (enc_rel bec (t_outp I (\<tau> \<sigma> t) (?REG t)))"
  proof -
    have "?key |`| ffilter ?PO ?RS = Abs_fset (enc_tuple bec ` t_outp I (\<tau> \<sigma> t) (?REG t))"
      using oimg by (metis fset_inverse)
    then show ?thesis by (simp add: enc_rel_def)
  qed
  finally show ?thesis .
qed

end

subsection \<open>Well-formedness of the reference relations\<close>

lemma set_cols[simp]: "set (cols \<phi>) = Formula.fv \<phi>"
  by (simp add: cols_def)

lemma wf_rel_cong: "set cs = set cs' \<Longrightarrow> wf_rel cs R \<longleftrightarrow> wf_rel cs' R"
  by (simp add: wf_rel_def)

lemma wf_rel_single: "wf_rel cs {w} \<longleftrightarrow> dom w = set cs \<and> (\<forall>x \<in> set cs. is_int (the (w x)))"
  by (simp add: wf_rel_def)

lemma wf_tjoin:
  assumes l: "wf_rel lc L" and r: "wf_rel rc R" and cs: "set cs = set lc \<union> set rc"
  shows "wf_rel cs (tjoin L R)"
proof -
  have sub: "tjoin L R \<subseteq> (\<lambda>(a, b). a ++ b) ` (L \<times> R)" by (auto simp: tjoin_def)
  have fin: "finite (tjoin L R)"
    using l r by (intro finite_subset[OF sub]) (auto simp: wf_rel_def)
  have "dom w = set cs \<and> (\<forall>x\<in>set cs. is_int (the (w x)))" if "w \<in> tjoin L R" for w
  proof -
    from that obtain wa wb where w: "w = wa ++ wb" "wa \<in> L" "wb \<in> R" by (auto simp: tjoin_def)
    have a: "dom wa = set lc" "\<forall>x\<in>set lc. is_int (the (wa x))"
      using bspec[OF l[unfolded wf_rel_def, THEN conjunct2] w(2)] by simp_all
    have b: "dom wb = set rc" "\<forall>x\<in>set rc. is_int (the (wb x))"
      using bspec[OF r[unfolded wf_rel_def, THEN conjunct2] w(3)] by simp_all
    have "dom w = set cs" using w(1) a(1) b(1) cs by auto
    moreover have "is_int (the (w x))" if "x \<in> set cs" for x
    proof (cases "x \<in> set rc")
      case True
      then obtain v where v: "wb x = Some v" using b(1) by (auto simp: dom_def)
      have "is_int (the (wb x))" using b(2) True by blast
      then show ?thesis using v w(1) by (simp add: map_add_def)
    next
      case False
      then have xl: "x \<in> set lc" using that cs by auto
      then obtain v where v: "wa x = Some v" using a(1) by (auto simp: dom_def)
      have n: "wb x = None" using False b(1) by (auto simp: dom_def)
      have "is_int (the (wa x))" using a(2) xl by blast
      then show ?thesis using v n w(1) by (simp add: map_add_def)
    qed
    ultimately show ?thesis by blast
  qed
  then show ?thesis using fin unfolding wf_rel_def by (intro conjI ballI) auto
qed

lemma wf_shift:
  assumes wf: "wf_rel cs R" and cs': "set cs' = {x. Suc x \<in> set cs}"
  shows "wf_rel cs' ((\<lambda>w x. w (Suc x)) ` R)"
proof -
  have fin: "finite ((\<lambda>w x. w (Suc x)) ` R)" using wf by (simp add: wf_rel_def)
  have "dom w' = set cs' \<and> (\<forall>x\<in>set cs'. is_int (the (w' x)))" if "w' \<in> (\<lambda>w x. w (Suc x)) ` R" for w'
  proof -
    from that obtain w where w: "w' = (\<lambda>x. w (Suc x))" "w \<in> R" by auto
    have a: "dom w = set cs" "\<forall>x\<in>set cs. is_int (the (w x))"
      using bspec[OF wf[unfolded wf_rel_def, THEN conjunct2] w(2)] by simp_all
    have "dom w' = set cs'" unfolding w(1) cs' using a(1) by (auto simp: dom_def)
    moreover have "\<forall>x\<in>set cs'. is_int (the (w' x))" unfolding w(1) cs' using a(2) by auto
    ultimately show ?thesis by blast
  qed
  then show ?thesis using fin unfolding wf_rel_def by (intro conjI ballI) auto
qed

lemma wf_t_outp:
  assumes "wf_areg cs R"
  shows "wf_rel cs (t_outp I n R)"
proof -
  have sub: "t_outp I n R \<subseteq> snd ` R"
  proof
    fix w assume "w \<in> t_outp I n R"
    then obtain t' where "(t', w) \<in> R" by (auto simp: t_outp_def)
    then show "w \<in> snd ` R" by (rule image_eqI[of _ _ "(t', w)", rotated]) simp
  qed
  have fin: "finite (t_outp I n R)" using assms by (intro finite_subset[OF sub]) (simp add: wf_areg_def)
  have "dom w = set cs \<and> (\<forall>x\<in>set cs. is_int (the (w x)))" if "w \<in> t_outp I n R" for w
  proof -
    from that obtain a where "a \<in> R" "w = snd a" using sub by auto
    then show ?thesis using bspec[OF assms[unfolded wf_areg_def, THEN conjunct2]] by simp
  qed
  then show ?thesis using fin unfolding wf_rel_def by (intro conjI ballI) auto
qed

lemma wf_t_since_full:
  assumes "\<And>t. wf_rel cs (b t)"
  shows "wf_rel cs (t_since_full neg X I ts a b i)"
proof (cases "I = all")
  case True
  then show ?thesis by (simp add: t_since_full_def wf_t_since[OF assms])
next
  case False
  then show ?thesis by (simp add: t_since_full_def wf_t_outp[OF wf_t_sinceM_reg[OF assms]])
qed

lemma un_neg_size: "size (un_neg \<phi>) \<le> size \<phi>"
  by (cases \<phi>) auto

lemma int_consts_un_neg: "int_consts \<phi> \<Longrightarrow> int_consts (un_neg \<phi>)"
  by (cases \<phi>) auto

lemma cols_eq_fv: "Formula.fv \<phi> = Formula.fv \<psi> \<Longrightarrow> cols \<phi> = cols \<psi>"
  by (simp add: cols_def)

lemma pnames_un_neg: "pnames (un_neg \<phi>) \<subseteq> pnames \<phi>"
  by (cases \<phi>) auto

lemma tsafe_un_neg_fv: "Formula.fv (un_neg \<phi>) = Formula.fv \<phi>"
  by (cases \<phi>) auto

lemma fv_un_neg_neg: "is_neg \<phi> \<Longrightarrow> Formula.fv (un_neg \<phi>) = Formula.fv \<phi>"
  by (cases \<phi>) auto

context compiled
begin

lemma wf_t_pred:
  assumes vc: "varconst ts" and ic: "\<forall>t \<in> set ts. int_trm t"
  shows "wf_rel (cols (Formula.Pred p ts)) (t_pred ts (pstream \<sigma> p t))"
proof -
  let ?D = "pstream \<sigma> p t"
  have eq: "t_pred ts ?D = wmatch ts ` {as \<in> ?D. pcond ts as}" by (rule t_pred_wmatch[OF vc])
  have fin: "finite (t_pred ts ?D)" unfolding eq using pstream_finite by simp
  have cs: "set (cols (Formula.Pred p ts)) = {x. Formula.Var x \<in> set ts}"
    by (simp only: set_cols fv_pred_varconst[OF vc])
  have "dom w = set (cols (Formula.Pred p ts)) \<and> (\<forall>x\<in>set (cols (Formula.Pred p ts)). is_int (the (w x)))"
    if "w \<in> t_pred ts ?D" for w
  proof -
    from that obtain "as" where as: "as \<in> ?D" "pcond ts as" "w = wmatch ts as" unfolding eq by auto
    have len: "length as = length ts" using as(2) by (simp add: pcond_def)
    have "dom w = {x. Formula.Var x \<in> set ts}" unfolding as(3) by (auto simp: wmatch_def dom_def)
    moreover have "is_int (the (w x))" if "Formula.Var x \<in> set ts" for x
    proof -
      have "first_pos ts x < length ts" using first_pos_nth[OF that] by simp
      then have "as ! first_pos ts x \<in> set as" using len by (simp add: nth_mem)
      then show ?thesis unfolding as(3) using that pstream_ints[OF as(1)] by (simp add: wmatch_def)
    qed
    ultimately show ?thesis unfolding cs by blast
  qed
  then show ?thesis using fin unfolding wf_rel_def by (intro conjI ballI) auto
qed

lemma wf_t_eq:
  assumes vc: "(Formula.is_Var t1 \<or> Formula.is_Const t1) \<and> (Formula.is_Var t2 \<or> Formula.is_Const t2) \<and>
      (Formula.is_Const t1 \<or> Formula.is_Const t2)"
    and ic: "int_trm t1" "int_trm t2"
  shows "wf_rel (cols (Formula.Eq t1 t2)) (t_eq t1 t2)"
proof -
  from vc consider (VC) x c where "t1 = Formula.Var x" "t2 = Formula.Const c"
    | (CV) c x where "t1 = Formula.Const c" "t2 = Formula.Var x"
    | (CC) c d where "t1 = Formula.Const c" "t2 = Formula.Const d"
    by (cases t1; cases t2) auto
  then show ?thesis
  proof cases
    case VC
    then show ?thesis using ic by (simp add: t_eq_def wf_rel_single)
  next
    case CV
    then show ?thesis using ic by (simp add: t_eq_def wf_rel_single)
  next
    case CC
    then show ?thesis by (simp add: t_eq_def wf_rel_single wf_rel_empty)
  qed
qed

lemma tsl_wf:
  assumes "tsafe \<phi>" "int_consts \<phi>"
  shows "wf_rel (cols \<phi>) (tsl \<sigma> \<phi> t)"
  using assms
proof (induct \<phi> arbitrary: t rule: measure_induct_rule[where f = size])
  case (less \<phi>)
  note IH = less.hyps and safe = less.prems(1) and ic = less.prems(2)
  show ?case
  proof (cases \<phi>)
    case (Pred p ts)
    then show ?thesis using safe ic by (simp add: wf_t_pred)
  next
    case (Eq t1 t2)
    then show ?thesis using safe ic by (simp add: wf_t_eq)
  next
    case (Neg \<phi>')
    then have "Formula.fv \<phi>' = {}" using safe by simp
    then show ?thesis unfolding Neg by (simp add: wf_rel_def)
  next
    case (Or \<phi>1 \<phi>2)
    have fv: "Formula.fv \<phi>1 = Formula.fv \<phi>2" and s: "tsafe \<phi>1" "tsafe \<phi>2" using safe unfolding Or by simp_all
    have w1: "wf_rel (cols \<phi>1) (tsl \<sigma> \<phi>1 t)" using s(1) ic by (intro IH) (simp_all add: Or)
    have w2: "wf_rel (cols \<phi>2) (tsl \<sigma> \<phi>2 t)" using s(2) ic by (intro IH) (simp_all add: Or)
    have "wf_rel (cols \<phi>1) (tsl \<sigma> \<phi>1 t \<union> tsl \<sigma> \<phi>2 t)"
      using w1 w2 cols_eq_fv[OF fv] by (intro wf_rel_Un) simp_all
    moreover have "cols (Formula.Or \<phi>1 \<phi>2) = cols \<phi>1" using fv by (simp add: cols_def)
    ultimately show ?thesis unfolding Or tsl.simps by simp
  next
    case (And \<phi>1 \<phi>2)
    have sz: "size \<phi>1 < size \<phi>" "size \<phi>2 < size \<phi>" "size (un_neg \<phi>1) < size \<phi>" "size (un_neg \<phi>2) < size \<phi>"
      unfolding And by (auto intro: le_less_trans[OF un_neg_size])
    have w1: "wf_rel (cols \<phi>1) (tsl \<sigma> \<phi>1 t)" if "tsafe \<phi>1"
      using that ic sz(1) by (intro IH) (simp_all add: And)
    have w2: "wf_rel (cols \<phi>2) (tsl \<sigma> \<phi>2 t)" if "tsafe \<phi>2"
      using that ic sz(2) by (intro IH) (simp_all add: And)
    show ?thesis
    proof (cases "is_neg \<phi>2 \<and> Formula.fv (un_neg \<phi>2) \<noteq> {}")
      case True
      then have sub: "Formula.fv (un_neg \<phi>2) \<subseteq> Formula.fv \<phi>1" and s1: "tsafe \<phi>1" using safe unfolding And by simp_all
      have fv: "Formula.fv \<phi> = Formula.fv \<phi>1" unfolding And using True sub tsafe_un_neg_fv[of \<phi>2] by auto
      have "tsl \<sigma> \<phi> t \<subseteq> tsl \<sigma> \<phi>1 t" unfolding And tsl.simps if_P[OF True] by auto
      then show ?thesis using wf_rel_subset[OF w1[OF s1]] wf_rel_cong[of "cols \<phi>" "cols \<phi>1"] fv by simp
    next
      case False
      show ?thesis
      proof (cases "is_neg \<phi>1 \<and> Formula.fv (un_neg \<phi>1) \<noteq> {}")
        case True
        then have sub: "Formula.fv (un_neg \<phi>1) \<subseteq> Formula.fv \<phi>2" and s2: "tsafe \<phi>2"
          using safe False unfolding And by simp_all
        have fv: "Formula.fv \<phi> = Formula.fv \<phi>2" unfolding And using True sub tsafe_un_neg_fv[of \<phi>1] by auto
        have "tsl \<sigma> \<phi> t \<subseteq> tsl \<sigma> \<phi>2 t" unfolding And tsl.simps if_not_P[OF False] if_P[OF True] by auto
        then show ?thesis using wf_rel_subset[OF w2[OF s2]] wf_rel_cong[of "cols \<phi>" "cols \<phi>2"] fv by simp
      next
        case nj: False
        have s: "tsafe \<phi>1" "tsafe \<phi>2" using safe False nj unfolding And by simp_all
        have "tsl \<sigma> \<phi> t = tjoin (tsl \<sigma> \<phi>1 t) (tsl \<sigma> \<phi>2 t)"
          unfolding And tsl.simps if_not_P[OF False] if_not_P[OF nj] ..
        then show ?thesis using wf_tjoin[OF w1[OF s(1)] w2[OF s(2)], of "cols \<phi>"] unfolding And by simp
      qed
    qed
  next
    case (Exists \<phi>')
    have "wf_rel (cols \<phi>') (tsl \<sigma> \<phi>' t)" using safe ic by (intro IH) (simp_all add: Exists)
    then show ?thesis unfolding Exists tsl.simps by (intro wf_shift) (auto simp: fvi_Suc)
  next
    case (Prev I \<phi>')
    have w: "wf_rel (cols \<phi>') (tsl \<sigma> \<phi>' j)" for j using safe ic by (intro IH) (simp_all add: Prev)
    have "tsl \<sigma> \<phi> t \<subseteq> tsl \<sigma> \<phi>' (t - 1)" unfolding Prev by (cases t) auto
    then show ?thesis using wf_rel_subset[OF w] wf_rel_cong[of "cols \<phi>" "cols \<phi>'"] unfolding Prev by simp
  next
    case (Since \<phi>1 I \<phi>2)
    have w2: "wf_rel (cols \<phi>2) (tsl \<sigma> \<phi>2 j)" for j using safe ic by (intro IH) (simp_all add: Since)
    have fv: "Formula.fv \<phi> = Formula.fv \<phi>2"
    proof -
      have "Formula.fv (un_neg \<phi>1) \<subseteq> Formula.fv \<phi>2" using safe unfolding Since by simp
      then show ?thesis unfolding Since using tsafe_un_neg_fv[of \<phi>1] by auto
    qed
    have "wf_rel (cols \<phi>2) (tsl \<sigma> \<phi> t)" unfolding Since tsl.simps by (simp add: wf_t_since_full[OF w2])
    then show ?thesis using wf_rel_cong[of "cols \<phi>" "cols \<phi>2"] fv by simp
  qed (use safe in simp_all)
qed

end

subsection \<open>Soundness of the code generator\<close>

context compiled
begin

lemma good_cong: "good nm cs \<phi> \<Longrightarrow> cs = cs' \<Longrightarrow> good nm cs' \<phi>"
  by simp

theorem comp_sound:
  assumes "tsafe \<phi>" "int_consts \<phi>" "pnames \<phi> \<subseteq> P"
    and "set (snd (snd (snd (comp c \<phi>)))) \<subseteq> set (tdefs S)"
  shows "good (fst (comp c \<phi>)) (fst (snd (comp c \<phi>))) \<phi> \<and> fst (snd (comp c \<phi>)) = cols \<phi>"
  using assms
proof (induct \<phi> arbitrary: c rule: measure_induct_rule[where f = size])
  case (less \<phi>)
  note IH = less.hyps and safe = less.prems(1) and ic = less.prems(2) and pn = less.prems(3) and D = less.prems(4)
  obtain nm cs c' Ds where c\<phi>: "comp c \<phi> = (nm, cs, c', Ds)" by (cases "comp c \<phi>")
  have D: "set Ds \<subseteq> set (tdefs S)" using D unfolding c\<phi> by simp
  have goal: "good nm cs \<phi> \<Longrightarrow> cs = cols \<phi> \<Longrightarrow> ?case" unfolding c\<phi> by simp
  show ?case
  proof (cases \<phi>)
    case (Pred p ts)
    have e: "nm = F (Suc c)" "cs = cols \<phi>" "Ds = [(F (Suc c), comp_pred p ts (cols \<phi>))]"
      using c\<phi>[symmetric] unfolding Pred by (simp_all add: Let_def)
    have "good nm cs \<phi>" unfolding e Pred
      by (rule comp_pred_good) (use safe ic pn D e in \<open>auto simp: Pred\<close>)
    then show ?thesis by (rule goal) (rule e(2))
  next
    case (Eq t1 t2)
    have e: "nm = F (Suc c)" "cs = cols \<phi>" "Ds = [(F (Suc c), comp_eq t1 t2)]"
      using c\<phi>[symmetric] unfolding Eq by (simp_all add: Let_def)
    have "good nm cs \<phi>" unfolding e Eq
      by (rule comp_eq_good) (use safe D e in \<open>auto simp: Eq\<close>)
    then show ?thesis by (rule goal) (rule e(2))
  next
    case (Neg \<phi>')
    obtain sn sc c1 D1 where cs1: "comp c \<phi>' = (sn, sc, c1, D1)" by (cases "comp c \<phi>'")
    have e: "nm = F (Suc c1)" "cs = []" "Ds = D1 @ [(F (Suc c1), comp_not sn)]"
      using c\<phi>[symmetric] unfolding Neg by (simp_all add: cs1 Let_def)
    have fv: "Formula.fv \<phi>' = {}" using safe unfolding Neg by simp
    have g1: "good sn sc \<phi>' \<and> sc = cols \<phi>'"
      by (rule IH[of \<phi>' c, unfolded cs1, simplified]) (use safe ic pn D e in \<open>auto simp: Neg\<close>)
    have sc: "sc = []" using conjunct2[OF g1] fv by (simp add: cols_def)
    have g1': "good sn [] \<phi>'" using conjunct1[OF g1] unfolding sc .
    have wf: "wf_rel [] (tsl \<sigma> \<phi>' t)" for t
      using tsl_wf[of \<phi>' t] safe ic fv unfolding Neg by (simp add: cols_def)
    have "good nm cs \<phi>" unfolding e Neg
      by (rule comp_not_good[OF g1' wf]) (use D e in auto)
    then show ?thesis by (rule goal) (use fv in \<open>simp add: e Neg cols_def\<close>)
  next
    case (Or \<phi>1 \<phi>2)
    obtain l lc c1 D1 where cl: "comp c \<phi>1 = (l, lc, c1, D1)" by (cases "comp c \<phi>1")
    obtain r rc c2 D2 where cr: "comp c1 \<phi>2 = (r, rc, c2, D2)" by (cases "comp c1 \<phi>2")
    have e: "nm = F (Suc c2)" "cs = lc" "Ds = D1 @ D2 @ [(F (Suc c2), comp_or l r)]"
      using c\<phi>[symmetric] unfolding Or by (simp_all add: cl cr Let_def)
    have fv: "Formula.fv \<phi>1 = Formula.fv \<phi>2" using safe unfolding Or by simp
    have g1: "good l lc \<phi>1 \<and> lc = cols \<phi>1"
      by (rule IH[of \<phi>1 c, unfolded cl, simplified]) (use safe ic pn D e in \<open>auto simp: Or\<close>)
    have g2: "good r rc \<phi>2 \<and> rc = cols \<phi>2"
      by (rule IH[of \<phi>2 c1, unfolded cr, simplified]) (use safe ic pn D e in \<open>auto simp: Or\<close>)
    note g1a = conjunct1[OF g1] and g1b = conjunct2[OF g1] and g2a = conjunct1[OF g2] and g2b = conjunct2[OF g2]
    have g2': "good r lc \<phi>2" using g2a unfolding g2b g1b cols_eq_fv[OF fv] .
    have s: "tsafe \<phi>1" "tsafe \<phi>2" and ic': "int_consts \<phi>1" "int_consts \<phi>2" using safe ic unfolding Or by simp_all
    have wf1: "wf_rel lc (tsl \<sigma> \<phi>1 t)" for t unfolding g1b by (rule tsl_wf[OF s(1) ic'(1)])
    have wf2: "wf_rel lc (tsl \<sigma> \<phi>2 t)" for t unfolding g1b cols_eq_fv[OF fv] by (rule tsl_wf[OF s(2) ic'(2)])
    have "good nm cs \<phi>" unfolding e Or
      by (rule comp_or_good[OF g1a g2' wf1 wf2]) (use D e in auto)
    then show ?thesis by (rule goal) (use fv in \<open>simp add: e g1b Or cols_def\<close>)
  next
    case (Exists \<phi>')
    obtain sn sc c1 D1 where cs1: "comp c \<phi>' = (sn, sc, c1, D1)" by (cases "comp c \<phi>'")
    let ?keep = "filter (\<lambda>x. x \<noteq> 0) sc"
    have g1: "good sn sc \<phi>' \<and> sc = cols \<phi>'"
      by (rule IH[of \<phi>' c, unfolded cs1, simplified])
         (use safe ic pn D c\<phi> in \<open>auto simp: Exists cs1 Let_def split: if_splits\<close>)
    note g1a = conjunct1[OF g1] and g1b = conjunct2[OF g1]
    have wf: "wf_rel (cols \<phi>') (tsl \<sigma> \<phi>' t)" for t using safe ic unfolding Exists by (intro tsl_wf) simp_all
    have ncols: "map (\<lambda>x. x - 1) ?keep = cols \<phi>" unfolding Exists cols_exists g1b ..
    show ?thesis
    proof (cases "?keep = sc")
      case True
      have e: "nm = sn" "cs = map (\<lambda>x. x - 1) ?keep" using c\<phi>[symmetric] True unfolding Exists by (simp_all add: cs1 Let_def)
      have "good nm cs \<phi>" unfolding e Exists ncols[unfolded Exists]
        by (rule comp_exists_vacuous[OF g1a[unfolded g1b] wf True[unfolded g1b]])
      then show ?thesis by (rule goal) (simp only: e ncols)
    next
      case False
      have e: "nm = F (Suc c1)" "cs = map (\<lambda>x. x - 1) ?keep" "Ds = D1 @ [(F (Suc c1), comp_exists sn sc ?keep)]"
        using c\<phi>[symmetric] False unfolding Exists by (simp_all add: cs1 Let_def)
      have "good nm cs \<phi>" unfolding e Exists ncols[unfolded Exists]
        by (rule comp_exists_good[OF g1a[unfolded g1b] wf]) (use D e g1b in auto)
      then show ?thesis by (rule goal) (simp only: e ncols)
    qed
  next
    case (Prev I \<phi>')
    obtain sn sc c1 D1 where cs1: "comp c \<phi>' = (sn, sc, c1, D1)" by (cases "comp c \<phi>'")
    have g1: "good sn sc \<phi>' \<and> sc = cols \<phi>'"
      by (rule IH[of \<phi>' c, unfolded cs1, simplified])
         (use safe ic pn D c\<phi> in \<open>auto simp: Prev cs1 Let_def split: if_splits\<close>)
    have cols: "cols \<phi> = cols \<phi>'" unfolding Prev by (simp add: cols_def)
    show ?thesis
    proof (cases "I = all")
      case True
      have e: "nm = F (Suc c1)" "cs = sc" "Ds = D1 @ [(F (Suc c1), comp_prev_all sn)]"
        using c\<phi>[symmetric] True unfolding Prev by (simp_all add: cs1 Let_def)
      have "good nm cs \<phi>" unfolding e Prev True
        by (rule comp_prev_all_good[OF conjunct1[OF g1]]) (use D e in auto)
      then show ?thesis by (rule goal) (use conjunct2[OF g1] in \<open>simp add: e cols\<close>)
    next
      case False
      have e: "nm = F (Suc c1)" "cs = sc" "Ds = D1 @ [pts_def (F (Suc c1)), (F (Suc c1), comp_prev_metric I sn (F (Suc c1)))]"
        using c\<phi>[symmetric] False unfolding Prev by (simp_all add: cs1 Let_def)
      have "good nm cs \<phi>" unfolding e Prev
        by (rule comp_prev_metric_good[OF conjunct1[OF g1] False]) (use D e in auto)
      then show ?thesis by (rule goal) (use conjunct2[OF g1] in \<open>simp add: e cols\<close>)
    qed
  next
    case (And \<phi>1 \<phi>2)
    have cols: "cols \<phi> = sorted_list_of_set (Formula.fv \<phi>1 \<union> Formula.fv \<phi>2)" unfolding And by (simp add: cols_def)
    show ?thesis
    proof (cases "is_neg \<phi>2 \<and> Formula.fv (un_neg \<phi>2) \<noteq> {}")
      case True
      obtain l lc c1 D1 where cl: "comp c \<phi>1 = (l, lc, c1, D1)" by (cases "comp c \<phi>1")
      obtain r rc c2 D2 where cr: "comp c1 (un_neg \<phi>2) = (r, rc, c2, D2)" by (cases "comp c1 (un_neg \<phi>2)")
      have e: "nm = F (Suc c2)" "cs = lc" "Ds = D1 @ D2 @ [(F (Suc c2), comp_antijoin l lc r rc)]"
        using c\<phi>[symmetric] True unfolding And by (simp_all add: cl cr Let_def)
      have s: "Formula.fv (un_neg \<phi>2) \<subseteq> Formula.fv \<phi>1" "tsafe \<phi>1" "tsafe (un_neg \<phi>2)"
        using safe True unfolding And by simp_all
      have g1: "good l lc \<phi>1 \<and> lc = cols \<phi>1"
        by (rule IH[of \<phi>1 c, unfolded cl, simplified]) (use s ic pn D e in \<open>auto simp: And\<close>)
      have g2: "good r rc (un_neg \<phi>2) \<and> rc = cols (un_neg \<phi>2)"
        by (rule IH[of "un_neg \<phi>2" c1, unfolded cr, simplified])
           (use s ic pn D e int_consts_un_neg[of \<phi>2] pnames_un_neg[of \<phi>2]
            in \<open>auto simp: And intro: le_less_trans[OF un_neg_size]\<close>)
      note g1a = conjunct1[OF g1] and g1b = conjunct2[OF g1] and g2a = conjunct1[OF g2] and g2b = conjunct2[OF g2]
      have ic': "int_consts \<phi>1" "int_consts (un_neg \<phi>2)" using ic int_consts_un_neg[of \<phi>2] unfolding And by simp_all
      have wf1: "wf_rel lc (tsl \<sigma> \<phi>1 t)" for t unfolding g1b by (rule tsl_wf[OF s(2) ic'(1)])
      have wf2: "wf_rel rc (tsl \<sigma> (un_neg \<phi>2) t)" for t unfolding g2b by (rule tsl_wf[OF s(3) ic'(2)])
      have sub: "set rc \<subseteq> set lc" unfolding g1b g2b set_cols by (rule s(1))
      have "\<rho> nm t = Some (enc_rel cs (tsl \<sigma> \<phi> t))" for t
      proof -
        have "\<rho> nm t = Some (enc_rel lc {w \<in> tsl \<sigma> \<phi>1 t. w |` set rc \<notin> tsl \<sigma> (un_neg \<phi>2) t})"
          unfolding e by (rule comp_antijoin_sem[OF g1a g2a wf1 wf2 sub]) (use D e in auto)
        also have "{w \<in> tsl \<sigma> \<phi>1 t. w |` set rc \<notin> tsl \<sigma> (un_neg \<phi>2) t} = tsl \<sigma> \<phi> t"
          unfolding And tsl.simps if_P[OF True] g2b set_cols ..
        finally show ?thesis unfolding e .
      qed
      then have "good nm cs \<phi>" by (simp add: good_def)
      moreover have "cs = cols \<phi>"
      proof -
        have "Formula.fv \<phi>1 \<union> Formula.fv \<phi>2 = Formula.fv \<phi>1" using s(1) tsafe_un_neg_fv[of \<phi>2] by auto
        then show ?thesis unfolding e g1b cols by (simp add: cols_def)
      qed
      ultimately show ?thesis by (rule goal)
    next
      case nj2: False
      show ?thesis
      proof (cases "is_neg \<phi>1 \<and> Formula.fv (un_neg \<phi>1) \<noteq> {}")
        case True
        obtain l lc c1 D1 where cl: "comp c \<phi>2 = (l, lc, c1, D1)" by (cases "comp c \<phi>2")
        obtain r rc c2 D2 where cr: "comp c1 (un_neg \<phi>1) = (r, rc, c2, D2)" by (cases "comp c1 (un_neg \<phi>1)")
        have e: "nm = F (Suc c2)" "cs = lc" "Ds = D1 @ D2 @ [(F (Suc c2), comp_antijoin l lc r rc)]"
          using c\<phi>[symmetric] True nj2 unfolding And by (simp_all add: cl cr Let_def)
        have s: "Formula.fv (un_neg \<phi>1) \<subseteq> Formula.fv \<phi>2" "tsafe \<phi>2" "tsafe (un_neg \<phi>1)"
          using safe True nj2 unfolding And by simp_all
        have g1: "good l lc \<phi>2 \<and> lc = cols \<phi>2"
          by (rule IH[of \<phi>2 c, unfolded cl, simplified]) (use s ic pn D e in \<open>auto simp: And\<close>)
        have g2: "good r rc (un_neg \<phi>1) \<and> rc = cols (un_neg \<phi>1)"
          by (rule IH[of "un_neg \<phi>1" c1, unfolded cr, simplified])
             (use s ic pn D e int_consts_un_neg[of \<phi>1] pnames_un_neg[of \<phi>1]
              in \<open>auto simp: And intro: le_less_trans[OF un_neg_size]\<close>)
        note g1a = conjunct1[OF g1] and g1b = conjunct2[OF g1] and g2a = conjunct1[OF g2] and g2b = conjunct2[OF g2]
        have ic': "int_consts \<phi>2" "int_consts (un_neg \<phi>1)" using ic int_consts_un_neg[of \<phi>1] unfolding And by simp_all
        have wf1: "wf_rel lc (tsl \<sigma> \<phi>2 t)" for t unfolding g1b by (rule tsl_wf[OF s(2) ic'(1)])
        have wf2: "wf_rel rc (tsl \<sigma> (un_neg \<phi>1) t)" for t unfolding g2b by (rule tsl_wf[OF s(3) ic'(2)])
        have sub: "set rc \<subseteq> set lc" unfolding g1b g2b set_cols by (rule s(1))
        have "\<rho> nm t = Some (enc_rel cs (tsl \<sigma> \<phi> t))" for t
        proof -
          have "\<rho> nm t = Some (enc_rel lc {w \<in> tsl \<sigma> \<phi>2 t. w |` set rc \<notin> tsl \<sigma> (un_neg \<phi>1) t})"
            unfolding e by (rule comp_antijoin_sem[OF g1a g2a wf1 wf2 sub]) (use D e in auto)
          also have "{w \<in> tsl \<sigma> \<phi>2 t. w |` set rc \<notin> tsl \<sigma> (un_neg \<phi>1) t} = tsl \<sigma> \<phi> t"
            unfolding And tsl.simps if_not_P[OF nj2] if_P[OF True] g2b set_cols ..
          finally show ?thesis unfolding e .
        qed
        then have "good nm cs \<phi>" by (simp add: good_def)
        moreover have "cs = cols \<phi>"
        proof -
          have "Formula.fv \<phi>1 \<union> Formula.fv \<phi>2 = Formula.fv \<phi>2" using s(1) tsafe_un_neg_fv[of \<phi>1] by auto
          then show ?thesis unfolding e g1b cols by (simp add: cols_def)
        qed
        ultimately show ?thesis by (rule goal)
      next
        case nj1: False
        obtain l lc c1 D1 where cl: "comp c \<phi>1 = (l, lc, c1, D1)" by (cases "comp c \<phi>1")
        obtain r rc c2 D2 where cr: "comp c1 \<phi>2 = (r, rc, c2, D2)" by (cases "comp c1 \<phi>2")
        have e: "nm = F (Suc c2)" "cs = sorted_list_of_set (set lc \<union> set rc)"
          "Ds = D1 @ D2 @ [(F (Suc c2), comp_join l lc r rc)]"
          using c\<phi>[symmetric] nj1 nj2 unfolding And by (simp_all add: cl cr Let_def)
        have s: "tsafe \<phi>1" "tsafe \<phi>2" using safe nj1 nj2 unfolding And by simp_all
        have g1: "good l lc \<phi>1 \<and> lc = cols \<phi>1"
          by (rule IH[of \<phi>1 c, unfolded cl, simplified]) (use s ic pn D e in \<open>auto simp: And\<close>)
        have g2: "good r rc \<phi>2 \<and> rc = cols \<phi>2"
          by (rule IH[of \<phi>2 c1, unfolded cr, simplified]) (use s ic pn D e in \<open>auto simp: And\<close>)
        note g1a = conjunct1[OF g1] and g1b = conjunct2[OF g1] and g2a = conjunct1[OF g2] and g2b = conjunct2[OF g2]
        have ic': "int_consts \<phi>1" "int_consts \<phi>2" using ic unfolding And by simp_all
        have wf1: "wf_rel lc (tsl \<sigma> \<phi>1 t)" for t unfolding g1b by (rule tsl_wf[OF s(1) ic'(1)])
        have wf2: "wf_rel rc (tsl \<sigma> \<phi>2 t)" for t unfolding g2b by (rule tsl_wf[OF s(2) ic'(2)])
        have "\<rho> nm t = Some (enc_rel cs (tsl \<sigma> \<phi> t))" for t
        proof -
          have "\<rho> nm t = Some (enc_rel (sorted_list_of_set (set lc \<union> set rc)) (tjoin (tsl \<sigma> \<phi>1 t) (tsl \<sigma> \<phi>2 t)))"
            unfolding e by (rule comp_join_sem[OF g1a g2a wf1 wf2]) (use D e in auto)
          also have "tjoin (tsl \<sigma> \<phi>1 t) (tsl \<sigma> \<phi>2 t) = tsl \<sigma> \<phi> t"
            unfolding And tsl.simps if_not_P[OF nj2] if_not_P[OF nj1] ..
          finally show ?thesis unfolding e .
        qed
        then have "good nm cs \<phi>" by (simp add: good_def)
        moreover have "cs = cols \<phi>" unfolding e g1b g2b cols set_cols ..
        ultimately show ?thesis by (rule goal)
      qed
    qed
  next
    case (Since \<phi>1 I \<phi>2)
    let ?neg = "is_neg \<phi>1 \<and> Formula.fv (un_neg \<phi>1) \<noteq> {}"
    define \<alpha> where "\<alpha> = (if ?neg then un_neg \<phi>1 else \<phi>1)"
    obtain al alc c1 D1 where cl: "comp c \<alpha> = (al, alc, c1, D1)" by (cases "comp c \<alpha>")
    obtain be bec c2 D2 where cr: "comp c1 \<phi>2 = (be, bec, c2, D2)" by (cases "comp c1 \<phi>2")
    have cl': "(if ?neg then comp c (un_neg \<phi>1) else comp c \<phi>1) = (al, alc, c1, D1)"
    proof (cases ?neg)
      case True show ?thesis using cl unfolding \<alpha>_def if_P[OF True] .
    next
      case False show ?thesis using cl unfolding \<alpha>_def if_not_P[OF False] .
    qed
    have e: "nm = F (Suc c2)" "cs = bec"
      "Ds = D1 @ D2 @ (if I = all then since_all_defs ?neg (F (Suc c2)) al alc be bec
                       else since_metric_defs ?neg (F (Suc c2)) I al alc be bec)"
      using c\<phi>[symmetric] unfolding Since by (simp_all add: cl' cr Let_def)
    have s\<alpha>: "tsafe \<alpha>" and s2: "tsafe \<phi>2" and fvsub: "Formula.fv (un_neg \<phi>1) \<subseteq> Formula.fv \<phi>2"
      using safe unfolding Since \<alpha>_def by (auto split: if_splits)
    have fv\<alpha>: "Formula.fv \<alpha> = Formula.fv (un_neg \<phi>1)" unfolding \<alpha>_def using tsafe_un_neg_fv[of \<phi>1] by simp
    have size\<alpha>: "size \<alpha> \<le> size \<phi>1" unfolding \<alpha>_def using un_neg_size[of \<phi>1] by simp
    have ic\<alpha>: "int_consts \<alpha>" unfolding \<alpha>_def using ic int_consts_un_neg[of \<phi>1] unfolding Since by simp
    have pn\<alpha>: "pnames \<alpha> \<subseteq> P" unfolding \<alpha>_def using pn pnames_un_neg[of \<phi>1] unfolding Since by auto
    have g1: "good al alc \<alpha> \<and> alc = cols \<alpha>"
      by (rule IH[of \<alpha> c, unfolded cl, simplified])
         (use s\<alpha> ic\<alpha> pn\<alpha> D e in \<open>auto simp: Since intro: le_less_trans[OF size\<alpha>]\<close>)
    have g2: "good be bec \<phi>2 \<and> bec = cols \<phi>2"
      by (rule IH[of \<phi>2 c1, unfolded cr, simplified]) (use s2 ic pn D e in \<open>auto simp: Since\<close>)
    note g1a = conjunct1[OF g1] and g1b = conjunct2[OF g1] and g2a = conjunct1[OF g2] and g2b = conjunct2[OF g2]
    have ic2: "int_consts \<phi>2" using ic unfolding Since by simp
    have wfa: "wf_rel alc (tsl \<sigma> \<alpha> t)" for t unfolding g1b by (rule tsl_wf[OF s\<alpha> ic\<alpha>])
    have wfb: "wf_rel bec (tsl \<sigma> \<phi>2 t)" for t unfolding g2b by (rule tsl_wf[OF s2 ic2])
    have sub: "set alc \<subseteq> set bec" unfolding g1b g2b set_cols fv\<alpha> by (rule fvsub)
    have tsl_eq: "tsl \<sigma> \<phi> t = t_since_full ?neg (set alc) I (\<tau> \<sigma>) (tsl \<sigma> \<alpha>) (tsl \<sigma> \<phi>2) t" for t
    proof (cases ?neg)
      case True
      have nt: "?neg = True" using True by simp
      show ?thesis unfolding Since tsl.simps g1b set_cols \<alpha>_def nt if_True ..
    next
      case False
      have nf: "?neg = False" using False by (simp only: False)
      show ?thesis unfolding Since tsl.simps g1b set_cols \<alpha>_def nf if_False ..
    qed
    have "\<rho> nm t = Some (enc_rel cs (tsl \<sigma> \<phi> t))" for t
    proof (cases "I = all")
      case True
      have "\<rho> nm t = Some (enc_rel bec (t_since ?neg (set alc) (tsl \<sigma> \<alpha>) (tsl \<sigma> \<phi>2) t))"
        unfolding e by (rule comp_since_all_sem[OF g1a g2a wfa wfb sub]) (use D e True in auto)
      then show ?thesis unfolding e tsl_eq using True by (simp add: t_since_full_def)
    next
      case False
      have "\<rho> nm t = Some (enc_rel bec (t_outp I (\<tau> \<sigma> t) (t_sinceM_reg ?neg (set alc) I (\<tau> \<sigma>) (tsl \<sigma> \<alpha>) (tsl \<sigma> \<phi>2) t)))"
        unfolding e by (rule comp_since_metric_sem[OF g1a g2a wfa wfb sub]) (use D e False in auto)
      then show ?thesis unfolding e tsl_eq using False by (simp add: t_since_full_def)
    qed
    then have "good nm cs \<phi>" by (simp add: good_def)
    moreover have "cs = cols \<phi>"
    proof -
      have "Formula.fv \<phi>1 \<union> Formula.fv \<phi>2 = Formula.fv \<phi>2" using fvsub tsafe_un_neg_fv[of \<phi>1] by auto
      then show ?thesis unfolding e g2b Since cols_def by simp
    qed
    ultimately show ?thesis by (rule goal)
  qed (use safe in simp_all)
qed

end

section \<open>Correctness of compile_policy\<close>

lemma seval_SLift1_pt:
  assumes "seval \<rho> s t = Some v"
  shows "seval \<rho> (SLift [s] [x] b) t = Some (veval (cenv(x := v)) b)"
  using assms by (auto simp: Let_def sig_Some)

lemma tsl_nonempty_iff:
  "tsafe \<phi> \<Longrightarrow> tsl \<sigma> \<phi> t \<noteq> {} \<longleftrightarrow> (\<exists>v. Formula.sat \<sigma> Map.empty v t \<phi>)"
  by (auto simp: tsl_correct)

text \<open>
  The main theorem.  For every model of the generated specification (in particular for
  the unique model produced by a TeSSLa engine), the verdict stream mf_v carries at every
  time-point the truth value of the (existentially closed) formula, and for open formulas
  the valuation stream mf_setout carries the encoded set of satisfying valuations exactly
  when the formula is satisfiable at that time-point.
\<close>

theorem compile_policy_sound:
  assumes fin: "fin_trace \<sigma>" and ints: "int_trace \<sigma>" and inp: "input_ok \<sigma> ins"
    and mdl: "is_model ins (compile_policy preds \<phi>) \<rho>"
    and safe: "tsafe \<phi>" and ic: "int_consts \<phi>" and pn: "pnames \<phi> \<subseteq> set preds"
  shows "\<rho> mf_v t = Some (VBool (\<exists>v. Formula.sat \<sigma> Map.empty v t \<phi>))"
    and "Formula.fv \<phi> \<noteq> {} \<Longrightarrow> \<rho> mf_setout t =
      (if \<exists>v. Formula.sat \<sigma> Map.empty v t \<phi>
       then Some (enc_rel (cols \<phi>) {ttuple (Formula.fv \<phi>) v | v. Formula.sat \<sigma> Map.empty v t \<phi>})
       else None)"
proof -
  obtain root cs c D where cp: "comp 0 \<phi> = (root, cs, c, D)" by (cases "comp 0 \<phi>")
  let ?S = "compile_policy preds \<phi>"
  let ?verdict = "\<lambda>src. (mf_v, SLift [SRef src] [v_s] (VGt (SetSize (Var v_s)) (lit_nat 0)))"
  let ?closed = "(mf_closed, SLift [SRef root] [v_s] (SetMap (Var v_s) v_t empty_list))"
  let ?setout = "(mf_setout, SFilter (SRef root) (SRef mf_v))"
  have tins: "tins ?S = [mf_ts, mf_eof] @ map pname preds"
    and tdefs: "tdefs ?S = (mf_tick, SConst empty_set (SRef mf_ts)) # D @
       (if cs = [] then [?verdict root] else [?closed, ?verdict mf_closed, ?setout])"
    unfolding compile_policy_def cp by (simp_all add: Let_def)
  interpret compiled \<sigma> ins ?S \<rho> "set preds"
  proof
    show "fin_trace \<sigma>" "int_trace \<sigma>" "input_ok \<sigma> ins" "is_model ins ?S \<rho>" by fact+
    show "mf_ts \<in> set (tins ?S)" unfolding tins by simp
    show "\<And>p. p \<in> set preds \<Longrightarrow> pname p \<in> set (tins ?S)" unfolding tins by simp
    show "(mf_tick, SConst empty_set (SRef mf_ts)) \<in> set (tdefs ?S)" unfolding tdefs by simp
  qed
  have D: "set D \<subseteq> set (tdefs ?S)" unfolding tdefs by auto
  have gd: "good root cs \<phi> \<and> cs = cols \<phi>"
    by (rule comp_sound[OF safe ic pn, of 0, unfolded cp, simplified]) (rule D)
  note g = conjunct1[OF gd] and cs = conjunct2[OF gd]
  let ?R = "tsl \<sigma> \<phi> t"
  have wf: "wf_rel cs ?R" using tsl_wf[OF safe ic, of t] cs by simp
  have finR: "finite ?R" using wf by (simp add: wf_rel_def)
  have root: "\<rho> root t = Some (enc_rel cs ?R)" using g by (simp add: good_def)
  have ne: "?R \<noteq> {} \<longleftrightarrow> (\<exists>v. Formula.sat \<sigma> Map.empty v t \<phi>)" by (rule tsl_nonempty_iff[OF safe])
  have card: "0 < fcard (vset (enc_rel cs ?R)) \<longleftrightarrow> ?R \<noteq> {}"
    using finR by (simp add: enc_rel_def fcard.rep_eq card_gt_0_iff)
  have v: "\<rho> mf_v t = Some (VBool (?R \<noteq> {}))"
  proof (cases "cs = []")
    case True
    have "?verdict root \<in> set (tdefs ?S)" unfolding tdefs True by simp
    then have "\<rho> mf_v t = seval \<rho> (SLift [SRef root] [v_s] (VGt (SetSize (Var v_s)) (lit_nat 0))) t"
      using model_def[OF mdl] by simp
    also have "\<dots> = Some (veval (cenv(v_s := enc_rel cs ?R)) (VGt (SetSize (Var v_s)) (lit_nat 0)))"
      unfolding seval_SLift1[OF good_ticks_ref[OF g]] seval_SRef good_the[OF g] ..
    also have "\<dots> = Some (VBool (?R \<noteq> {}))" by (simp add: card)
    finally show ?thesis .
  next
    case False
    have "?closed \<in> set (tdefs ?S)" unfolding tdefs using False by simp
    then have "\<rho> mf_closed t = seval \<rho> (SLift [SRef root] [v_s] (SetMap (Var v_s) v_t empty_list)) t"
      using model_def[OF mdl] by simp
    also have "\<dots> = Some (veval (cenv(v_s := enc_rel cs ?R)) (SetMap (Var v_s) v_t empty_list))"
      unfolding seval_SLift1[OF good_ticks_ref[OF g]] seval_SRef good_the[OF g] ..
    also have "\<dots> = Some (VSet ((\<lambda>v. VList []) |`| vset (enc_rel cs ?R)))" by simp
    finally have cl: "\<rho> mf_closed t = Some (VSet ((\<lambda>v. VList []) |`| vset (enc_rel cs ?R)))" .
    have "?verdict mf_closed \<in> set (tdefs ?S)" unfolding tdefs using False by simp
    then have "\<rho> mf_v t = seval \<rho> (SLift [SRef mf_closed] [v_s] (VGt (SetSize (Var v_s)) (lit_nat 0))) t"
      using model_def[OF mdl] by simp
    also have "\<dots> = Some (veval (cenv(v_s := VSet ((\<lambda>v. VList []) |`| vset (enc_rel cs ?R))))
        (VGt (SetSize (Var v_s)) (lit_nat 0)))"
      by (rule seval_SLift1_pt) (simp add: cl)
    also have "\<dots> = Some (VBool (?R \<noteq> {}))"
      using finR by (simp add: fcard.rep_eq card_gt_0_iff enc_rel_def fimage.rep_eq)
    finally show ?thesis .
  qed
  show "\<rho> mf_v t = Some (VBool (\<exists>v. Formula.sat \<sigma> Map.empty v t \<phi>))" unfolding v ne ..
  show "Formula.fv \<phi> \<noteq> {} \<Longrightarrow> \<rho> mf_setout t =
      (if \<exists>v. Formula.sat \<sigma> Map.empty v t \<phi>
       then Some (enc_rel (cols \<phi>) {ttuple (Formula.fv \<phi>) v | v. Formula.sat \<sigma> Map.empty v t \<phi>})
       else None)"
  proof -
    assume fv: "Formula.fv \<phi> \<noteq> {}"
    then have ne_cs: "cs \<noteq> []" using cs by (simp add: cols_def)
    have "?setout \<in> set (tdefs ?S)" unfolding tdefs using ne_cs by simp
    then have "\<rho> mf_setout t = seval \<rho> (SFilter (SRef root) (SRef mf_v)) t" using model_def[OF mdl] by simp
    also have "\<dots> = (if ?R \<noteq> {} then Some (enc_rel cs ?R) else None)"
      using root v by (simp add: sig_Some)
    finally have so: "\<rho> mf_setout t = (if ?R \<noteq> {} then Some (enc_rel cs ?R) else None)" .
    have enc: "enc_rel cs ?R = enc_rel (cols \<phi>) {ttuple (Formula.fv \<phi>) v | v. Formula.sat \<sigma> Map.empty v t \<phi>}"
      unfolding cs tsl_correct[OF safe] ..
    show ?thesis unfolding so[unfolded ne] enc ..
  qed
qed

section \<open>Guardedness of the generated specification: existence and uniqueness of the model\<close>

text \<open>
  The names emitted while compiling a subformula with counter c are F k or Sfx (F k) s
  for c < k <= c'.  Every emitted definition refers only to the inputs, mf_tick, and
  names emitted before it (or, through last, to itself).
\<close>

definition fresh_names :: "nat \<Rightarrow> nat \<Rightarrow> tname set" where
  "fresh_names c c' = {F k | k. c < k \<and> k \<le> c'} \<union> {Sfx (F k) s | k s. c < k \<and> k \<le> c'}"

definition base :: "Formula.name set \<Rightarrow> tname set" where
  "base P = {mf_ts, mf_tick} \<union> pname ` P"

definition wf_defs :: "Formula.name set \<Rightarrow> tname set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (tname \<times> sexp) list \<Rightarrow> bool" where
  "wf_defs P B c c' Ds \<longleftrightarrow> fst ` set Ds \<subseteq> fresh_names c c' \<and> distinct (map fst Ds) \<and>
     (\<forall>i < length Ds. refs (snd (Ds ! i)) \<subseteq> base P \<union> B \<union> fst ` set Ds \<and>
        imm (snd (Ds ! i)) \<subseteq> base P \<union> B \<union> fst ` set (take i Ds))"

lemma fresh_names_mono: "c' \<le> c \<Longrightarrow> c'' \<ge> c''' \<Longrightarrow> fresh_names c c''' \<subseteq> fresh_names c' c''"
  by (auto simp: fresh_names_def)

lemma fresh_names_disj: "c \<le> c1 \<Longrightarrow> c1 \<le> c2 \<Longrightarrow> fresh_names c c1 \<inter> fresh_names c1 c2 = {}"
  by (auto simp: fresh_names_def)

lemma wf_defs_mono: "wf_defs P B c c' Ds \<Longrightarrow> B \<subseteq> B' \<Longrightarrow> wf_defs P B' c c' Ds"
  unfolding wf_defs_def by blast

lemma fresh_names_le: "x \<in> fresh_names c c' \<Longrightarrow> c' \<le> c'' \<Longrightarrow> x \<in> fresh_names c c''"
  by (auto simp: fresh_names_def)

lemma fresh_names_ge: "c \<le> c1 \<Longrightarrow> x \<in> fresh_names c1 c2 \<Longrightarrow> x \<in> fresh_names c c2"
  by (auto simp: fresh_names_def)

lemma wf_defs_append:
  assumes 1: "wf_defs P B c c1 D1" and 2: "wf_defs P (B \<union> fst ` set D1) c1 c2 D2"
    and le: "c \<le> c1" "c1 \<le> c2"
  shows "wf_defs P B c c2 (D1 @ D2)"
proof -
  have n1: "fst ` set D1 \<subseteq> fresh_names c c1" and n2: "fst ` set D2 \<subseteq> fresh_names c1 c2"
    using 1 2 by (simp_all add: wf_defs_def)
  have names: "fst ` set (D1 @ D2) \<subseteq> fresh_names c c2"
  proof
    fix x assume "x \<in> fst ` set (D1 @ D2)"
    then have "x \<in> fresh_names c c1 \<or> x \<in> fresh_names c1 c2" using n1 n2 by auto
    then show "x \<in> fresh_names c c2" using fresh_names_le[OF _ le(2)] fresh_names_ge[OF le(1)] by blast
  qed
  have dist: "distinct (map fst (D1 @ D2))"
    using 1 2 n1 n2 fresh_names_disj[OF le] by (auto simp: wf_defs_def)
  have R: "refs (snd ((D1 @ D2) ! i)) \<subseteq> base P \<union> B \<union> fst ` set (D1 @ D2) \<and>
        imm (snd ((D1 @ D2) ! i)) \<subseteq> base P \<union> B \<union> fst ` set (take i (D1 @ D2))"
    if i: "i < length (D1 @ D2)" for i
  proof (cases "i < length D1")
    case True
    then show ?thesis using 1[unfolded wf_defs_def, THEN conjunct2, THEN conjunct2, rule_format, of i]
      by (auto simp: nth_append)
  next
    case False
    then have i': "i - length D1 < length D2" using i by simp
    have nth: "(D1 @ D2) ! i = D2 ! (i - length D1)" using False by (simp add: nth_append)
    have take: "take i (D1 @ D2) = D1 @ take (i - length D1) D2" using False by simp
    show ?thesis unfolding nth take
      using 2[unfolded wf_defs_def, THEN conjunct2, THEN conjunct2, rule_format, OF i'] by auto
  qed
  show ?thesis unfolding wf_defs_def using names dist R by blast
qed

lemma wf_defs_single:
  assumes "refs e \<subseteq> base P \<union> B" "imm e \<subseteq> base P \<union> B"
  shows "wf_defs P B c (Suc c) [(F (Suc c), e)]"
  using assms unfolding wf_defs_def by (auto simp: fresh_names_def)

lemma wf_defs_pts:
  assumes "refs e \<subseteq> base P \<union> B \<union> {Sfx (F (Suc c)) ''pts''}" "imm e \<subseteq> base P \<union> B \<union> {Sfx (F (Suc c)) ''pts''}"
  shows "wf_defs P B c (Suc c) [pts_def (F (Suc c)), (F (Suc c), e)]"
  using assms unfolding wf_defs_def
  by (auto simp: fresh_names_def pts_def_def base_def less_Suc_eq nth_Cons')

lemma refs_since_all:
  "wf_defs P B c (Suc c) (since_all_defs neg (F (Suc c)) al alc be bec)" if "al \<in> B" "be \<in> B"
  using that unfolding wf_defs_def
  by (auto simp: since_all_defs_def Let_def fresh_names_def base_def less_Suc_eq nth_Cons')

lemma refs_since_metric:
  "wf_defs P B c (Suc c) (since_metric_defs neg (F (Suc c)) I al alc be bec)" if "al \<in> B" "be \<in> B"
  using that unfolding wf_defs_def
  by (auto simp: since_metric_defs_def anchor_output_def Let_def fresh_names_def base_def less_Suc_eq nth_Cons')

lemma comp_wf:
  assumes "tsafe \<phi>" "pnames \<phi> \<subseteq> P" "comp c \<phi> = (nm, cs, c', Ds)"
  shows "c \<le> c' \<and> nm \<in> fst ` set Ds \<and> wf_defs P B c c' Ds"
  using assms
proof (induct \<phi> arbitrary: c nm cs c' Ds B rule: measure_induct_rule[where f = size])
  case (less \<phi>)
  note IH = less.hyps and safe = less.prems(1) and pn = less.prems(2) and c\<phi> = less.prems(3)
  show ?case
  proof (cases \<phi>)
    case (Pred p ts)
    have e: "c' = Suc c" "nm = F (Suc c)" "Ds = [(F (Suc c), comp_pred p ts (cols \<phi>))]"
      using c\<phi>[symmetric] unfolding Pred by (simp_all add: Let_def)
    have "p \<in> P" using pn unfolding Pred by simp
    then have "wf_defs P B c (Suc c) [(F (Suc c), comp_pred p ts (cols \<phi>))]"
      by (intro wf_defs_single) (auto simp: comp_pred_def base_def)
    then show ?thesis unfolding e by simp
  next
    case (Eq t1 t2)
    have e: "c' = Suc c" "nm = F (Suc c)" "Ds = [(F (Suc c), comp_eq t1 t2)]"
      using c\<phi>[symmetric] unfolding Eq by (simp_all add: Let_def)
    have "wf_defs P B c (Suc c) [(F (Suc c), comp_eq t1 t2)]"
      by (intro wf_defs_single) (auto simp: comp_eq_def base_def split: Formula.trm.splits)
    then show ?thesis unfolding e by simp
  next
    case (Neg \<phi>')
    obtain sn sc c1 D1 where cs1: "comp c \<phi>' = (sn, sc, c1, D1)" by (cases "comp c \<phi>'")
    have e: "c' = Suc c1" "nm = F (Suc c1)" "Ds = D1 @ [(F (Suc c1), comp_not sn)]"
      using c\<phi>[symmetric] unfolding Neg by (simp_all add: cs1 Let_def)
    have ih: "c \<le> c1 \<and> sn \<in> fst ` set D1 \<and> wf_defs P B c c1 D1"
      by (rule IH[OF _ _ _ cs1]) (use safe pn in \<open>auto simp: Neg\<close>)
    note le1 = ih[THEN conjunct1] and nm1 = ih[THEN conjunct2, THEN conjunct1] and wf1 = ih[THEN conjunct2, THEN conjunct2]
    have "wf_defs P B c (Suc c1) (D1 @ [(F (Suc c1), comp_not sn)])"
      by (rule wf_defs_append[OF wf1 wf_defs_single le1]) (use nm1 in \<open>auto simp: comp_not_def\<close>)
    then show ?thesis unfolding e using le1 by simp
  next
    case (Or \<phi>1 \<phi>2)
    obtain l lc c1 D1 where cl: "comp c \<phi>1 = (l, lc, c1, D1)" by (cases "comp c \<phi>1")
    obtain r rc c2 D2 where cr: "comp c1 \<phi>2 = (r, rc, c2, D2)" by (cases "comp c1 \<phi>2")
    have e: "c' = Suc c2" "nm = F (Suc c2)" "Ds = D1 @ D2 @ [(F (Suc c2), comp_or l r)]"
      using c\<phi>[symmetric] unfolding Or by (simp_all add: cl cr Let_def)
    have ih1: "c \<le> c1 \<and> l \<in> fst ` set D1 \<and> wf_defs P B c c1 D1"
      by (rule IH[OF _ _ _ cl]) (use safe pn in \<open>auto simp: Or\<close>)
    have ih2: "c1 \<le> c2 \<and> r \<in> fst ` set D2 \<and> wf_defs P (B \<union> fst ` set D1) c1 c2 D2"
      by (rule IH[OF _ _ _ cr]) (use safe pn in \<open>auto simp: Or\<close>)
    note le1 = ih1[THEN conjunct1] and nm1 = ih1[THEN conjunct2, THEN conjunct1] and wf1 = ih1[THEN conjunct2, THEN conjunct2]
    note le2 = ih2[THEN conjunct1] and nm2 = ih2[THEN conjunct2, THEN conjunct1] and wf2 = ih2[THEN conjunct2, THEN conjunct2]
    have "wf_defs P B c (Suc c2) (D1 @ D2 @ [(F (Suc c2), comp_or l r)])"
      by (rule wf_defs_append[OF wf1 wf_defs_append[OF wf2 wf_defs_single le2] le1])
         (use nm1 nm2 le2 in \<open>auto simp: comp_or_def\<close>)
    then show ?thesis unfolding e using le1 le2 by simp
  next
    case (Exists \<phi>')
    obtain sn sc c1 D1 where cs1: "comp c \<phi>' = (sn, sc, c1, D1)" by (cases "comp c \<phi>'")
    have ih: "c \<le> c1 \<and> sn \<in> fst ` set D1 \<and> wf_defs P B c c1 D1"
      by (rule IH[OF _ _ _ cs1]) (use safe pn in \<open>auto simp: Exists\<close>)
    note le1 = ih[THEN conjunct1] and nm1 = ih[THEN conjunct2, THEN conjunct1] and wf1 = ih[THEN conjunct2, THEN conjunct2]
    show ?thesis
    proof (cases "filter (\<lambda>x. x \<noteq> 0) sc = sc")
      case True
      have e: "c' = c1" "nm = sn" "Ds = D1" using c\<phi>[symmetric] True unfolding Exists by (simp_all add: cs1 Let_def)
      show ?thesis unfolding e using ih by simp
    next
      case False
      have e: "c' = Suc c1" "nm = F (Suc c1)" "Ds = D1 @ [(F (Suc c1), comp_exists sn sc (filter (\<lambda>x. x \<noteq> 0) sc))]"
        using c\<phi>[symmetric] False unfolding Exists by (simp_all add: cs1 Let_def)
      have "wf_defs P B c (Suc c1) (D1 @ [(F (Suc c1), comp_exists sn sc (filter (\<lambda>x. x \<noteq> 0) sc))])"
        by (rule wf_defs_append[OF wf1 wf_defs_single le1]) (use nm1 in \<open>auto simp: comp_exists_def\<close>)
      then show ?thesis unfolding e using le1 by simp
    qed
  next
    case (Prev I \<phi>')
    obtain sn sc c1 D1 where cs1: "comp c \<phi>' = (sn, sc, c1, D1)" by (cases "comp c \<phi>'")
    have ih: "c \<le> c1 \<and> sn \<in> fst ` set D1 \<and> wf_defs P B c c1 D1"
      by (rule IH[OF _ _ _ cs1]) (use safe pn in \<open>auto simp: Prev\<close>)
    note le1 = ih[THEN conjunct1] and nm1 = ih[THEN conjunct2, THEN conjunct1] and wf1 = ih[THEN conjunct2, THEN conjunct2]
    show ?thesis
    proof (cases "I = all")
      case True
      have e: "c' = Suc c1" "nm = F (Suc c1)" "Ds = D1 @ [(F (Suc c1), comp_prev_all sn)]"
        using c\<phi>[symmetric] True unfolding Prev by (simp_all add: cs1 Let_def)
      have "wf_defs P B c (Suc c1) (D1 @ [(F (Suc c1), comp_prev_all sn)])"
        by (rule wf_defs_append[OF wf1 wf_defs_single le1]) (use nm1 in \<open>auto simp: comp_prev_all_def base_def\<close>)
      then show ?thesis unfolding e using le1 by simp
    next
      case False
      have e: "c' = Suc c1" "nm = F (Suc c1)"
        "Ds = D1 @ [pts_def (F (Suc c1)), (F (Suc c1), comp_prev_metric I sn (F (Suc c1)))]"
        using c\<phi>[symmetric] False unfolding Prev by (simp_all add: cs1 Let_def)
      have "wf_defs P B c (Suc c1) (D1 @ [pts_def (F (Suc c1)), (F (Suc c1), comp_prev_metric I sn (F (Suc c1)))])"
        by (rule wf_defs_append[OF wf1 wf_defs_pts le1]) (use nm1 in \<open>auto simp: comp_prev_metric_def base_def\<close>)
      then show ?thesis unfolding e using le1 by simp
    qed
  next
    case (And \<phi>1 \<phi>2)
    show ?thesis
    proof (cases "is_neg \<phi>2 \<and> Formula.fv (un_neg \<phi>2) \<noteq> {}")
      case True
      obtain l lc c1 D1 where cl: "comp c \<phi>1 = (l, lc, c1, D1)" by (cases "comp c \<phi>1")
      obtain r rc c2 D2 where cr: "comp c1 (un_neg \<phi>2) = (r, rc, c2, D2)" by (cases "comp c1 (un_neg \<phi>2)")
      have e: "c' = Suc c2" "nm = F (Suc c2)" "Ds = D1 @ D2 @ [(F (Suc c2), comp_antijoin l lc r rc)]"
        using c\<phi>[symmetric] True unfolding And by (simp_all add: cl cr Let_def)
      have ih1: "c \<le> c1 \<and> l \<in> fst ` set D1 \<and> wf_defs P B c c1 D1"
        by (rule IH[OF _ _ _ cl]) (use safe pn True in \<open>auto simp: And\<close>)
      have ih2: "c1 \<le> c2 \<and> r \<in> fst ` set D2 \<and> wf_defs P (B \<union> fst ` set D1) c1 c2 D2"
        by (rule IH[OF _ _ _ cr])
           (use safe pn True pnames_un_neg[of \<phi>2] in \<open>auto simp: And intro: le_less_trans[OF un_neg_size]\<close>)
      note le1 = ih1[THEN conjunct1] and nm1 = ih1[THEN conjunct2, THEN conjunct1] and wf1 = ih1[THEN conjunct2, THEN conjunct2]
      note le2 = ih2[THEN conjunct1] and nm2 = ih2[THEN conjunct2, THEN conjunct1] and wf2 = ih2[THEN conjunct2, THEN conjunct2]
      have "wf_defs P B c (Suc c2) (D1 @ D2 @ [(F (Suc c2), comp_antijoin l lc r rc)])"
        by (rule wf_defs_append[OF wf1 wf_defs_append[OF wf2 wf_defs_single le2] le1])
           (use nm1 nm2 le2 in \<open>auto simp: comp_antijoin_def\<close>)
      then show ?thesis unfolding e using le1 le2 by simp
    next
      case nj2: False
      show ?thesis
      proof (cases "is_neg \<phi>1 \<and> Formula.fv (un_neg \<phi>1) \<noteq> {}")
        case True
        obtain l lc c1 D1 where cl: "comp c \<phi>2 = (l, lc, c1, D1)" by (cases "comp c \<phi>2")
        obtain r rc c2 D2 where cr: "comp c1 (un_neg \<phi>1) = (r, rc, c2, D2)" by (cases "comp c1 (un_neg \<phi>1)")
        have e: "c' = Suc c2" "nm = F (Suc c2)" "Ds = D1 @ D2 @ [(F (Suc c2), comp_antijoin l lc r rc)]"
          using c\<phi>[symmetric] True nj2 unfolding And by (simp_all add: cl cr Let_def)
        have ih1: "c \<le> c1 \<and> l \<in> fst ` set D1 \<and> wf_defs P B c c1 D1"
          by (rule IH[OF _ _ _ cl]) (use safe pn True nj2 in \<open>auto simp: And\<close>)
        have ih2: "c1 \<le> c2 \<and> r \<in> fst ` set D2 \<and> wf_defs P (B \<union> fst ` set D1) c1 c2 D2"
          by (rule IH[OF _ _ _ cr])
             (use safe pn True nj2 pnames_un_neg[of \<phi>1] in \<open>auto simp: And intro: le_less_trans[OF un_neg_size]\<close>)
        note le1 = ih1[THEN conjunct1] and nm1 = ih1[THEN conjunct2, THEN conjunct1] and wf1 = ih1[THEN conjunct2, THEN conjunct2]
        note le2 = ih2[THEN conjunct1] and nm2 = ih2[THEN conjunct2, THEN conjunct1] and wf2 = ih2[THEN conjunct2, THEN conjunct2]
        have "wf_defs P B c (Suc c2) (D1 @ D2 @ [(F (Suc c2), comp_antijoin l lc r rc)])"
          by (rule wf_defs_append[OF wf1 wf_defs_append[OF wf2 wf_defs_single le2] le1])
             (use nm1 nm2 le2 in \<open>auto simp: comp_antijoin_def\<close>)
        then show ?thesis unfolding e using le1 le2 by simp
      next
        case nj1: False
        obtain l lc c1 D1 where cl: "comp c \<phi>1 = (l, lc, c1, D1)" by (cases "comp c \<phi>1")
        obtain r rc c2 D2 where cr: "comp c1 \<phi>2 = (r, rc, c2, D2)" by (cases "comp c1 \<phi>2")
        have e: "c' = Suc c2" "nm = F (Suc c2)" "Ds = D1 @ D2 @ [(F (Suc c2), comp_join l lc r rc)]"
          using c\<phi>[symmetric] nj1 nj2 unfolding And by (simp_all add: cl cr Let_def)
        have ih1: "c \<le> c1 \<and> l \<in> fst ` set D1 \<and> wf_defs P B c c1 D1"
          by (rule IH[OF _ _ _ cl]) (use safe pn nj1 nj2 in \<open>auto simp: And\<close>)
        have ih2: "c1 \<le> c2 \<and> r \<in> fst ` set D2 \<and> wf_defs P (B \<union> fst ` set D1) c1 c2 D2"
          by (rule IH[OF _ _ _ cr]) (use safe pn nj1 nj2 in \<open>auto simp: And\<close>)
        note le1 = ih1[THEN conjunct1] and nm1 = ih1[THEN conjunct2, THEN conjunct1] and wf1 = ih1[THEN conjunct2, THEN conjunct2]
        note le2 = ih2[THEN conjunct1] and nm2 = ih2[THEN conjunct2, THEN conjunct1] and wf2 = ih2[THEN conjunct2, THEN conjunct2]
        have rj: "refs (comp_join l lc r rc) = {l, r}" "imm (comp_join l lc r rc) = {l, r}"
          by (simp_all add: comp_join_def Let_def insert_commute)
        have "wf_defs P B c (Suc c2) (D1 @ D2 @ [(F (Suc c2), comp_join l lc r rc)])"
          by (rule wf_defs_append[OF wf1 wf_defs_append[OF wf2 wf_defs_single le2] le1])
             (use nm1 nm2 le2 in \<open>auto simp: rj\<close>)
        then show ?thesis unfolding e using le1 le2 by simp
      qed
    qed
  next
    case (Since \<phi>1 I \<phi>2)
    let ?neg = "is_neg \<phi>1 \<and> Formula.fv (un_neg \<phi>1) \<noteq> {}"
    define \<alpha> where "\<alpha> = (if ?neg then un_neg \<phi>1 else \<phi>1)"
    obtain al alc c1 D1 where cl: "comp c \<alpha> = (al, alc, c1, D1)" by (cases "comp c \<alpha>")
    obtain be bec c2 D2 where cr: "comp c1 \<phi>2 = (be, bec, c2, D2)" by (cases "comp c1 \<phi>2")
    have cl': "(if ?neg then comp c (un_neg \<phi>1) else comp c \<phi>1) = (al, alc, c1, D1)"
    proof (cases ?neg)
      case True show ?thesis using cl unfolding \<alpha>_def if_P[OF True] .
    next
      case False show ?thesis using cl unfolding \<alpha>_def if_not_P[OF False] .
    qed
    let ?tail = "if I = all then since_all_defs ?neg (F (Suc c2)) al alc be bec
                 else since_metric_defs ?neg (F (Suc c2)) I al alc be bec"
    have e: "c' = Suc c2" "nm = F (Suc c2)" "Ds = D1 @ D2 @ ?tail"
      using c\<phi>[symmetric] unfolding Since by (simp_all add: cl' cr Let_def)
    have s\<alpha>: "tsafe \<alpha>" and s2: "tsafe \<phi>2" using safe unfolding Since \<alpha>_def by (auto split: if_splits)
    have size\<alpha>: "size \<alpha> \<le> size \<phi>1" unfolding \<alpha>_def using un_neg_size[of \<phi>1] by simp
    have pn\<alpha>: "pnames \<alpha> \<subseteq> P" unfolding \<alpha>_def using pn pnames_un_neg[of \<phi>1] unfolding Since by auto
    have ih1: "c \<le> c1 \<and> al \<in> fst ` set D1 \<and> wf_defs P B c c1 D1"
      by (rule IH[OF _ s\<alpha> pn\<alpha> cl]) (auto simp: Since intro: le_less_trans[OF size\<alpha>])
    have ih2: "c1 \<le> c2 \<and> be \<in> fst ` set D2 \<and> wf_defs P (B \<union> fst ` set D1) c1 c2 D2"
      by (rule IH[OF _ s2 _ cr]) (use pn in \<open>auto simp: Since\<close>)
    note le1 = ih1[THEN conjunct1] and nm1 = ih1[THEN conjunct2, THEN conjunct1] and wf1 = ih1[THEN conjunct2, THEN conjunct2]
    note le2 = ih2[THEN conjunct1] and nm2 = ih2[THEN conjunct2, THEN conjunct1] and wf2 = ih2[THEN conjunct2, THEN conjunct2]
    have al: "al \<in> B \<union> fst ` set D1 \<union> fst ` set D2" and be: "be \<in> B \<union> fst ` set D1 \<union> fst ` set D2"
      using nm1 nm2 by blast+
    have tail: "wf_defs P (B \<union> fst ` set D1 \<union> fst ` set D2) c2 (Suc c2) ?tail"
      by (cases "I = all") (simp_all add: refs_since_all[OF al be] refs_since_metric[OF al be])
    have nm: "F (Suc c2) \<in> fst ` set (D1 @ D2 @ ?tail)"
      by (cases "I = all") (auto simp: since_all_defs_def since_metric_defs_def anchor_output_def Let_def)
    have wf: "wf_defs P B c (Suc c2) (D1 @ D2 @ ?tail)"
      by (rule wf_defs_append[OF wf1 wf_defs_append[OF wf2 tail le2] le1]) (use le2 in simp_all)
    show ?thesis unfolding e
    proof (intro conjI)
      show "c \<le> Suc c2" using le1 le2 by simp
      show "F (Suc c2) \<in> fst ` set (D1 @ D2 @ ?tail)" by (rule nm)
      show "wf_defs P B c (Suc c2) (D1 @ D2 @ ?tail)" by (rule wf)
    qed
  qed (use safe in simp_all)
qed

text \<open>The distinguished names are pairwise distinct and distinct from all emitted names.\<close>

lemma pname_neq[simp]:
  "pname p \<noteq> mf_ts" "pname p \<noteq> mf_eof" "pname p \<noteq> mf_tick" "pname p \<noteq> mf_v" "pname p \<noteq> mf_closed"
  "pname p \<noteq> mf_setout" "pname p \<noteq> F k" "pname p \<noteq> Sfx x s"
  by (auto simp: pname_def)

lemma fresh_names_N[simp]: "N s \<notin> fresh_names c c'"
  by (auto simp: fresh_names_def)

theorem compile_policy_guarded:
  assumes safe: "tsafe \<phi>" and pn: "pnames \<phi> \<subseteq> set preds"
  shows "guarded (compile_policy preds \<phi>)"
proof -
  obtain root cs c D where cp: "comp 0 \<phi> = (root, cs, c, D)" by (cases "comp 0 \<phi>")
  let ?S = "compile_policy preds \<phi>"
  let ?verdict = "\<lambda>src. (mf_v, SLift [SRef src] [v_s] (VGt (SetSize (Var v_s)) (lit_nat 0)))"
  let ?closed = "(mf_closed, SLift [SRef root] [v_s] (SetMap (Var v_s) v_t empty_list))"
  let ?setout = "(mf_setout, SFilter (SRef root) (SRef mf_v))"
  let ?tail = "if cs = [] then [?verdict root] else [?closed, ?verdict mf_closed, ?setout]"
  have tins: "tins ?S = [mf_ts, mf_eof] @ map pname preds"
    and tdefs: "tdefs ?S = (mf_tick, SConst empty_set (SRef mf_ts)) # D @ ?tail"
    unfolding compile_policy_def cp by (simp_all add: Let_def)
  have wf: "0 \<le> c \<and> root \<in> fst ` set D \<and> wf_defs (set preds) {} 0 c D" by (rule comp_wf[OF safe pn cp])
  have namesD: "fst ` set D \<subseteq> fresh_names 0 c" and distD: "distinct (map fst D)"
    and R: "\<And>i. i < length D \<Longrightarrow> refs (snd (D ! i)) \<subseteq> base (set preds) \<union> fst ` set D \<and>
        imm (snd (D ! i)) \<subseteq> base (set preds) \<union> fst ` set (take i D)"
    using wf by (auto simp: wf_defs_def)
  have rootD: "root \<in> fst ` set D" using wf by simp
  have noN: "N s \<notin> fst ` set D" for s using namesD fresh_names_N by blast
  have base_names: "base (set preds) \<subseteq> names ?S" unfolding base_def names_def tins tdefs by auto
  have names_tick: "mf_tick \<in> fst ` set (take (Suc i) (tdefs ?S))" for i unfolding tdefs by simp
  have D_names: "fst ` set D \<subseteq> names ?S" unfolding names_def tdefs by auto
  have take_D: "fst ` set (take i D) \<subseteq> fst ` set (take (Suc i) (tdefs ?S))" for i
    unfolding tdefs by (auto simp: take_append)
  show ?thesis unfolding guarded_def
  proof (intro conjI)
    show "distinct (map fst (tdefs ?S))"
      unfolding tdefs using distD noN by (auto simp: pname_def)
  next
    show "set (tins ?S) \<inter> fst ` set (tdefs ?S) = {}"
      unfolding tins tdefs using noN by (auto simp: pname_def)
  next
    show "\<forall>i<length (tdefs ?S). refs (snd (tdefs ?S ! i)) \<subseteq> names ?S \<and>
        imm (snd (tdefs ?S ! i)) \<subseteq> set (tins ?S) \<union> fst ` set (take i (tdefs ?S))"
    proof (intro allI impI)
    fix i assume i: "i < length (tdefs ?S)"
    show "refs (snd (tdefs ?S ! i)) \<subseteq> names ?S \<and>
        imm (snd (tdefs ?S ! i)) \<subseteq> set (tins ?S) \<union> fst ` set (take i (tdefs ?S))"
    proof (cases i)
      case 0
      then show ?thesis unfolding tdefs names_def tins by simp
    next
      case (Suc j)
      show ?thesis
      proof (cases "j < length D")
        case True
        have nth: "tdefs ?S ! i = D ! j" unfolding tdefs Suc using True by (simp add: nth_append)
        have "refs (snd (D ! j)) \<subseteq> names ?S" using R[OF True] base_names D_names by blast
        moreover have "imm (snd (D ! j)) \<subseteq> set (tins ?S) \<union> fst ` set (take i (tdefs ?S))"
        proof -
          have "imm (snd (D ! j)) \<subseteq> base (set preds) \<union> fst ` set (take j D)" using R[OF True] by blast
          also have "\<dots> \<subseteq> set (tins ?S) \<union> fst ` set (take i (tdefs ?S))"
            using names_tick[of j] take_D[of j] unfolding Suc base_def tins by auto
          finally show ?thesis .
        qed
        ultimately show ?thesis unfolding nth by blast
      next
        case False
        let ?k = "j - length D"
        have nth: "tdefs ?S ! i = ?tail ! ?k" unfolding tdefs Suc using False by (simp add: nth_append)
        have k: "?k < length ?tail" using i False unfolding tdefs Suc by simp
        have take: "fst ` set D \<subseteq> fst ` set (take i (tdefs ?S))" unfolding tdefs Suc using False by auto
        have rootT: "root \<in> fst ` set (take i (tdefs ?S))" using rootD take by blast
        have closedT: "mf_closed \<in> fst ` set (take i (tdefs ?S))" if "cs \<noteq> []" "1 \<le> ?k"
          unfolding tdefs Suc using False that by (auto simp: take_Cons')
        have rootN: "root \<in> names ?S" using rootD D_names by blast
        have tailN: "fst ` set ?tail \<subseteq> names ?S" unfolding names_def tdefs by auto
        show ?thesis
        proof (cases "cs = []")
          case True
          then have "?k = 0" using k by simp
          then show ?thesis unfolding nth using True rootN rootT by simp
        next
          case False
          consider "?k = 0" | "?k = 1" | "?k = 2" using k False by (auto simp: less_Suc_eq)
          then show ?thesis
          proof cases
            case 1 then show ?thesis unfolding nth using False rootN rootT by simp
          next
            case 2 then show ?thesis unfolding nth using False rootN closedT[OF False] tailN by simp
          next
            case 3 then show ?thesis unfolding nth using False rootN rootT tailN closedT[OF False]
              unfolding tdefs Suc using \<open>\<not> j < length D\<close> by (auto simp: take_Cons' names_def)
          qed
        qed
      qed
    qed
    qed
  qed
qed

corollary compile_policy_model:
  assumes "tsafe \<phi>" "pnames \<phi> \<subseteq> set preds"
  shows "is_model ins (compile_policy preds \<phi>) (sem (compile_policy preds \<phi>) ins)"
  by (rule sem_is_model[OF compile_policy_guarded[OF assms]])

corollary compile_policy_unique:
  assumes "tsafe \<phi>" "pnames \<phi> \<subseteq> set preds"
    and "is_model ins (compile_policy preds \<phi>) \<rho>1" "is_model ins (compile_policy preds \<phi>) \<rho>2"
    and "x \<in> names (compile_policy preds \<phi>)"
  shows "\<rho>1 x t = \<rho>2 x t"
  by (rule model_unique[OF compile_policy_guarded[OF assms(1,2)] assms(3,4,5)])

text \<open>The canonical model computed by the constructive semantics delivers the verdicts.\<close>

corollary compile_policy_sem:
  assumes fin: "fin_trace \<sigma>" and ints: "int_trace \<sigma>" and inp: "input_ok \<sigma> ins"
    and safe: "tsafe \<phi>" and ic: "int_consts \<phi>" and pn: "pnames \<phi> \<subseteq> set preds"
  shows "sem (compile_policy preds \<phi>) ins mf_v t = Some (VBool (\<exists>v. Formula.sat \<sigma> Map.empty v t \<phi>))"
  by (rule compile_policy_sound[OF fin ints inp compile_policy_model[OF safe pn] safe ic pn])

end
