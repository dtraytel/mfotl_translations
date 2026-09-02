theory MFOTL_To_TeSSLa_Streams
  imports "MFODL_Monitor_Optimized.Formula"
begin

section \<open>The relational reference layer of the MFOTL to TeSSLa translation\<close>

text \<open>
  This theory is the reference layer of the correctness proof of the MonitoringFace
  compiler mfotl2tessla.py (see TeSSLa.thy for the deep embedding of the generated
  TeSSLa code and MFOTL_To_TeSSLa.thy for the compiler and its correctness theorems).
  It describes what the generated streams compute in relational terms, and proves that
  these relations are the MFOTL semantics of the AFP entry MFODL_Monitor_Optimized.

  The compiler's encoding is relational and synchronous: the TeSSLa time axis is the
  time-point index; the timestamps are data, carried on an input stream that ticks at
  every time-point; each predicate of the signature becomes one input stream holding,
  per time-point, the set of its argument tuples; and every subformula compiles to one
  set-valued stream that ticks at every time-point and holds the subformula's
  relation, i.e., the set of satisfying assignments to its free variables.  The
  reference layer models such a stream as a function from time-points to relations
  (functions tsl and t_root below); a recursive stream definition
  "def s = f(merge(last(s, ts), tick), ...)" corresponds to a primitive recursion whose
  value at time-point 0 sees the empty relation and at i+1 sees the value at i.  The
  theory MFOTL_To_TeSSLa proves that every model of the generated TeSSLa specification
  (evaluated by the deep semantics of TeSSLa.thy) carries exactly the encodings of these
  reference streams.

  A tuple is a finite map from (de Bruijn) variables to values, which is isomorphic
  to the compiler's list representation over the sorted column order.  Each compile_*
  method of the compiler corresponds to one clause of the function tsl below, and the
  emitted stream equations correspond to the recursions t_since and t_sinceM_reg,
  including the anchor registers of the metric operators and their earliest-anchor
  deduplication for intervals with an infinite right endpoint.

  The supported fragment is the compiler's own safety check (check_safety),
  formalized as tsafe: predicates over variables and constants, equalities with at
  least one constant side, closed negation, joins and covered anti-joins, unions with
  equal free variables, existential quantification, and the metric past operators
  Prev and Since (with a possibly negated left-hand side whose variables are covered
  by the right-hand side).  The bounded-future root operators of the compiler's
  phase 2 (Next, Eventually, Until at the root, with late, tagged verdicts) are
  covered in the final section, on the infinite traces of the AFP formalization.

  The main results are tsl_correct -- the stream of a safe subformula holds, at every
  time-point, exactly the encodings of its satisfying assignments -- and
  verdict_correct / t_root_correct, which relate the verdict streams to the
  satisfaction of the existential closure.
\<close>

subsection \<open>Tuples as finite maps\<close>

type_synonym tuple = "nat \<rightharpoonup> event_data"
type_synonym trel = "tuple set"

definition ttuple :: "nat set \<Rightarrow> Formula.env \<Rightarrow> tuple" where
  "ttuple X v = (\<lambda>x. if x \<in> X then Some (v ! x) else None)"

lemma dom_ttuple[simp]: "dom (ttuple X v) = X"
  by (auto simp: ttuple_def split: if_splits)

lemma ttuple_empty[simp]: "ttuple {} v = Map.empty"
  by (simp add: ttuple_def)

lemma ttuple_eq_iff: "ttuple X v = ttuple X v' \<longleftrightarrow> (\<forall>x \<in> X. v ! x = v' ! x)"
  by (auto simp: ttuple_def fun_eq_iff split: if_splits)

lemma ttuple_restrict: "Y \<subseteq> X \<Longrightarrow> ttuple X v |` Y = ttuple Y v"
  by (auto simp: ttuple_def restrict_map_def fun_eq_iff subset_eq)

lemma ttuple_apply: "x \<in> X \<Longrightarrow> ttuple X v x = Some (v ! x)"
  by (simp add: ttuple_def)

lemma ttuple_union: "ttuple (X \<union> Y) v = ttuple X v ++ ttuple Y v"
  by (rule ext) (auto simp: ttuple_def map_add_def split: option.splits)

lemma ttuple_surj:
  assumes "dom w = X" "finite X"
  shows "\<exists>v. w = ttuple X v"
proof -
  let ?n = "Suc (Max X)"
  let ?v = "map (\<lambda>x. case w x of Some d \<Rightarrow> d | None \<Rightarrow> undefined) [0 ..< ?n]"
  have "w = ttuple X ?v"
  proof (rule ext)
    fix x
    show "w x = ttuple X ?v x"
    proof (cases "x \<in> X")
      case True
      then have "x < ?n" using assms(2) by (simp add: le_imp_less_Suc Max_ge)
      moreover from True assms(1) obtain d where "w x = Some d" by auto
      ultimately show ?thesis using True by (simp add: ttuple_def del: upt_Suc)
    next
      case False
      then show ?thesis using assms(1) by (auto simp: ttuple_def domIff)
    qed
  qed
  then show ?thesis ..
qed

subsection \<open>Input streams\<close>

text \<open>
  The trace converter feeds, per time-point, the timestamp on mf_ts and the set of
  argument tuples of each predicate on mf_p_<name> (an absent event is the empty
  relation, restored by merging with the empty tick).
\<close>

definition pstream :: "Formula.trace \<Rightarrow> Formula.name \<Rightarrow> nat \<Rightarrow> event_data list set" where
  "pstream \<sigma> p i = {as. (p, as) \<in> \<Gamma> \<sigma> i}"

subsection \<open>The compiled operators\<close>

text \<open>
  compile_pred: the raw tuples are filtered by arity, by the constant arguments and
  by repeated-variable equalities, and projected to the free variables (the compiler
  reads each variable at its first position; a tuple as a map exists iff such a
  consistent read exists).
\<close>

definition tmatch :: "Formula.trm list \<Rightarrow> event_data list \<Rightarrow> tuple \<Rightarrow> bool" where
  "tmatch ts as w \<longleftrightarrow> length as = length ts \<and>
     (\<forall>k < length ts. case ts ! k of
        Formula.Var x \<Rightarrow> w x = Some (as ! k)
      | Formula.Const c \<Rightarrow> as ! k = c
      | _ \<Rightarrow> False)"

definition t_pred :: "Formula.trm list \<Rightarrow> event_data list set \<Rightarrow> trel" where
  "t_pred ts D = {w. dom w = (\<Union>t \<in> set ts. Formula.fv_trm t) \<and> (\<exists>as \<in> D. tmatch ts as w)}"

text \<open>compile_eq: a constant singleton relation, or a 0-ary constant relation.\<close>

definition t_eq :: "Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> trel" where
  "t_eq t1 t2 = (case (t1, t2) of
      (Formula.Var x, Formula.Const c) \<Rightarrow> {[x \<mapsto> c]}
    | (Formula.Const c, Formula.Var x) \<Rightarrow> {[x \<mapsto> c]}
    | (Formula.Const c, Formula.Const d) \<Rightarrow> (if c = d then {Map.empty} else {})
    | _ \<Rightarrow> {})"

text \<open>compile_join and compile_antijoin.\<close>

definition tjoin :: "trel \<Rightarrow> trel \<Rightarrow> trel" where
  "tjoin a b = {wa ++ wb | wa wb. wa \<in> a \<and> wb \<in> b \<and> (\<forall>x \<in> dom wa \<inter> dom wb. wa x = wb x)}"

text \<open>
  compile_since, interval [0, oo): the stream equation
    keep_i = {t in X_{i-1} . proj t in alpha_i}   (complemented for a negated lhs)
    X_i = beta_i UNION keep_i
  with X_{-1} the empty relation (merge(last(X, ts), tick)).
\<close>

fun t_since :: "bool \<Rightarrow> nat set \<Rightarrow> (nat \<Rightarrow> trel) \<Rightarrow> (nat \<Rightarrow> trel) \<Rightarrow> nat \<Rightarrow> trel" where
  "t_since neg X a b 0 = b 0"
| "t_since neg X a b (Suc i) =
    b (Suc i) \<union> {w \<in> t_since neg X a b i. ((w |` X \<in> a (Suc i)) \<noteq> neg)}"

lemma t_since_iff:
  "w \<in> t_since neg X a b i \<longleftrightarrow>
    (\<exists>j \<le> i. w \<in> b j \<and> (\<forall>k \<in> {j <.. i}. (w |` X \<in> a k) \<noteq> neg))"
proof (induct i)
  case (Suc i)
  show ?case
  proof
    assume "w \<in> t_since neg X a b (Suc i)"
    then consider "w \<in> b (Suc i)" | "w \<in> t_since neg X a b i" "(w |` X \<in> a (Suc i)) \<noteq> neg"
      by auto
    then show "\<exists>j \<le> Suc i. w \<in> b j \<and> (\<forall>k \<in> {j <.. Suc i}. (w |` X \<in> a k) \<noteq> neg)"
    proof cases
      case 1
      then show ?thesis by (intro exI[of _ "Suc i"]) auto
    next
      case 2
      with Suc obtain j where "j \<le> i" "w \<in> b j" "\<forall>k \<in> {j <.. i}. (w |` X \<in> a k) \<noteq> neg"
        by auto
      with 2(2) show ?thesis
        by (intro exI[of _ j]) (auto simp: le_Suc_eq elim: le_SucE)
    qed
  next
    assume "\<exists>j \<le> Suc i. w \<in> b j \<and> (\<forall>k \<in> {j <.. Suc i}. (w |` X \<in> a k) \<noteq> neg)"
    then obtain j where j: "j \<le> Suc i" "w \<in> b j" "\<forall>k \<in> {j <.. Suc i}. (w |` X \<in> a k) \<noteq> neg"
      by auto
    show "w \<in> t_since neg X a b (Suc i)"
    proof (cases "j = Suc i")
      case True
      with j show ?thesis by auto
    next
      case False
      with j have "j \<le> i" by auto
      with j Suc have "w \<in> t_since neg X a b i" by auto
      with j show ?thesis by auto
    qed
  qed
qed auto

text \<open>
  The metric anchor register (compile_since, metric case; compile_once uses the same
  register with a trivial continuity check).  An anchor is a pair of the timestamp of
  the anchoring beta-occurrence and its tuple.  At every time-point the register drops
  the anchors whose age exceeds the right endpoint or whose alpha-continuity fails,
  and adds an anchor for every current beta-tuple; for an infinite right endpoint an
  anchor is added only if the tuple is not yet anchored (the existing, earlier anchor
  dominates the lower-bound check and never expires, bounding memory).  The output at
  a time-point consists of the anchored tuples whose age reaches the left endpoint.
\<close>

definition t_within :: "\<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "t_within I n t \<longleftrightarrow> enat (n - t) \<le> right I"

definition anchor_add :: "\<I> \<Rightarrow> nat \<Rightarrow> trel \<Rightarrow> (nat \<times> tuple) set \<Rightarrow> (nat \<times> tuple) set" where
  "anchor_add I now B R = R \<union> {(now, w) | w. w \<in> B \<and> (right I = \<infinity> \<longrightarrow> w \<notin> snd ` R)}"

fun t_sinceM_reg :: "bool \<Rightarrow> nat set \<Rightarrow> \<I> \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> trel) \<Rightarrow> (nat \<Rightarrow> trel) \<Rightarrow>
    nat \<Rightarrow> (nat \<times> tuple) set" where
  "t_sinceM_reg neg X I ts a b 0 = anchor_add I (ts 0) (b 0) {}"
| "t_sinceM_reg neg X I ts a b (Suc i) = anchor_add I (ts (Suc i)) (b (Suc i))
    {tw \<in> t_sinceM_reg neg X I ts a b i.
       t_within I (ts (Suc i)) (fst tw) \<and> (snd tw |` X \<in> a (Suc i)) \<noteq> neg}"

definition t_outp :: "\<I> \<Rightarrow> nat \<Rightarrow> (nat \<times> tuple) set \<Rightarrow> trel" where
  "t_outp I now R = {w. \<exists>t. (t, w) \<in> R \<and> left I \<le> now - t}"

definition t_since_full :: "bool \<Rightarrow> nat set \<Rightarrow> \<I> \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> trel) \<Rightarrow>
    (nat \<Rightarrow> trel) \<Rightarrow> nat \<Rightarrow> trel" where
  "t_since_full neg X I ts a b i = (if I = all then t_since neg X a b i
     else t_outp I (ts i) (t_sinceM_reg neg X I ts a b i))"

subsection \<open>Congruence rules for the recursions\<close>

lemma t_since_cong:
  "(\<And>j. j \<le> i \<Longrightarrow> a j = a' j) \<Longrightarrow> (\<And>j. j \<le> i \<Longrightarrow> b j = b' j) \<Longrightarrow>
    t_since neg X a b i = t_since neg X a' b' i"
  by (induct i) auto

lemma t_sinceM_reg_cong:
  "(\<And>j. j \<le> i \<Longrightarrow> a j = a' j) \<Longrightarrow> (\<And>j. j \<le> i \<Longrightarrow> b j = b' j) \<Longrightarrow>
    t_sinceM_reg neg X I ts a b i = t_sinceM_reg neg X I ts a' b' i"
  by (induct i) auto

lemma t_since_full_cong[fundef_cong]:
  assumes "\<And>j. j \<le> i \<Longrightarrow> a j = a' j" and "\<And>j. j \<le> i \<Longrightarrow> b j = b' j"
  shows "t_since_full neg X I ts a b i = t_since_full neg X I ts a' b' i"
  using t_since_cong[where neg = neg and X = X, OF assms]
    t_sinceM_reg_cong[where neg = neg and X = X and I = I and ts = ts, OF assms]
  by (simp add: t_since_full_def)

subsection \<open>Correctness of the metric register\<close>

lemma left_all[simp]: "left all = 0"
  by transfer simp

lemma right_all[simp]: "right all = \<infinity>"
  by transfer simp

context
  fixes neg :: bool and X :: "nat set" and I :: \<I> and ts :: "nat \<Rightarrow> nat"
    and a b :: "nat \<Rightarrow> trel"
  assumes ts_mono: "\<And>j k. j \<le> k \<Longrightarrow> ts j \<le> ts k"
begin

private definition alive :: "nat \<Rightarrow> nat \<Rightarrow> tuple \<Rightarrow> bool" where
  "alive j i w \<longleftrightarrow> j \<le> i \<and> w \<in> b j \<and> (\<forall>k \<in> {j <.. i}. (w |` X \<in> a k) \<noteq> neg)"

private abbreviation (input) reg :: "nat \<Rightarrow> (nat \<times> tuple) set" where
  "reg \<equiv> t_sinceM_reg neg X I ts a b"

private abbreviation (input) kept :: "nat \<Rightarrow> (nat \<times> tuple) set" where
  "kept i \<equiv> {tw \<in> reg i. t_within I (ts (Suc i)) (fst tw) \<and> (snd tw |` X \<in> a (Suc i)) \<noteq> neg}"

private lemma reg_Suc: "reg (Suc i) = anchor_add I (ts (Suc i)) (b (Suc i)) (kept i)"
  by simp

private lemma kept_iff:
  "(t, w) \<in> kept i \<longleftrightarrow> (t, w) \<in> reg i \<and> t_within I (ts (Suc i)) t \<and> (w |` X \<in> a (Suc i)) \<noteq> neg"
  by auto

private lemma anchor_add_iff:
  "(t, w) \<in> anchor_add I n B R \<longleftrightarrow>
    ((t, w) \<in> R \<or> (t = n \<and> w \<in> B \<and> (right I = \<infinity> \<longrightarrow> w \<notin> snd ` R)))"
  by (auto simp: anchor_add_def)

private lemma alive_Suc:
  "alive j (Suc i) w \<longleftrightarrow>
    (j = Suc i \<and> w \<in> b (Suc i)) \<or> (alive j i w \<and> (w |` X \<in> a (Suc i)) \<noteq> neg)"
  by (auto simp: alive_def le_Suc_eq elim: le_SucE)

private lemma alive0: "alive j 0 w \<longleftrightarrow> j = 0 \<and> w \<in> b 0"
  by (auto simp: alive_def)

private lemma t_within_self: "t_within I t t"
  by (simp add: t_within_def zero_enat_def[symmetric])

private lemma t_within_Suc:
  assumes "t_within I (ts (Suc i)) (ts j)"
  shows "t_within I (ts i) (ts j)"
proof -
  have "enat (ts i - ts j) \<le> enat (ts (Suc i) - ts j)"
    by (simp add: diff_le_mono ts_mono)
  also have "\<dots> \<le> right I" using assms by (simp add: t_within_def)
  finally show ?thesis by (simp add: t_within_def)
qed

private lemma reg_fin_iff:
  assumes fin: "right I \<noteq> \<infinity>"
  shows "(t, w) \<in> reg i \<longleftrightarrow> (\<exists>j. alive j i w \<and> t = ts j \<and> t_within I (ts i) (ts j))"
proof (induct i arbitrary: t)
  case 0
  show ?case by (auto simp: anchor_add_def alive0 t_within_self)
next
  case (Suc i)
  show ?case
  proof
    assume "(t, w) \<in> reg (Suc i)"
    then consider "t = ts (Suc i)" "w \<in> b (Suc i)"
      | "(t, w) \<in> reg i" "t_within I (ts (Suc i)) t" "(w |` X \<in> a (Suc i)) \<noteq> neg"
      unfolding reg_Suc anchor_add_iff kept_iff by blast
    then show "\<exists>j. alive j (Suc i) w \<and> t = ts j \<and> t_within I (ts (Suc i)) (ts j)"
    proof cases
      case 1
      then show ?thesis
        by (intro exI[of _ "Suc i"]) (auto simp: alive_def t_within_self)
    next
      case 2
      with Suc obtain j where "alive j i w" "t = ts j" by auto
      with 2 show ?thesis by (auto simp: alive_Suc)
    qed
  next
    assume "\<exists>j. alive j (Suc i) w \<and> t = ts j \<and> t_within I (ts (Suc i)) (ts j)"
    then obtain j where j: "alive j (Suc i) w" "t = ts j" "t_within I (ts (Suc i)) (ts j)"
      by auto
    from j(1) show "(t, w) \<in> reg (Suc i)"
      unfolding alive_Suc
    proof (elim disjE conjE)
      assume "j = Suc i" "w \<in> b (Suc i)"
      then show ?thesis using j(2) fin
        unfolding reg_Suc anchor_add_iff by auto
    next
      assume *: "alive j i w" "(w |` X \<in> a (Suc i)) \<noteq> neg"
      have "(t, w) \<in> reg i"
        using Suc * j(2,3) t_within_Suc by auto
      then have "(t, w) \<in> kept i"
        using * j(2,3) by (auto simp: kept_iff)
      then show ?thesis
        unfolding reg_Suc anchor_add_iff by auto
    qed
  qed
qed

private lemma reg_inf_iff:
  assumes inf: "right I = \<infinity>"
  shows "(t, w) \<in> reg i \<longleftrightarrow> ((\<exists>j. alive j i w) \<and> t = ts (LEAST j. alive j i w))"
proof (induct i arbitrary: t)
  case 0
  have L: "(LEAST j. alive j 0 w) = 0" if "w \<in> b 0"
    using that by (intro Least_equality) (auto simp: alive0)
  show ?case by (auto simp: anchor_add_def alive0 L)
next
  case (Suc i)
  show ?case
  proof (cases "\<exists>j. alive j i w \<and> (w |` X \<in> a (Suc i)) \<noteq> neg")
    case True
    then obtain j0 where j0: "alive j0 i w" "(w |` X \<in> a (Suc i)) \<noteq> neg" by auto
    let ?L = "LEAST j. alive j i w"
    have old: "(ts ?L, w) \<in> reg i"
      using j0(1) Suc by auto
    have inf_within: "t_within I n t'" for n t'
      using inf by (simp add: t_within_def)
    have kept: "(ts ?L, w) \<in> kept i"
      using old j0(2) inf_within by (auto simp: kept_iff)
    have alive_iff: "alive j (Suc i) w \<longleftrightarrow> (j = Suc i \<and> w \<in> b (Suc i)) \<or> alive j i w" for j
      using j0(2) by (auto simp: alive_Suc)
    have aliveL: "alive ?L i w"
      by (rule LeastI[of "\<lambda>j. alive j i w" j0]) (rule j0(1))
    have least_eq: "(LEAST j. alive j (Suc i) w) = ?L"
    proof (rule Least_equality)
      show "alive ?L (Suc i) w"
        using aliveL alive_iff by auto
    next
      fix y assume "alive y (Suc i) w"
      then consider "y = Suc i" | "alive y i w" using alive_iff by auto
      then show "?L \<le> y"
      proof cases
        case 1
        have "?L \<le> j0" by (rule Least_le) (rule j0(1))
        also have "j0 \<le> i" using j0(1) by (simp add: alive_def)
        finally show ?thesis using 1 by simp
      next
        case 2
        then show ?thesis by (rule Least_le)
      qed
    qed
    show ?thesis
    proof
      assume "(t, w) \<in> reg (Suc i)"
      then consider (new) "t = ts (Suc i)" "w \<in> b (Suc i)" "w \<notin> snd ` kept i"
        | (old') "(t, w) \<in> kept i"
        using inf unfolding reg_Suc anchor_add_iff by blast
      then show "(\<exists>j. alive j (Suc i) w) \<and> t = ts (LEAST j. alive j (Suc i) w)"
      proof cases
        case new
        from kept new(3) have False by (force simp: image_iff)
        then show ?thesis ..
      next
        case old'
        then have "(t, w) \<in> reg i" by (auto simp: kept_iff)
        with Suc have "\<exists>j. alive j i w" "t = ts ?L" by auto
        then show ?thesis using alive_iff least_eq by auto
      qed
    next
      assume "(\<exists>j. alive j (Suc i) w) \<and> t = ts (LEAST j. alive j (Suc i) w)"
      then have t: "t = ts ?L" using least_eq by auto
      show "(t, w) \<in> reg (Suc i)"
        using kept t unfolding reg_Suc anchor_add_iff by auto
    qed
  next
    case False
    then have dead: "\<not> (alive j i w \<and> (w |` X \<in> a (Suc i)) \<noteq> neg)" for j by auto
    have alive_iff: "alive j (Suc i) w \<longleftrightarrow> j = Suc i \<and> w \<in> b (Suc i)" for j
      using dead by (auto simp: alive_Suc)
    have not_kept: "(t', w) \<notin> kept i" for t'
      using Suc dead by (auto simp: kept_iff)
    show ?thesis
    proof (cases "w \<in> b (Suc i)")
      case True
      have mem_iff: "(t, w) \<in> reg (Suc i) \<longleftrightarrow> t = ts (Suc i)"
        using not_kept True unfolding reg_Suc anchor_add_iff
        by (auto simp: image_iff dest!: sym[of _ w])
      have L: "(LEAST j. alive j (Suc i) w) = Suc i"
        using alive_iff True by (intro Least_equality) auto
      show ?thesis using mem_iff alive_iff True L by auto
    next
      case False
      have "(t, w) \<notin> reg (Suc i)"
        using not_kept False unfolding reg_Suc anchor_add_iff by auto
      moreover have "\<not> alive j (Suc i) w" for j using alive_iff False by auto
      ultimately show ?thesis by auto
    qed
  qed
qed

lemma t_since_full_iff:
  "w \<in> t_since_full neg X I ts a b i \<longleftrightarrow>
    (\<exists>j \<le> i. mem (ts i - ts j) I \<and> w \<in> b j \<and> (\<forall>k \<in> {j <.. i}. (w |` X \<in> a k) \<noteq> neg))"
proof (cases "I = all")
  case True
  then show ?thesis by (simp add: t_since_full_def t_since_iff)
next
  case False
  show ?thesis
  proof (cases "right I")
    case (enat B)
    then have fin: "right I \<noteq> \<infinity>" by simp
    show ?thesis using False
      unfolding t_since_full_def t_outp_def
      by (auto simp: reg_fin_iff[OF fin] alive_def t_within_def)
  next
    case infinity
    show ?thesis
    proof
      assume "w \<in> t_since_full neg X I ts a b i"
      then obtain t where t: "(t, w) \<in> reg i" "left I \<le> ts i - t"
        using False by (auto simp: t_since_full_def t_outp_def)
      from t(1) obtain j where ex: "alive j i w" and least: "t = ts (LEAST j. alive j i w)"
        using reg_inf_iff[OF infinity] by auto
      have aliveL: "alive (LEAST j. alive j i w) i w"
        by (rule LeastI[of "\<lambda>j. alive j i w" j]) (rule ex)
      have memL: "mem (ts i - ts (LEAST j. alive j i w)) I"
        using t(2) least infinity by simp
      have L: "(LEAST j. alive j i w) \<le> i" "w \<in> b (LEAST j. alive j i w)"
        "\<forall>k \<in> {(LEAST j. alive j i w) <.. i}. (w |` X \<in> a k) \<noteq> neg"
        using aliveL unfolding alive_def by blast+
      show "\<exists>j \<le> i. mem (ts i - ts j) I \<and> w \<in> b j \<and> (\<forall>k \<in> {j <.. i}. (w |` X \<in> a k) \<noteq> neg)"
        using L memL by blast
    next
      assume "\<exists>j \<le> i. mem (ts i - ts j) I \<and> w \<in> b j \<and> (\<forall>k \<in> {j <.. i}. (w |` X \<in> a k) \<noteq> neg)"
      then obtain j where j: "j \<le> i" "mem (ts i - ts j) I" "w \<in> b j"
        "\<forall>k \<in> {j <.. i}. (w |` X \<in> a k) \<noteq> neg" by auto
      then have av: "alive j i w" by (auto simp: alive_def)
      have le: "(LEAST j. alive j i w) \<le> j"
        by (rule Least_le) (rule av)
      have "ts (LEAST j. alive j i w) \<le> ts j" using le by (rule ts_mono)
      then have low: "left I \<le> ts i - ts (LEAST j. alive j i w)"
        using j(2) by (auto intro: order_trans diff_le_mono2)
      have "(ts (LEAST j. alive j i w), w) \<in> reg i"
        using reg_inf_iff[OF infinity] av by auto
      then show "w \<in> t_since_full neg X I ts a b i"
        using low False by (auto simp: t_since_full_def t_outp_def)
    qed
  qed
qed

end

subsection \<open>Specification combinator lemmas\<close>

text \<open>
  The relational operators are correct with respect to "sets of encoded satisfying
  assignments", for any satisfaction predicates that depend only on the respective
  free variables.
\<close>

lemma restrict_mem_spec:
  assumes YX: "Y \<subseteq> X"
    and Q: "\<And>v v'. (\<forall>x \<in> Y. v ! x = v' ! x) \<Longrightarrow> Q v = Q v'"
  shows "(ttuple X v |` Y \<in> {ttuple Y u | u. Q u}) = Q v"
proof
  assume "ttuple X v |` Y \<in> {ttuple Y u | u. Q u}"
  then obtain u where "ttuple Y v = ttuple Y u" "Q u"
    using ttuple_restrict[OF YX] by auto
  then show "Q v" using Q[of v u] by (auto simp: ttuple_eq_iff)
next
  assume "Q v"
  then show "ttuple X v |` Y \<in> {ttuple Y u | u. Q u}"
    using ttuple_restrict[OF YX] by auto
qed

lemma map_add_restrict_left:
  assumes "dom w1 = X" "dom w2 = Y" "\<forall>x \<in> X \<inter> Y. w1 x = w2 x"
  shows "(w1 ++ w2) |` X = w1"
proof (rule ext)
  fix x
  show "((w1 ++ w2) |` X) x = w1 x"
    using assms
    by (cases "w2 x")
      (fastforce simp: restrict_map_def map_add_def domIff split: option.splits)+
qed

lemma map_add_restrict_right:
  assumes "dom w2 = Y"
  shows "(w1 ++ w2) |` Y = w2"
proof (rule ext)
  fix x
  show "((w1 ++ w2) |` Y) x = w2 x"
    using assms by (cases "w2 x") (auto simp: restrict_map_def map_add_def domIff split: option.splits)
qed

lemma tjoin_spec:
  assumes fin: "finite X" "finite Y"
    and P: "\<And>v v'. (\<forall>x \<in> X. v ! x = v' ! x) \<Longrightarrow> P v = P v'"
    and Q: "\<And>v v'. (\<forall>x \<in> Y. v ! x = v' ! x) \<Longrightarrow> Q v = Q v'"
  shows "tjoin {ttuple X v | v. P v} {ttuple Y v | v. Q v}
       = {ttuple (X \<union> Y) v | v. P v \<and> Q v}"
proof (intro set_eqI iffI)
  fix w assume "w \<in> tjoin {ttuple X v | v. P v} {ttuple Y v | v. Q v}"
  then obtain va vb where ab: "w = ttuple X va ++ ttuple Y vb" "P va" "Q vb"
    and compat: "\<forall>x \<in> dom (ttuple X va) \<inter> dom (ttuple Y vb). ttuple X va x = ttuple Y vb x"
    by (auto simp: tjoin_def)
  have dw: "dom w = X \<union> Y" by (auto simp: ab(1))
  then obtain v where v: "w = ttuple (X \<union> Y) v"
    using ttuple_surj fin by blast
  have restX: "w |` X = ttuple X va"
    unfolding ab(1) by (intro map_add_restrict_left[of _ X _ Y]) (use compat in auto)
  have "ttuple X v = ttuple X va"
    using v restX ttuple_restrict[of X "X \<union> Y" v] by auto
  then have Pv: "P v" using ab(2) P[of v va] by (auto simp: ttuple_eq_iff)
  have restY: "w |` Y = ttuple Y vb"
    unfolding ab(1) by (intro map_add_restrict_right[of _ Y]) auto
  have "ttuple Y v = ttuple Y vb"
    using v restY ttuple_restrict[of Y "X \<union> Y" v] by auto
  then have Qv: "Q v" using ab(3) Q[of v vb] by (auto simp: ttuple_eq_iff)
  show "w \<in> {ttuple (X \<union> Y) v | v. P v \<and> Q v}"
    using v Pv Qv by auto
next
  fix w assume "w \<in> {ttuple (X \<union> Y) v | v. P v \<and> Q v}"
  then obtain v where v: "w = ttuple (X \<union> Y) v" "P v" "Q v" by auto
  have "w = ttuple X v ++ ttuple Y v" by (simp add: v(1) ttuple_union)
  moreover have "\<forall>x \<in> dom (ttuple X v) \<inter> dom (ttuple Y v). ttuple X v x = ttuple Y v x"
    by (auto simp: ttuple_apply)
  moreover have "ttuple X v \<in> {ttuple X v | v. P v}" using v(2) by auto
  moreover have "ttuple Y v \<in> {ttuple Y v | v. Q v}" using v(3) by auto
  ultimately show "w \<in> tjoin {ttuple X v | v. P v} {ttuple Y v | v. Q v}"
    unfolding tjoin_def by blast
qed

lemma antijoin_spec:
  assumes YX: "Y \<subseteq> X"
    and Q: "\<And>v v'. (\<forall>x \<in> Y. v ! x = v' ! x) \<Longrightarrow> Q v = Q v'"
  shows "{w \<in> {ttuple X v | v. P v}. w |` Y \<notin> {ttuple Y u | u. Q u}}
       = {ttuple X v | v. P v \<and> \<not> Q v}"
proof -
  have rms: "(ttuple X u |` Y \<in> {ttuple Y u | u. Q u}) = Q u" for u
    by (rule restrict_mem_spec[OF YX]) (rule Q)
  show ?thesis
  proof (intro set_eqI iffI)
    fix w assume "w \<in> {w \<in> {ttuple X v | v. P v}. w |` Y \<notin> {ttuple Y u | u. Q u}}"
    then obtain v where v: "w = ttuple X v" "P v"
      and n: "w |` Y \<notin> {ttuple Y u | u. Q u}" by blast
    have "\<not> Q v" using n unfolding v(1) rms[of v] .
    then show "w \<in> {ttuple X v | v. P v \<and> \<not> Q v}" using v(1,2) by auto
  next
    fix w assume "w \<in> {ttuple X v | v. P v \<and> \<not> Q v}"
    then obtain v where v: "w = ttuple X v" "P v" "\<not> Q v" by auto
    have "w |` Y \<notin> {ttuple Y u | u. Q u}" using v(3) unfolding v(1) rms[of v] .
    then show "w \<in> {w \<in> {ttuple X v | v. P v}. w |` Y \<notin> {ttuple Y u | u. Q u}}"
      using v(1,2) by auto
  qed
qed

subsection \<open>The compiled streams, per formula\<close>

fun is_neg :: "Formula.formula \<Rightarrow> bool" where
  "is_neg (Formula.Neg \<phi>) = True"
| "is_neg _ = False"

fun un_neg :: "Formula.formula \<Rightarrow> Formula.formula" where
  "un_neg (Formula.Neg \<phi>) = \<phi>"
| "un_neg \<phi> = \<phi>"

lemma size_un_neg[termination_simp]: "size (un_neg \<phi>) \<le> size \<phi>"
  by (cases \<phi>) auto

lemma un_neg_fv: "Formula.fv (un_neg \<phi>) = Formula.fv \<phi>"
  by (cases \<phi>) auto

fun tsl :: "Formula.trace \<Rightarrow> Formula.formula \<Rightarrow> nat \<Rightarrow> trel" where
  "tsl \<sigma> (Formula.Pred p ts) i = t_pred ts (pstream \<sigma> p i)"
| "tsl \<sigma> (Formula.Eq t1 t2) i = t_eq t1 t2"
| "tsl \<sigma> (Formula.Neg \<phi>) i = (if tsl \<sigma> \<phi> i = {} then {Map.empty} else {})"
| "tsl \<sigma> (Formula.Or \<phi> \<psi>) i = tsl \<sigma> \<phi> i \<union> tsl \<sigma> \<psi> i"
| "tsl \<sigma> (Formula.And \<phi> \<psi>) i =
    (if is_neg \<psi> \<and> Formula.fv (un_neg \<psi>) \<noteq> {}
     then {w \<in> tsl \<sigma> \<phi> i. w |` Formula.fv (un_neg \<psi>) \<notin> tsl \<sigma> (un_neg \<psi>) i}
     else if is_neg \<phi> \<and> Formula.fv (un_neg \<phi>) \<noteq> {}
     then {w \<in> tsl \<sigma> \<psi> i. w |` Formula.fv (un_neg \<phi>) \<notin> tsl \<sigma> (un_neg \<phi>) i}
     else tjoin (tsl \<sigma> \<phi> i) (tsl \<sigma> \<psi> i))"
| "tsl \<sigma> (Formula.Exists \<phi>) i = (\<lambda>w x. w (Suc x)) ` tsl \<sigma> \<phi> i"
| "tsl \<sigma> (Formula.Prev I \<phi>) i =
    (case i of 0 \<Rightarrow> {} | Suc j \<Rightarrow> if mem (\<tau> \<sigma> (Suc j) - \<tau> \<sigma> j) I then tsl \<sigma> \<phi> j else {})"
| "tsl \<sigma> (Formula.Since \<phi> I \<psi>) i =
    (if is_neg \<phi> \<and> Formula.fv (un_neg \<phi>) \<noteq> {}
     then t_since_full True (Formula.fv (un_neg \<phi>)) I (\<tau> \<sigma>) (tsl \<sigma> (un_neg \<phi>)) (tsl \<sigma> \<psi>) i
     else t_since_full False (Formula.fv \<phi>) I (\<tau> \<sigma>) (tsl \<sigma> \<phi>) (tsl \<sigma> \<psi>) i)"
| "tsl \<sigma> _ i = {}"

subsection \<open>The compiler's safety check\<close>

fun tsafe :: "Formula.formula \<Rightarrow> bool" where
  "tsafe (Formula.Pred p ts) = (\<forall>t \<in> set ts. Formula.is_Var t \<or> Formula.is_Const t)"
| "tsafe (Formula.Eq t1 t2) = ((Formula.is_Var t1 \<or> Formula.is_Const t1) \<and>
     (Formula.is_Var t2 \<or> Formula.is_Const t2) \<and> (Formula.is_Const t1 \<or> Formula.is_Const t2))"
| "tsafe (Formula.Neg \<phi>) = (Formula.fv \<phi> = {} \<and> tsafe \<phi>)"
| "tsafe (Formula.Or \<phi> \<psi>) = (Formula.fv \<phi> = Formula.fv \<psi> \<and> tsafe \<phi> \<and> tsafe \<psi>)"
| "tsafe (Formula.And \<phi> \<psi>) =
    (if is_neg \<psi> \<and> Formula.fv (un_neg \<psi>) \<noteq> {}
     then Formula.fv (un_neg \<psi>) \<subseteq> Formula.fv \<phi> \<and> tsafe \<phi> \<and> tsafe (un_neg \<psi>)
     else if is_neg \<phi> \<and> Formula.fv (un_neg \<phi>) \<noteq> {}
     then Formula.fv (un_neg \<phi>) \<subseteq> Formula.fv \<psi> \<and> tsafe (un_neg \<phi>) \<and> tsafe \<psi>
     else tsafe \<phi> \<and> tsafe \<psi>)"
| "tsafe (Formula.Exists \<phi>) = tsafe \<phi>"
| "tsafe (Formula.Prev I \<phi>) = tsafe \<phi>"
| "tsafe (Formula.Since \<phi> I \<psi>) =
    (Formula.fv (un_neg \<phi>) \<subseteq> Formula.fv \<psi> \<and>
     (if is_neg \<phi> \<and> Formula.fv (un_neg \<phi>) \<noteq> {} then tsafe (un_neg \<phi>) else tsafe \<phi>) \<and>
     tsafe \<psi>)"
| "tsafe _ = False"

lemma exists_project:
  "(\<lambda>w x. w (Suc x)) ` {ttuple (Formula.fv \<phi>) v | v. Formula.sat \<sigma> Map.empty v i \<phi>}
   = {ttuple (Formula.fv (Formula.Exists \<phi>)) v | v. Formula.sat \<sigma> Map.empty v i (Formula.Exists \<phi>)}"
proof -
  have fvE: "Formula.fvi (Suc 0) \<phi> = {x. Suc x \<in> Formula.fv \<phi>}"
    by (auto simp: fvi_Suc)
  show ?thesis
  proof (intro set_eqI iffI)
    fix w' assume "w' \<in> (\<lambda>w x. w (Suc x)) ` {ttuple (Formula.fv \<phi>) v | v. Formula.sat \<sigma> Map.empty v i \<phi>}"
    then obtain v where v: "w' = (\<lambda>x. ttuple (Formula.fv \<phi>) v (Suc x))"
      and sat: "Formula.sat \<sigma> Map.empty v i \<phi>" by auto
    have dw: "dom w' = Formula.fv (Formula.Exists \<phi>)"
      by (auto simp: v fvE ttuple_def split: if_splits)
    obtain u where u: "w' = ttuple (Formula.fv (Formula.Exists \<phi>)) u"
      using ttuple_surj[OF dw] by auto
    have "Formula.sat \<sigma> Map.empty (v ! 0 # u) i \<phi>"
    proof (rule iffD1[OF Formula.sat_fv_cong sat, rule_format])
      fix x assume x: "x \<in> Formula.fv \<phi>"
      show "v ! x = (v ! 0 # u) ! x"
      proof (cases x)
        case (Suc y)
        then have yfv: "y \<in> Formula.fv (Formula.Exists \<phi>)" using x by (auto simp: fvE)
        then have "u ! y = v ! Suc y"
          using u v ttuple_apply[OF yfv, of u]
          by (auto simp: fun_eq_iff ttuple_def fvE split: if_splits)
        then show ?thesis using Suc by simp
      qed simp
    qed
    then have "Formula.sat \<sigma> Map.empty u i (Formula.Exists \<phi>)" by auto
    then show "w' \<in> {ttuple (Formula.fv (Formula.Exists \<phi>)) v | v. Formula.sat \<sigma> Map.empty v i (Formula.Exists \<phi>)}"
      using u by auto
  next
    fix w' assume "w' \<in> {ttuple (Formula.fv (Formula.Exists \<phi>)) v | v. Formula.sat \<sigma> Map.empty v i (Formula.Exists \<phi>)}"
    then obtain u z where u: "w' = ttuple (Formula.fv (Formula.Exists \<phi>)) u"
      and sat: "Formula.sat \<sigma> Map.empty (z # u) i \<phi>" by auto
    have "w' = (\<lambda>x. ttuple (Formula.fv \<phi>) (z # u) (Suc x))"
      by (auto simp: u fun_eq_iff ttuple_def fvE split: if_splits)
    then show "w' \<in> (\<lambda>w x. w (Suc x)) ` {ttuple (Formula.fv \<phi>) v | v. Formula.sat \<sigma> Map.empty v i \<phi>}"
      using sat by (auto intro!: image_eqI[of _ _ "ttuple (Formula.fv \<phi>) (z # u)"])
  qed
qed

subsection \<open>Correctness\<close>

theorem tsl_correct:
  "tsafe \<phi> \<Longrightarrow> tsl \<sigma> \<phi> i = {ttuple (Formula.fv \<phi>) v | v. Formula.sat \<sigma> Map.empty v i \<phi>}"
proof (induct "size \<phi>" arbitrary: \<phi> i rule: less_induct)
  case less
  note safe = less.prems
  show ?case
  proof (cases \<phi>)
    case (Pred p ts)
    note [simp] = Pred
    have FV: "Formula.fv \<phi> = (\<Union>t \<in> set ts. Formula.fv_trm t)" by (simp add: Pred)
    have shapes: "Formula.is_Var t \<or> Formula.is_Const t" if "t \<in> set ts" for t
      using safe that by (simp add: Pred)
    show ?thesis
    proof (intro set_eqI iffI)
      fix w assume "w \<in> tsl \<sigma> \<phi> i"
      then obtain "as" where dw: "dom w = Formula.fv \<phi>" and as: "as \<in> pstream \<sigma> p i" "tmatch ts as w"
        by (auto simp: t_pred_def FV)
      obtain v where v: "w = ttuple (Formula.fv \<phi>) v" using ttuple_surj[OF dw] by auto
      have "map (Formula.eval_trm v) ts = as"
      proof (intro nth_equalityI)
        show "length (map (Formula.eval_trm v) ts) = length as"
          using as(2) by (simp add: tmatch_def)
        fix k assume k: "k < length (map (Formula.eval_trm v) ts)"
        then have mem: "ts ! k \<in> set ts" by auto
        show "map (Formula.eval_trm v) ts ! k = as ! k"
        proof (cases "ts ! k")
          case (Var x)
          have "x \<in> Formula.fv_trm (ts ! k)" using Var by simp
          then have "x \<in> Formula.fv \<phi>" using mem by (auto simp: FV)
          then have "w x = Some (v ! x)" using v by (simp add: ttuple_apply)
          moreover have "w x = Some (as ! k)"
            using as(2) k Var by (auto simp: tmatch_def split: Formula.trm.splits)
          ultimately show ?thesis using Var k by simp
        next
          case (Const c)
          then show ?thesis using as(2) k by (auto simp: tmatch_def split: Formula.trm.splits)
        qed (use shapes[OF mem] in auto)
      qed
      then have "Formula.sat \<sigma> Map.empty v i \<phi>"
        using as(1) by (auto simp: pstream_def split: option.splits)
      then show "w \<in> {ttuple (Formula.fv \<phi>) v | v. Formula.sat \<sigma> Map.empty v i \<phi>}"
        using v by auto
    next
      fix w assume "w \<in> {ttuple (Formula.fv \<phi>) v | v. Formula.sat \<sigma> Map.empty v i \<phi>}"
      then obtain v where v: "w = ttuple (Formula.fv \<phi>) v"
        and sat: "Formula.sat \<sigma> Map.empty v i \<phi>" by auto
      have as: "(p, map (Formula.eval_trm v) ts) \<in> \<Gamma> \<sigma> i"
        using sat by (auto split: option.splits)
      have "tmatch ts (map (Formula.eval_trm v) ts) w"
        unfolding tmatch_def
      proof (intro conjI allI impI)
        fix k assume k: "k < length ts"
        then have mem: "ts ! k \<in> set ts" by auto
        show "case ts ! k of
            Formula.Var x \<Rightarrow> w x = Some (map (Formula.eval_trm v) ts ! k)
          | Formula.Const c \<Rightarrow> map (Formula.eval_trm v) ts ! k = c
          | _ \<Rightarrow> False"
        proof (cases "ts ! k")
          case (Var x)
          have "x \<in> Formula.fv_trm (ts ! k)" using Var by simp
          then have "x \<in> Formula.fv \<phi>" using mem by (auto simp: FV)
          then show ?thesis using Var v k by (simp add: ttuple_apply)
        next
          case (Const c)
          then show ?thesis using k by simp
        qed (use shapes[OF mem] in auto)
      qed simp
      then show "w \<in> tsl \<sigma> \<phi> i"
        using v as by (auto simp: t_pred_def pstream_def FV)
    qed
  next
    case (Eq t1 t2)
    have single: "{ttuple {x} v | v. v ! x = c} = {[x \<mapsto> c]}" for x c
    proof (intro set_eqI iffI)
      fix w assume "w \<in> {ttuple {x} v | v. v ! x = c}"
      then obtain v where "w = ttuple {x} v" "v ! x = c" by auto
      then show "w \<in> {[x \<mapsto> c]}"
        by (auto simp: ttuple_def fun_eq_iff)
    next
      fix w assume "w \<in> {[x \<mapsto> c]}"
      moreover have repl: "replicate (Suc x) c ! x = c"
        by (rule nth_replicate) simp
      moreover have "ttuple {x} (replicate (Suc x) c) = [x \<mapsto> c]"
        using repl by (auto simp: ttuple_def fun_eq_iff)
      ultimately show "w \<in> {ttuple {x} v | v. v ! x = c}"
        by (auto intro!: exI[of _ "replicate (Suc x) c"])
    qed
    consider (VC) x c where "t1 = Formula.Var x" "t2 = Formula.Const c"
      | (CV) c x where "t1 = Formula.Const c" "t2 = Formula.Var x"
      | (CC) c d where "t1 = Formula.Const c" "t2 = Formula.Const d"
      using safe unfolding Eq by (cases t1; cases t2) auto
    then show ?thesis
    proof cases
      case VC
      have "tsl \<sigma> \<phi> i = {[x \<mapsto> c]}" by (simp add: Eq VC t_eq_def)
      moreover have "{ttuple (Formula.fv \<phi>) v | v. Formula.sat \<sigma> Map.empty v i \<phi>}
          = {ttuple {x} v | v. v ! x = c}"
        by (simp add: Eq VC)
      ultimately show ?thesis by (simp add: single)
    next
      case CV
      have "tsl \<sigma> \<phi> i = {[x \<mapsto> c]}" by (simp add: Eq CV t_eq_def)
      moreover have "{ttuple (Formula.fv \<phi>) v | v. Formula.sat \<sigma> Map.empty v i \<phi>}
          = {ttuple {x} v | v. v ! x = c}"
        by (simp add: Eq CV eq_commute)
      ultimately show ?thesis by (simp add: single)
    next
      case CC
      show ?thesis
      proof (cases "c = d")
        case True
        have "{ttuple {} v | v. True} = {Map.empty}"
          by (auto intro: exI[of _ "[]"])
        then show ?thesis by (simp add: Eq CC True t_eq_def)
      next
        case False
        then show ?thesis by (simp add: Eq CC t_eq_def)
      qed
    qed
  next
    case (Neg \<phi>')
    have fv: "Formula.fv \<phi>' = {}" and s: "tsafe \<phi>'" using safe by (auto simp: Neg)
    have IH: "tsl \<sigma> \<phi>' i = {ttuple {} v | v. Formula.sat \<sigma> Map.empty v i \<phi>'}"
      using less.hyps[of \<phi>' i] s fv by (simp add: Neg)
    have congr: "Formula.sat \<sigma> Map.empty v i \<phi>' = Formula.sat \<sigma> Map.empty v' i \<phi>'" for v v'
      by (rule Formula.sat_fv_cong) (auto simp: fv)
    show ?thesis
    proof (cases "\<exists>v. Formula.sat \<sigma> Map.empty v i \<phi>'")
      case True
      then have ne: "tsl \<sigma> \<phi>' i \<noteq> {}" using IH by auto
      have "\<not> Formula.sat \<sigma> Map.empty v i \<phi>" for v
        using True congr by (auto simp: Neg)
      then show ?thesis using ne by (auto simp: Neg)
    next
      case False
      then have e: "tsl \<sigma> \<phi>' i = {}" using IH by auto
      have sat: "Formula.sat \<sigma> Map.empty v i \<phi>" for v
        using False by (auto simp: Neg)
      show ?thesis using e sat by (auto simp: Neg fv intro!: exI[of _ "[]"])
    qed
  next
    case (Or \<phi>1 \<psi>1)
    have fv: "Formula.fv \<phi>1 = Formula.fv \<psi>1" and s1: "tsafe \<phi>1" and s2: "tsafe \<psi>1"
      using safe by (auto simp: Or)
    have IH1: "tsl \<sigma> \<phi>1 i = {ttuple (Formula.fv \<phi>1) v | v. Formula.sat \<sigma> Map.empty v i \<phi>1}"
      using less.hyps[of \<phi>1 i] s1 by (simp add: Or)
    have IH2: "tsl \<sigma> \<psi>1 i = {ttuple (Formula.fv \<psi>1) v | v. Formula.sat \<sigma> Map.empty v i \<psi>1}"
      using less.hyps[of \<psi>1 i] s2 by (simp add: Or)
    show ?thesis using fv by (auto simp: Or IH1 IH2)
  next
    case (And \<phi>1 \<psi>1)
    show ?thesis
    proof (cases "is_neg \<psi>1 \<and> Formula.fv (un_neg \<psi>1) \<noteq> {}")
      case True
      then obtain \<psi>' where n: "\<psi>1 = Formula.Neg \<psi>'" by (cases \<psi>1) auto
      have sub: "Formula.fv \<psi>' \<subseteq> Formula.fv \<phi>1" and s1: "tsafe \<phi>1" and s2: "tsafe \<psi>'"
        using safe True by (auto simp: And n split: if_splits)
      have IH1: "tsl \<sigma> \<phi>1 i = {ttuple (Formula.fv \<phi>1) v | v. Formula.sat \<sigma> Map.empty v i \<phi>1}"
        using less.hyps[of \<phi>1 i] s1 by (simp add: And)
      have IH2: "tsl \<sigma> \<psi>' i = {ttuple (Formula.fv \<psi>') v | v. Formula.sat \<sigma> Map.empty v i \<psi>'}"
        using less.hyps[of \<psi>' i] s2 by (simp add: And n)
      have fvA: "Formula.fv \<phi> = Formula.fv \<phi>1" using sub by (auto simp: And n)
      have "tsl \<sigma> \<phi> i = {w \<in> tsl \<sigma> \<phi>1 i. w |` Formula.fv \<psi>' \<notin> tsl \<sigma> \<psi>' i}"
        using True by (simp add: And n)
      also have "\<dots> = {ttuple (Formula.fv \<phi>1) v | v.
          Formula.sat \<sigma> Map.empty v i \<phi>1 \<and> \<not> Formula.sat \<sigma> Map.empty v i \<psi>'}"
        unfolding IH1 IH2 by (rule antijoin_spec[OF sub]) (rule Formula.sat_fv_cong)
      also have "\<dots> = {ttuple (Formula.fv \<phi>) v | v. Formula.sat \<sigma> Map.empty v i \<phi>}"
        by (auto simp: And n Un_absorb2[OF sub])
      finally show ?thesis .
    next
      case notR: False
      show ?thesis
      proof (cases "is_neg \<phi>1 \<and> Formula.fv (un_neg \<phi>1) \<noteq> {}")
        case True
        then obtain \<phi>' where n: "\<phi>1 = Formula.Neg \<phi>'" by (cases \<phi>1) auto
        have sub: "Formula.fv \<phi>' \<subseteq> Formula.fv \<psi>1" and s1: "tsafe \<phi>'" and s2: "tsafe \<psi>1"
          using safe notR True by (auto simp: And n split: if_splits)
        have IH1: "tsl \<sigma> \<psi>1 i = {ttuple (Formula.fv \<psi>1) v | v. Formula.sat \<sigma> Map.empty v i \<psi>1}"
          using less.hyps[of \<psi>1 i] s2 by (simp add: And)
        have IH2: "tsl \<sigma> \<phi>' i = {ttuple (Formula.fv \<phi>') v | v. Formula.sat \<sigma> Map.empty v i \<phi>'}"
          using less.hyps[of \<phi>' i] s1 by (simp add: And n)
        have fvA: "Formula.fv \<phi> = Formula.fv \<psi>1" using sub by (auto simp: And n)
        have "tsl \<sigma> \<phi> i = {w \<in> tsl \<sigma> \<psi>1 i. w |` Formula.fv \<phi>' \<notin> tsl \<sigma> \<phi>' i}"
          using notR True by (auto simp: And n)
        also have "\<dots> = {ttuple (Formula.fv \<psi>1) v | v.
            Formula.sat \<sigma> Map.empty v i \<psi>1 \<and> \<not> Formula.sat \<sigma> Map.empty v i \<phi>'}"
          unfolding IH1 IH2 by (rule antijoin_spec[OF sub]) (rule Formula.sat_fv_cong)
        also have "\<dots> = {ttuple (Formula.fv \<phi>) v | v. Formula.sat \<sigma> Map.empty v i \<phi>}"
          by (auto simp: And n Un_absorb1[OF sub] conj_commute)
        finally show ?thesis .
      next
        case notL: False
        have s1: "tsafe \<phi>1" and s2: "tsafe \<psi>1"
          using safe notR notL by (auto simp: And split: if_splits)
        have IH1: "tsl \<sigma> \<phi>1 i = {ttuple (Formula.fv \<phi>1) v | v. Formula.sat \<sigma> Map.empty v i \<phi>1}"
          using less.hyps[of \<phi>1 i] s1 by (simp add: And)
        have IH2: "tsl \<sigma> \<psi>1 i = {ttuple (Formula.fv \<psi>1) v | v. Formula.sat \<sigma> Map.empty v i \<psi>1}"
          using less.hyps[of \<psi>1 i] s2 by (simp add: And)
        have "tsl \<sigma> \<phi> i = tjoin (tsl \<sigma> \<phi>1 i) (tsl \<sigma> \<psi>1 i)"
          using notR notL by (auto simp: And)
        also have "\<dots> = {ttuple (Formula.fv \<phi>1 \<union> Formula.fv \<psi>1) v | v.
            Formula.sat \<sigma> Map.empty v i \<phi>1 \<and> Formula.sat \<sigma> Map.empty v i \<psi>1}"
          unfolding IH1 IH2
          by (rule tjoin_spec[OF finite_fvi finite_fvi]; rule Formula.sat_fv_cong)
        also have "\<dots> = {ttuple (Formula.fv \<phi>) v | v. Formula.sat \<sigma> Map.empty v i \<phi>}"
          by (auto simp: And)
        finally show ?thesis .
      qed
    qed
  next
    case (Exists \<phi>')
    have s: "tsafe \<phi>'" using safe by (simp add: Exists)
    have IH: "tsl \<sigma> \<phi>' i = {ttuple (Formula.fv \<phi>') v | v. Formula.sat \<sigma> Map.empty v i \<phi>'}"
      using less.hyps[of \<phi>' i] s by (simp add: Exists)
    show ?thesis by (simp add: Exists IH exists_project)
  next
    case (Prev I' \<phi>')
    have s: "tsafe \<phi>'" using safe by (simp add: Prev)
    show ?thesis
    proof (cases i)
      case 0
      then show ?thesis by (auto simp: Prev)
    next
      case (Suc j)
      have IH: "tsl \<sigma> \<phi>' j = {ttuple (Formula.fv \<phi>') v | v. Formula.sat \<sigma> Map.empty v j \<phi>'}"
        using less.hyps[of \<phi>' j] s by (simp add: Prev)
      show ?thesis using Suc IH by (auto simp: Prev)
    qed
  next
    case (Since \<phi>1 I' \<psi>1)
    have ts_mono: "\<And>j k. j \<le> k \<Longrightarrow> \<tau> \<sigma> j \<le> \<tau> \<sigma> k" by simp
    show ?thesis
    proof (cases "is_neg \<phi>1 \<and> Formula.fv (un_neg \<phi>1) \<noteq> {}")
      case True
      then obtain \<phi>' where n: "\<phi>1 = Formula.Neg \<phi>'" by (cases \<phi>1) auto
      have sub: "Formula.fv \<phi>' \<subseteq> Formula.fv \<psi>1" and s1: "tsafe \<phi>'" and s2: "tsafe \<psi>1"
        using safe True by (auto simp: Since n split: if_splits)
      have IH1: "\<And>j. tsl \<sigma> \<phi>' j = {ttuple (Formula.fv \<phi>') v | v. Formula.sat \<sigma> Map.empty v j \<phi>'}"
        using less.hyps[of \<phi>'] s1 by (simp add: Since n)
      have IH2: "\<And>j. tsl \<sigma> \<psi>1 j = {ttuple (Formula.fv \<psi>1) v | v. Formula.sat \<sigma> Map.empty v j \<psi>1}"
        using less.hyps[of \<psi>1] s2 by (simp add: Since)
      have fvS: "Formula.fv \<phi> = Formula.fv \<psi>1" using sub by (auto simp: Since n)
      have rms: "(ttuple (Formula.fv \<psi>1) v |` Formula.fv \<phi>'
          \<in> {ttuple (Formula.fv \<phi>') u | u. Formula.sat \<sigma> Map.empty u k \<phi>'})
        = Formula.sat \<sigma> Map.empty v k \<phi>'" for v k
        by (rule restrict_mem_spec[OF sub]) (rule Formula.sat_fv_cong)
      have unf: "tsl \<sigma> \<phi> i = t_since_full True (Formula.fv \<phi>') I' (\<tau> \<sigma>) (tsl \<sigma> \<phi>') (tsl \<sigma> \<psi>1) i"
        using True by (simp add: Since n)
      show ?thesis
      proof (intro set_eqI iffI)
        fix w assume "w \<in> tsl \<sigma> \<phi> i"
        then obtain j where j: "j \<le> i" "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I'" "w \<in> tsl \<sigma> \<psi>1 j"
          "\<forall>k \<in> {j <.. i}. w |` Formula.fv \<phi>' \<notin> tsl \<sigma> \<phi>' k"
          unfolding unf by (auto simp: t_since_full_iff[OF ts_mono])
        from j(3) IH2 obtain v where v: "w = ttuple (Formula.fv \<psi>1) v"
          and satb: "Formula.sat \<sigma> Map.empty v j \<psi>1" by auto
        have mem_iff: "(w |` Formula.fv \<phi>' \<in> tsl \<sigma> \<phi>' k) = Formula.sat \<sigma> Map.empty v k \<phi>'" for k
          unfolding v IH1 by (rule rms)
        have cont: "\<not> Formula.sat \<sigma> Map.empty v k \<phi>'" if "k \<in> {j <.. i}" for k
          using j(4) that by (auto simp: mem_iff)
        have "Formula.sat \<sigma> Map.empty v i \<phi>"
          using j(1,2) satb cont by (auto simp: Since n)
        then show "w \<in> {ttuple (Formula.fv \<phi>) v | v. Formula.sat \<sigma> Map.empty v i \<phi>}"
          using v fvS by auto
      next
        fix w assume "w \<in> {ttuple (Formula.fv \<phi>) v | v. Formula.sat \<sigma> Map.empty v i \<phi>}"
        then obtain v where v: "w = ttuple (Formula.fv \<psi>1) v"
          and sat: "Formula.sat \<sigma> Map.empty v i \<phi>" by (auto simp: fvS)
        from sat obtain j where j: "j \<le> i" "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I'"
          "Formula.sat \<sigma> Map.empty v j \<psi>1"
          "\<forall>k \<in> {j <.. i}. \<not> Formula.sat \<sigma> Map.empty v k \<phi>'"
          by (auto simp: Since n)
        have inb: "w \<in> tsl \<sigma> \<psi>1 j" using IH2 v j(3) by auto
        have mem_iff: "(w |` Formula.fv \<phi>' \<in> tsl \<sigma> \<phi>' k) = Formula.sat \<sigma> Map.empty v k \<phi>'" for k
          unfolding v IH1 by (rule rms)
        have cont: "w |` Formula.fv \<phi>' \<notin> tsl \<sigma> \<phi>' k" if "k \<in> {j <.. i}" for k
          using j(4) that by (auto simp: mem_iff)
        show "w \<in> tsl \<sigma> \<phi> i"
          unfolding unf
          using j(1,2) inb cont
          by (auto simp: t_since_full_iff[OF ts_mono] intro!: exI[of _ j])
      qed
    next
      case False
      have sub: "Formula.fv \<phi>1 \<subseteq> Formula.fv \<psi>1" and s1: "tsafe \<phi>1" and s2: "tsafe \<psi>1"
        using safe False by (auto simp: Since un_neg_fv split: if_splits)
      have IH1: "\<And>j. tsl \<sigma> \<phi>1 j = {ttuple (Formula.fv \<phi>1) v | v. Formula.sat \<sigma> Map.empty v j \<phi>1}"
        using less.hyps[of \<phi>1] s1 by (simp add: Since)
      have IH2: "\<And>j. tsl \<sigma> \<psi>1 j = {ttuple (Formula.fv \<psi>1) v | v. Formula.sat \<sigma> Map.empty v j \<psi>1}"
        using less.hyps[of \<psi>1] s2 by (simp add: Since)
      have fvS: "Formula.fv \<phi> = Formula.fv \<psi>1" using sub by (auto simp: Since)
      have rms: "(ttuple (Formula.fv \<psi>1) v |` Formula.fv \<phi>1
          \<in> {ttuple (Formula.fv \<phi>1) u | u. Formula.sat \<sigma> Map.empty u k \<phi>1})
        = Formula.sat \<sigma> Map.empty v k \<phi>1" for v k
        by (rule restrict_mem_spec[OF sub]) (rule Formula.sat_fv_cong)
      have unf: "tsl \<sigma> \<phi> i = t_since_full False (Formula.fv \<phi>1) I' (\<tau> \<sigma>) (tsl \<sigma> \<phi>1) (tsl \<sigma> \<psi>1) i"
        using False by (auto simp: Since)
      show ?thesis
      proof (intro set_eqI iffI)
        fix w assume "w \<in> tsl \<sigma> \<phi> i"
        then obtain j where j: "j \<le> i" "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I'" "w \<in> tsl \<sigma> \<psi>1 j"
          "\<forall>k \<in> {j <.. i}. w |` Formula.fv \<phi>1 \<in> tsl \<sigma> \<phi>1 k"
          unfolding unf by (auto simp: t_since_full_iff[OF ts_mono])
        from j(3) IH2 obtain v where v: "w = ttuple (Formula.fv \<psi>1) v"
          and satb: "Formula.sat \<sigma> Map.empty v j \<psi>1" by auto
        have mem_iff: "(w |` Formula.fv \<phi>1 \<in> tsl \<sigma> \<phi>1 k) = Formula.sat \<sigma> Map.empty v k \<phi>1" for k
          unfolding v IH1 by (rule rms)
        have cont: "Formula.sat \<sigma> Map.empty v k \<phi>1" if "k \<in> {j <.. i}" for k
          using j(4) that by (auto simp: mem_iff)
        have "Formula.sat \<sigma> Map.empty v i \<phi>"
          using j(1,2) satb cont by (auto simp: Since)
        then show "w \<in> {ttuple (Formula.fv \<phi>) v | v. Formula.sat \<sigma> Map.empty v i \<phi>}"
          using v fvS by auto
      next
        fix w assume "w \<in> {ttuple (Formula.fv \<phi>) v | v. Formula.sat \<sigma> Map.empty v i \<phi>}"
        then obtain v where v: "w = ttuple (Formula.fv \<psi>1) v"
          and sat: "Formula.sat \<sigma> Map.empty v i \<phi>" by (auto simp: fvS)
        from sat obtain j where j: "j \<le> i" "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I'"
          "Formula.sat \<sigma> Map.empty v j \<psi>1"
          "\<forall>k \<in> {j <.. i}. Formula.sat \<sigma> Map.empty v k \<phi>1"
          by (auto simp: Since)
        have inb: "w \<in> tsl \<sigma> \<psi>1 j" using IH2 v j(3) by auto
        have mem_iff: "(w |` Formula.fv \<phi>1 \<in> tsl \<sigma> \<phi>1 k) = Formula.sat \<sigma> Map.empty v k \<phi>1" for k
          unfolding v IH1 by (rule rms)
        have cont: "w |` Formula.fv \<phi>1 \<in> tsl \<sigma> \<phi>1 k" if "k \<in> {j <.. i}" for k
          using j(4) that by (auto simp: mem_iff)
        show "w \<in> tsl \<sigma> \<phi> i"
          unfolding unf
          using j(1,2) inb cont
          by (auto simp: t_since_full_iff[OF ts_mono] intro!: exI[of _ j])
      qed
    qed
  qed (use safe in auto)
qed

subsection \<open>The verdict stream\<close>

text \<open>
  The generated specification closes the root relation existentially and outputs, per
  time-point, whether it is non-empty (out mf_v).
\<close>

definition t_verdict :: "Formula.trace \<Rightarrow> Formula.formula \<Rightarrow> nat \<Rightarrow> bool" where
  "t_verdict \<sigma> \<phi> i \<longleftrightarrow> tsl \<sigma> \<phi> i \<noteq> {}"

theorem verdict_correct:
  assumes "tsafe \<phi>"
  shows "t_verdict \<sigma> \<phi> i \<longleftrightarrow> (\<exists>v. Formula.sat \<sigma> Map.empty v i \<phi>)"
  by (auto simp: t_verdict_def tsl_correct[OF assms])


section \<open>Phase 2: bounded-future operators at the root\<close>

text \<open>
  The compiler's phase 2 places one bounded-future operator at the root of the
  policy, optionally below existential quantifiers, over past-only (phase-0/1)
  operands: compile_next_root, compile_eventually_root and compile_until_root.
  The verdict for time-point k becomes known only at the later time-point that
  closes k's window; it is emitted there, tagged with k, on the late-output stream
  (elements [k] + tuple, re-keyed downstream by the OooVerdicts wrapper).  We model
  an emitted set as a set of pairs of tag and tuple, and each state machine as a
  primitive recursion over time-points, exactly as in phase 1.

  The end-of-trace flush (mf_eof, mf_fr_flush) and the gate on upper-unbounded NEXT
  (_empty_on_empty_db) compensate for finite traces; the traces of the AFP
  formalization are infinite, every bounded window eventually closes, and neither
  mechanism has a counterpart here.  The theorems below show that each time-point's
  verdict relation is emitted exactly once, at its decision point.
\<close>

subsection \<open>Window closing\<close>

text \<open>
  An anchor at time-point k stays pending while the current timestamp can still fall
  inside k's window; it is closed, and its verdict emitted, at the first time-point
  whose timestamp lies past the window (_closed_cond).
\<close>

definition t_fclose :: "\<I> \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "t_fclose I ts k j \<longleftrightarrow> k \<le> j \<and> \<not> t_within I (ts j) (ts k) \<and>
     (\<forall>m \<in> {k ..< j}. t_within I (ts m) (ts k))"

lemma t_within_triv[simp]: "n \<le> t \<Longrightarrow> t_within I n t"
  by (simp add: t_within_def zero_enat_def[symmetric])

lemma t_within_antimono: "n \<le> n' \<Longrightarrow> t_within I n' t \<Longrightarrow> t_within I n t"
  unfolding t_within_def by (meson diff_le_mono enat_ord_simps(1) order_trans)

lemma mem_t_within: "mem (n - t) I \<Longrightarrow> t_within I n t"
  by (auto simp: t_within_def)

lemma t_fclose_unique:
  assumes "t_fclose I ts k j" "t_fclose I ts k j'"
  shows "j = j'"
proof -
  have *: False if a: "t_fclose I ts k j1" "t_fclose I ts k j2" "j1 < j2" for j1 j2
  proof -
    have "j1 \<in> {k ..< j2}" using a unfolding t_fclose_def by auto
    then have "t_within I (ts j1) (ts k)" using a(2) unfolding t_fclose_def by blast
    then show False using a(1) unfolding t_fclose_def by blast
  qed
  show ?thesis
  proof (cases j j' rule: linorder_cases)
    case less
    then show ?thesis using *[OF assms less] by blast
  next
    case equal
    then show ?thesis .
  next
    case greater
    then show ?thesis using *[OF assms(2) assms(1) greater] by blast
  qed
qed

lemma t_fclose_ex:
  assumes "right I \<noteq> \<infinity>"
  shows "\<exists>j. t_fclose I (\<tau> \<sigma>) k j"
proof -
  obtain B where B: "right I = enat B" using assms by (cases "right I") auto
  obtain j where j: "k \<le> j" "\<tau> \<sigma> k + B + 1 \<le> \<tau> \<sigma> j"
    using ex_le_\<tau>[of k "\<tau> \<sigma> k + B + 1" \<sigma>] by auto
  have nw: "\<not> t_within I (\<tau> \<sigma> j) (\<tau> \<sigma> k)"
    using j(2) by (simp add: t_within_def B)
  define j0 where "j0 = (LEAST j. \<not> t_within I (\<tau> \<sigma> j) (\<tau> \<sigma> k))"
  have nw0: "\<not> t_within I (\<tau> \<sigma> j0) (\<tau> \<sigma> k)"
    using nw unfolding j0_def by (rule LeastI)
  have all: "t_within I (\<tau> \<sigma> m) (\<tau> \<sigma> k)" if "m < j0" for m
    using not_less_Least[OF that[unfolded j0_def]] by simp
  have "k \<le> j0"
  proof (rule ccontr)
    assume "\<not> k \<le> j0"
    then have "\<tau> \<sigma> j0 \<le> \<tau> \<sigma> k" by simp
    then show False using nw0 by simp
  qed
  then show ?thesis using nw0 all by (auto simp: t_fclose_def intro!: exI[of _ j0])
qed

lemma t_fclose_LEAST:
  assumes "t_fclose I (\<tau> \<sigma>) k j"
  shows "(LEAST j. \<not> t_within I (\<tau> \<sigma> j) (\<tau> \<sigma> k)) = j"
proof (rule Least_equality)
  show "\<not> t_within I (\<tau> \<sigma> j) (\<tau> \<sigma> k)" using assms by (simp add: t_fclose_def)
next
  fix y assume y: "\<not> t_within I (\<tau> \<sigma> y) (\<tau> \<sigma> k)"
  show "j \<le> y"
  proof (rule ccontr)
    assume "\<not> j \<le> y"
    then have yj: "y < j" by simp
    have "t_within I (\<tau> \<sigma> y) (\<tau> \<sigma> k)"
    proof (cases "k \<le> y")
      case True
      then have "y \<in> {k ..< j}" using yj by simp
      then show ?thesis using assms unfolding t_fclose_def by blast
    next
      case False
      then have "\<tau> \<sigma> y \<le> \<tau> \<sigma> k" by simp
      then show ?thesis by simp
    qed
    with y show False by simp
  qed
qed

subsection \<open>The three root machines\<close>

text \<open>
  compile_next_root: the verdict for k is emitted at k + 1, guarded by the window
  check on the two adjacent timestamps.
\<close>

definition t_next_root :: "\<I> \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> trel) \<Rightarrow> nat \<Rightarrow> (nat \<times> tuple) set" where
  "t_next_root I ts phi j = (case j of 0 \<Rightarrow> {}
     | Suc i \<Rightarrow> if mem (ts (Suc i) - ts i) I then Pair i ` phi (Suc i) else {})"

text \<open>
  compile_eventually_root: the state consists of the pending anchors (we store the
  anchor time-point; the register stores its timestamp, which ts recovers) and the
  accumulated hits of the still-pending anchors; the step also produces the emitted
  set, the hits of the anchors whose window closes at this time-point.
\<close>

definition t_ev_step :: "\<I> \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> trel) \<Rightarrow> nat \<Rightarrow>
    nat set \<times> (nat \<times> tuple) set \<Rightarrow> (nat set \<times> (nat \<times> tuple) set) \<times> (nat \<times> tuple) set" where
  "t_ev_step I ts phi j PH =
    (let pp = insert j (fst PH);
         h1 = snd PH \<union> {(k, w) | k w. k \<in> pp \<and> mem (ts j - ts k) I \<and> w \<in> phi j};
         cl = {k \<in> pp. \<not> t_within I (ts j) (ts k)}
     in ((pp - cl, {kw \<in> h1. fst kw \<notin> cl}), {kw \<in> h1. fst kw \<in> cl}))"

fun t_ev_st :: "\<I> \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> trel) \<Rightarrow> nat \<Rightarrow>
    (nat set \<times> (nat \<times> tuple) set) \<times> (nat \<times> tuple) set" where
  "t_ev_st I ts phi 0 = t_ev_step I ts phi 0 ({}, {})"
| "t_ev_st I ts phi (Suc j) = t_ev_step I ts phi (Suc j) (fst (t_ev_st I ts phi j))"

definition t_ev_root :: "\<I> \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> trel) \<Rightarrow> nat \<Rightarrow> (nat \<times> tuple) set" where
  "t_ev_root I ts phi j = snd (t_ev_st I ts phi j)"

text \<open>
  compile_until_root: the additional alive register A holds, for a positive
  left-hand side, the pairs (k, u) with u in alpha at every time-point in [k, j]
  and, for a negated one, the killed pairs (k, u) with u in gamma at some
  time-point in [k, j].  A hit at j for an anchor k < j consults the register of
  step j - 1, i.e., alpha over [k, j) exactly; k = j is vacuous.
\<close>

definition t_ut_step :: "bool \<Rightarrow> nat set \<Rightarrow> \<I> \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> trel) \<Rightarrow> (nat \<Rightarrow> trel) \<Rightarrow>
    nat \<Rightarrow> nat set \<times> (nat \<times> tuple) set \<times> (nat \<times> tuple) set \<Rightarrow>
    (nat set \<times> (nat \<times> tuple) set \<times> (nat \<times> tuple) set) \<times> (nat \<times> tuple) set" where
  "t_ut_step neg X I ts a b j PAH =
    (let pp = insert j (fst PAH); A = fst (snd PAH);
         h1 = snd (snd PAH) \<union> {(k, w) | k w. k \<in> pp \<and> mem (ts j - ts k) I \<and> w \<in> b j \<and>
                 (k = j \<or> ((k, w |` X) \<in> A) \<noteq> neg)};
         A1 = (if neg then A \<union> {(k, u) | k u. k \<in> pp \<and> u \<in> a j}
               else {ku \<in> A. snd ku \<in> a j} \<union> Pair j ` a j);
         cl = {k \<in> pp. \<not> t_within I (ts j) (ts k)}
     in ((pp - cl, {ku \<in> A1. fst ku \<notin> cl}, {kw \<in> h1. fst kw \<notin> cl}), {kw \<in> h1. fst kw \<in> cl}))"

fun t_ut_st :: "bool \<Rightarrow> nat set \<Rightarrow> \<I> \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> trel) \<Rightarrow> (nat \<Rightarrow> trel) \<Rightarrow> nat \<Rightarrow>
    (nat set \<times> (nat \<times> tuple) set \<times> (nat \<times> tuple) set) \<times> (nat \<times> tuple) set" where
  "t_ut_st neg X I ts a b 0 = t_ut_step neg X I ts a b 0 ({}, {}, {})"
| "t_ut_st neg X I ts a b (Suc j) = t_ut_step neg X I ts a b (Suc j) (fst (t_ut_st neg X I ts a b j))"

definition t_ut_root :: "bool \<Rightarrow> nat set \<Rightarrow> \<I> \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> trel) \<Rightarrow> (nat \<Rightarrow> trel) \<Rightarrow>
    nat \<Rightarrow> (nat \<times> tuple) set" where
  "t_ut_root neg X I ts a b j = snd (t_ut_st neg X I ts a b j)"

subsection \<open>Correctness of the root machines\<close>

text \<open>
  The alive register's content, as a predicate: for a positive left-hand side u must
  be in alpha at every time-point of [k, j], for a negated one at some time-point
  (a killed tuple).
\<close>

definition t_areg :: "bool \<Rightarrow> (nat \<Rightarrow> trel) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> tuple \<Rightarrow> bool" where
  "t_areg ng aa k j u \<longleftrightarrow> (if ng then \<exists>m \<in> {k..j}. u \<in> aa m else \<forall>m \<in> {k..j}. u \<in> aa m)"

lemma t_areg_self[simp]: "t_areg ng aa j j u \<longleftrightarrow> u \<in> aa j"
  by (auto simp: t_areg_def)

lemma t_areg_Suc: "k \<le> j \<Longrightarrow> t_areg ng aa k (Suc j) u \<longleftrightarrow>
    (if ng then t_areg ng aa k j u \<or> u \<in> aa (Suc j) else t_areg ng aa k j u \<and> u \<in> aa (Suc j))"
  unfolding t_areg_def by (auto simp: atLeastAtMostSuc_conv)

context
  fixes I :: \<I> and ts :: "nat \<Rightarrow> nat"
  assumes ts_mono: "\<And>j k. j \<le> k \<Longrightarrow> ts j \<le> ts k"
begin

private lemma within_Suc: "t_within I (ts (Suc j)) (ts k) \<Longrightarrow> t_within I (ts j) (ts k)"
  by (meson t_within_antimono ts_mono le_SucI le_refl)

private lemma mem_le_close:
  assumes "t_fclose I ts k j" "mem (ts m - ts k) I"
  shows "m \<le> j"
proof (rule ccontr)
  assume "\<not> m \<le> j"
  then have "ts j \<le> ts m" by (intro ts_mono) simp
  then have "t_within I (ts j) (ts k)"
    using mem_t_within[OF assms(2)] by (rule t_within_antimono)
  then show False using assms(1) by (simp add: t_fclose_def)
qed

private lemma fclose_Suc:
  "t_fclose I ts k (Suc j) \<longleftrightarrow> k \<le> j \<and> t_within I (ts j) (ts k) \<and> \<not> t_within I (ts (Suc j)) (ts k)"
proof
  assume L: "t_fclose I ts k (Suc j)"
  have ne: "k \<noteq> Suc j" using L unfolding t_fclose_def by auto
  then have kj: "k \<le> j" using L unfolding t_fclose_def by auto
  have "j \<in> {k ..< Suc j}" using kj by simp
  then have "t_within I (ts j) (ts k)" using L unfolding t_fclose_def by blast
  then show "k \<le> j \<and> t_within I (ts j) (ts k) \<and> \<not> t_within I (ts (Suc j)) (ts k)"
    using kj L unfolding t_fclose_def by auto
next
  assume R: "k \<le> j \<and> t_within I (ts j) (ts k) \<and> \<not> t_within I (ts (Suc j)) (ts k)"
  have "t_within I (ts m) (ts k)" if "m \<in> {k ..< Suc j}" for m
  proof -
    have "ts m \<le> ts j" using that by (intro ts_mono) simp
    then show ?thesis using R by (blast intro: t_within_antimono)
  qed
  then show "t_fclose I ts k (Suc j)" using R by (auto simp: t_fclose_def)
qed

private lemma fclose_0: "\<not> t_fclose I ts k 0"
proof
  assume "t_fclose I ts k 0"
  then have "k = 0" "\<not> t_within I (ts 0) (ts k)" by (auto simp: t_fclose_def)
  then show False by simp
qed

subsubsection \<open>The EVENTUALLY machine\<close>

private lemma ev_pend:
  "fst (fst (t_ev_st I ts phi j)) = {k. k \<le> j \<and> t_within I (ts j) (ts k)}"
proof (induct j)
  case 0
  show ?case by (auto simp: t_ev_step_def Let_def)
next
  case (Suc j)
  show ?case
    by (auto simp: t_ev_step_def Let_def Suc le_Suc_eq dest: within_Suc)
qed

private lemma ev_hits:
  "snd (fst (t_ev_st I ts phi j)) = {(k, w) | k w. k \<le> j \<and> t_within I (ts j) (ts k) \<and>
     (\<exists>m \<in> {k..j}. mem (ts m - ts k) I \<and> w \<in> phi m)}"
proof (induct j)
  case 0
  show ?case by (auto simp: t_ev_step_def Let_def)
next
  case (Suc j)
  show ?case
    by (auto simp: t_ev_step_def Let_def Suc ev_pend le_Suc_eq dest: within_Suc)
qed

lemma t_ev_root_iff:
  "(k, w) \<in> t_ev_root I ts phi j \<longleftrightarrow>
     t_fclose I ts k j \<and> (\<exists>m \<ge> k. mem (ts m - ts k) I \<and> w \<in> phi m)"
proof (cases j)
  case 0
  then show ?thesis
    using fclose_0 by (auto simp: t_ev_root_def t_ev_step_def Let_def t_within_def)
next
  case (Suc i)
  have B: "(k, w) \<in> t_ev_root I ts phi (Suc i) \<longleftrightarrow>
     t_fclose I ts k (Suc i) \<and> (\<exists>m \<in> {k..Suc i}. mem (ts m - ts k) I \<and> w \<in> phi m)"
    unfolding t_ev_root_def t_ev_st.simps t_ev_step_def Let_def snd_conv
    unfolding ev_pend ev_hits
    by (auto simp: fclose_Suc le_Suc_eq dest: within_Suc)
  show ?thesis
    unfolding Suc B using mem_le_close by (auto simp: atLeastAtMost_iff)
qed

subsubsection \<open>The UNTIL machine\<close>

private lemma ut_pend:
  "fst (fst (t_ut_st neg X I ts a b j)) = {k. k \<le> j \<and> t_within I (ts j) (ts k)}"
proof (induct j)
  case 0
  show ?case by (auto simp: t_ut_step_def Let_def)
next
  case (Suc j)
  show ?case
    by (auto simp: t_ut_step_def Let_def Suc le_Suc_eq dest: within_Suc)
qed

private lemma ut_alive:
  "fst (snd (fst (t_ut_st neg X I ts a b j))) =
     {(k, u) | k u. k \<le> j \<and> t_within I (ts j) (ts k) \<and> t_areg neg a k j u}"
proof (induct j)
  case 0
  show ?case by (auto simp: t_ut_step_def Let_def t_areg_def)
next
  case (Suc j)
  show ?case
    by (auto simp: t_ut_step_def Let_def Suc ut_pend t_areg_Suc le_Suc_eq
        split: if_splits intro: within_Suc)
qed

private lemma check_iff:
  assumes "k \<le> j" and "t_within I (ts (Suc j)) (ts k)"
  shows "(((k, u) \<in> {(k', u') | k' u'. k' \<le> j \<and> t_within I (ts j) (ts k') \<and> t_areg neg a k' j u'}) \<noteq> neg)
    \<longleftrightarrow> (\<forall>l \<in> {k ..< Suc j}. (u \<in> a l) \<noteq> neg)"
proof -
  have w: "t_within I (ts j) (ts k)" using assms(2) by (rule within_Suc)
  show ?thesis using assms(1) w unfolding t_areg_def
    by (cases neg) (auto simp: atLeastLessThanSuc_atLeastAtMost)
qed

private lemma ut_hits:
  "snd (snd (fst (t_ut_st neg X I ts a b j))) =
     {(k, w) | k w. k \<le> j \<and> t_within I (ts j) (ts k) \<and>
        (\<exists>m \<in> {k..j}. mem (ts m - ts k) I \<and> w \<in> b m \<and>
           (\<forall>l \<in> {k ..< m}. ((w |` X) \<in> a l) \<noteq> neg))}"
proof (induct j)
  case 0
  show ?case by (auto simp: t_ut_step_def Let_def)
next
  case (Suc j)
  show ?case
    unfolding t_ut_st.simps t_ut_step_def Let_def snd_conv fst_conv
    unfolding Suc ut_pend ut_alive
    by (auto simp: le_Suc_eq check_iff t_areg_def atLeastLessThanSuc_atLeastAtMost
        intro: within_Suc dest: within_Suc)
      (meson atLeastAtMost_iff)+
qed

lemma t_ut_root_iff:
  "(k, w) \<in> t_ut_root neg X I ts a b j \<longleftrightarrow>
     t_fclose I ts k j \<and> (\<exists>m \<ge> k. mem (ts m - ts k) I \<and> w \<in> b m \<and>
        (\<forall>l \<in> {k ..< m}. ((w |` X) \<in> a l) \<noteq> neg))"
proof (cases j)
  case 0
  then show ?thesis
    using fclose_0 by (auto simp: t_ut_root_def t_ut_step_def Let_def t_within_def)
next
  case (Suc i)
  have B: "(k, w) \<in> t_ut_root neg X I ts a b (Suc i) \<longleftrightarrow>
     t_fclose I ts k (Suc i) \<and> (\<exists>m \<in> {k..Suc i}. mem (ts m - ts k) I \<and> w \<in> b m \<and>
        (\<forall>l \<in> {k ..< m}. ((w |` X) \<in> a l) \<noteq> neg))"
    unfolding t_ut_root_def t_ut_st.simps t_ut_step_def Let_def snd_conv fst_conv
    unfolding ut_pend ut_hits ut_alive
    by (auto simp: fclose_Suc le_Suc_eq check_iff t_areg_def atLeastLessThanSuc_atLeastAtMost
        intro: within_Suc dest: within_Suc)
      (meson atLeastAtMost_iff)+
  show ?thesis
    unfolding Suc B using mem_le_close by (auto simp: atLeastAtMost_iff)
qed

end

subsection \<open>The compiled root, per formula\<close>

text \<open>
  _compile_future_policy: the future operator may sit below existential quantifiers,
  which project the emitted tuples but keep the tag; the left-hand side of UNTIL may
  be a guarded negation, handled by the kill variant of the alive register.  The
  safety check mirrors the compiler: bounded interval, covered left-hand side,
  past-safe operands.  NEXT needs no boundedness on infinite traces (the gate on
  upper-unbounded NEXT in the compiler exists only to match MonPoly's virtual empty
  time-point at the end of a finite log).
\<close>

fun tsafe_root :: "Formula.formula \<Rightarrow> bool" where
  "tsafe_root (Formula.Exists \<phi>) = tsafe_root \<phi>"
| "tsafe_root (Formula.Next I \<phi>) = tsafe \<phi>"
| "tsafe_root (Formula.Until \<phi> I \<psi>) =
    (right I \<noteq> \<infinity> \<and> Formula.fv (un_neg \<phi>) \<subseteq> Formula.fv \<psi> \<and>
     (if is_neg \<phi> \<and> Formula.fv (un_neg \<phi>) \<noteq> {} then tsafe (un_neg \<phi>) else tsafe \<phi>) \<and>
     tsafe \<psi>)"
| "tsafe_root _ = False"

fun t_root :: "Formula.trace \<Rightarrow> Formula.formula \<Rightarrow> nat \<Rightarrow> (nat \<times> tuple) set" where
  "t_root \<sigma> (Formula.Exists \<phi>) j = apsnd (\<lambda>w x. w (Suc x)) ` t_root \<sigma> \<phi> j"
| "t_root \<sigma> (Formula.Next I \<phi>) j = t_next_root I (\<tau> \<sigma>) (tsl \<sigma> \<phi>) j"
| "t_root \<sigma> (Formula.Until \<phi> I \<psi>) j =
    (if is_neg \<phi> \<and> Formula.fv (un_neg \<phi>) \<noteq> {}
     then t_ut_root True (Formula.fv (un_neg \<phi>)) I (\<tau> \<sigma>) (tsl \<sigma> (un_neg \<phi>)) (tsl \<sigma> \<psi>) j
     else t_ut_root False (Formula.fv \<phi>) I (\<tau> \<sigma>) (tsl \<sigma> \<phi>) (tsl \<sigma> \<psi>) j)"
| "t_root \<sigma> _ j = {}"

text \<open>The decision point of time-point k: where k's verdict is emitted.\<close>

fun t_dec :: "Formula.trace \<Rightarrow> Formula.formula \<Rightarrow> nat \<Rightarrow> nat" where
  "t_dec \<sigma> (Formula.Exists \<phi>) k = t_dec \<sigma> \<phi> k"
| "t_dec \<sigma> (Formula.Next I \<phi>) k = Suc k"
| "t_dec \<sigma> (Formula.Until \<phi> I \<psi>) k = (LEAST j. \<not> t_within I (\<tau> \<sigma> j) (\<tau> \<sigma> k))"
| "t_dec \<sigma> _ k = 0"

theorem t_root_correct:
  assumes "tsafe_root \<phi>"
  shows "{w. (k, w) \<in> t_root \<sigma> \<phi> j} =
     (if j = t_dec \<sigma> \<phi> k then {ttuple (Formula.fv \<phi>) v | v. Formula.sat \<sigma> Map.empty v k \<phi>}
      else {})"
  using assms
proof (induct \<phi> arbitrary: j)
  case (Exists \<phi>')
  have IH: "{w. (k, w) \<in> t_root \<sigma> \<phi>' j} =
      (if j = t_dec \<sigma> \<phi>' k then {ttuple (Formula.fv \<phi>') v | v. Formula.sat \<sigma> Map.empty v k \<phi>'}
       else {})"
    using Exists by simp
  have img: "{w. (k, w) \<in> t_root \<sigma> (Formula.Exists \<phi>') j}
      = (\<lambda>w x. w (Suc x)) ` {w. (k, w) \<in> t_root \<sigma> \<phi>' j}"
  proof (intro set_eqI iffI)
    fix w assume "w \<in> {w. (k, w) \<in> t_root \<sigma> (Formula.Exists \<phi>') j}"
    then obtain kw' where "kw' \<in> t_root \<sigma> \<phi>' j" "(k, w) = apsnd (\<lambda>w x. w (Suc x)) kw'"
      by auto
    then show "w \<in> (\<lambda>w x. w (Suc x)) ` {w. (k, w) \<in> t_root \<sigma> \<phi>' j}"
      by (cases kw') auto
  next
    fix w assume "w \<in> (\<lambda>w x. w (Suc x)) ` {w. (k, w) \<in> t_root \<sigma> \<phi>' j}"
    then obtain w0 where "(k, w0) \<in> t_root \<sigma> \<phi>' j" "w = (\<lambda>x. w0 (Suc x))" by auto
    then show "w \<in> {w. (k, w) \<in> t_root \<sigma> (Formula.Exists \<phi>') j}"
      by (auto intro!: image_eqI[of _ _ "(k, w0)"])
  qed
  show ?case
    unfolding img IH by (simp add: exists_project)
next
  case (Next I' \<phi>')
  have T: "\<And>m. tsl \<sigma> \<phi>' m = {ttuple (Formula.fv \<phi>') v | v. Formula.sat \<sigma> Map.empty v m \<phi>'}"
    by (rule tsl_correct) (use Next.prems in simp)
  show ?case
  proof (cases j)
    case 0
    then show ?thesis by (simp add: t_next_root_def)
  next
    case (Suc i)
    show ?thesis
    proof (cases "i = k")
      case True
      then show ?thesis using Suc by (auto simp: t_next_root_def T)
    next
      case False
      then show ?thesis using Suc by (auto simp: t_next_root_def)
    qed
  qed
next
  case (Until \<phi>1 I' \<psi>1)
  note prems = Until.prems
  have bnd: "right I' \<noteq> \<infinity>" and sub0: "Formula.fv (un_neg \<phi>1) \<subseteq> Formula.fv \<psi>1"
    and s2: "tsafe \<psi>1"
    using prems by (auto split: if_splits)
  have ts_mono: "\<And>j k. j \<le> k \<Longrightarrow> \<tau> \<sigma> j \<le> \<tau> \<sigma> k" by simp
  have fvU: "Formula.fv (Formula.Until \<phi>1 I' \<psi>1) = Formula.fv \<psi>1"
    using sub0 by (auto simp: un_neg_fv)
  have IH2: "\<And>m. tsl \<sigma> \<psi>1 m = {ttuple (Formula.fv \<psi>1) v | v. Formula.sat \<sigma> Map.empty v m \<psi>1}"
    by (rule tsl_correct[OF s2])
  obtain jc where jc: "t_fclose I' (\<tau> \<sigma>) k jc" using t_fclose_ex[OF bnd] by blast
  have dec: "t_dec \<sigma> (Formula.Until \<phi>1 I' \<psi>1) k = jc"
    by (simp add: t_fclose_LEAST[OF jc])
  have fc_iff: "\<And>j. t_fclose I' (\<tau> \<sigma>) k j \<longleftrightarrow> j = jc"
    using jc t_fclose_unique by blast
  show ?case
  proof (cases "is_neg \<phi>1 \<and> Formula.fv (un_neg \<phi>1) \<noteq> {}")
    case True
    then obtain \<phi>' where n: "\<phi>1 = Formula.Neg \<phi>'" by (cases \<phi>1) auto
    have sub: "Formula.fv \<phi>' \<subseteq> Formula.fv \<psi>1" using sub0 by (simp add: n)
    have s1: "tsafe \<phi>'" using prems True by (auto simp: n split: if_splits)
    have IH1: "\<And>m. tsl \<sigma> \<phi>' m = {ttuple (Formula.fv \<phi>') v | v. Formula.sat \<sigma> Map.empty v m \<phi>'}"
      by (rule tsl_correct[OF s1])
    have rms: "(ttuple (Formula.fv \<psi>1) v |` Formula.fv \<phi>'
        \<in> {ttuple (Formula.fv \<phi>') u | u. Formula.sat \<sigma> Map.empty u l \<phi>'})
      = Formula.sat \<sigma> Map.empty v l \<phi>'" for v l
      by (rule restrict_mem_spec[OF sub]) (rule Formula.sat_fv_cong)
    have EM: "(k, w) \<in> t_root \<sigma> (Formula.Until \<phi>1 I' \<psi>1) j \<longleftrightarrow>
        t_fclose I' (\<tau> \<sigma>) k j \<and> (\<exists>m \<ge> k. mem (\<tau> \<sigma> m - \<tau> \<sigma> k) I' \<and> w \<in> tsl \<sigma> \<psi>1 m \<and>
          (\<forall>l \<in> {k ..< m}. ((w |` Formula.fv \<phi>') \<in> tsl \<sigma> \<phi>' l) \<noteq> True))" for w j
      using True by (simp add: n t_ut_root_iff[OF ts_mono])
    show ?thesis
    proof (cases "j = jc")
      case False
      then show ?thesis using EM fc_iff dec by auto
    next
      case jj: True
      have "{w. (k, w) \<in> t_root \<sigma> (Formula.Until \<phi>1 I' \<psi>1) j} =
        {ttuple (Formula.fv \<psi>1) v | v. Formula.sat \<sigma> Map.empty v k (Formula.Until \<phi>1 I' \<psi>1)}"
      proof (intro set_eqI iffI)
        fix w assume "w \<in> {w. (k, w) \<in> t_root \<sigma> (Formula.Until \<phi>1 I' \<psi>1) j}"
        then obtain m where m: "m \<ge> k" "mem (\<tau> \<sigma> m - \<tau> \<sigma> k) I'" "w \<in> tsl \<sigma> \<psi>1 m"
          and cont: "\<forall>l \<in> {k ..< m}. ((w |` Formula.fv \<phi>') \<in> tsl \<sigma> \<phi>' l) \<noteq> True"
          using EM by auto
        from m(3) IH2 obtain v where v: "w = ttuple (Formula.fv \<psi>1) v"
          and satb: "Formula.sat \<sigma> Map.empty v m \<psi>1" by auto
        have mem_iff: "(w |` Formula.fv \<phi>' \<in> tsl \<sigma> \<phi>' l) = Formula.sat \<sigma> Map.empty v l \<phi>'" for l
          unfolding v IH1 by (rule rms)
        have "Formula.sat \<sigma> Map.empty v k (Formula.Until \<phi>1 I' \<psi>1)"
          using m(1,2) satb cont by (auto simp: n mem_iff intro!: exI[of _ m])
        then show "w \<in> {ttuple (Formula.fv \<psi>1) v | v. Formula.sat \<sigma> Map.empty v k (Formula.Until \<phi>1 I' \<psi>1)}"
          using v by auto
      next
        fix w assume "w \<in> {ttuple (Formula.fv \<psi>1) v | v. Formula.sat \<sigma> Map.empty v k (Formula.Until \<phi>1 I' \<psi>1)}"
        then obtain v where v: "w = ttuple (Formula.fv \<psi>1) v"
          and sat: "Formula.sat \<sigma> Map.empty v k (Formula.Until \<phi>1 I' \<psi>1)" by auto
        from sat obtain m where m: "m \<ge> k" "mem (\<tau> \<sigma> m - \<tau> \<sigma> k) I'"
          "Formula.sat \<sigma> Map.empty v m \<psi>1" "\<forall>l \<in> {k ..< m}. \<not> Formula.sat \<sigma> Map.empty v l \<phi>'"
          by (auto simp: n)
        have inb: "w \<in> tsl \<sigma> \<psi>1 m" using IH2 v m(3) by auto
        have mem_iff: "(w |` Formula.fv \<phi>' \<in> tsl \<sigma> \<phi>' l) = Formula.sat \<sigma> Map.empty v l \<phi>'" for l
          unfolding v IH1 by (rule rms)
        show "w \<in> {w. (k, w) \<in> t_root \<sigma> (Formula.Until \<phi>1 I' \<psi>1) j}"
          unfolding mem_Collect_eq EM
          using jc jj m(1,2,4) inb by (auto simp: mem_iff intro!: exI[of _ m])
      qed
      then show ?thesis using jj dec fvU by simp
    qed
  next
    case False
    have sub: "Formula.fv \<phi>1 \<subseteq> Formula.fv \<psi>1" using sub0 by (simp add: un_neg_fv)
    have s1: "tsafe \<phi>1" using prems False by (auto split: if_splits)
    have IH1: "\<And>m. tsl \<sigma> \<phi>1 m = {ttuple (Formula.fv \<phi>1) v | v. Formula.sat \<sigma> Map.empty v m \<phi>1}"
      by (rule tsl_correct[OF s1])
    have rms: "(ttuple (Formula.fv \<psi>1) v |` Formula.fv \<phi>1
        \<in> {ttuple (Formula.fv \<phi>1) u | u. Formula.sat \<sigma> Map.empty u l \<phi>1})
      = Formula.sat \<sigma> Map.empty v l \<phi>1" for v l
      by (rule restrict_mem_spec[OF sub]) (rule Formula.sat_fv_cong)
    have EM: "(k, w) \<in> t_root \<sigma> (Formula.Until \<phi>1 I' \<psi>1) j \<longleftrightarrow>
        t_fclose I' (\<tau> \<sigma>) k j \<and> (\<exists>m \<ge> k. mem (\<tau> \<sigma> m - \<tau> \<sigma> k) I' \<and> w \<in> tsl \<sigma> \<psi>1 m \<and>
          (\<forall>l \<in> {k ..< m}. ((w |` Formula.fv \<phi>1) \<in> tsl \<sigma> \<phi>1 l) \<noteq> False))" for w j
      using False by (auto simp: t_ut_root_iff[OF ts_mono])
    show ?thesis
    proof (cases "j = jc")
      case njc: False
      then show ?thesis using EM fc_iff dec by auto
    next
      case jj: True
      have "{w. (k, w) \<in> t_root \<sigma> (Formula.Until \<phi>1 I' \<psi>1) j} =
        {ttuple (Formula.fv \<psi>1) v | v. Formula.sat \<sigma> Map.empty v k (Formula.Until \<phi>1 I' \<psi>1)}"
      proof (intro set_eqI iffI)
        fix w assume "w \<in> {w. (k, w) \<in> t_root \<sigma> (Formula.Until \<phi>1 I' \<psi>1) j}"
        then obtain m where m: "m \<ge> k" "mem (\<tau> \<sigma> m - \<tau> \<sigma> k) I'" "w \<in> tsl \<sigma> \<psi>1 m"
          and cont: "\<forall>l \<in> {k ..< m}. ((w |` Formula.fv \<phi>1) \<in> tsl \<sigma> \<phi>1 l) \<noteq> False"
          using EM by auto
        from m(3) IH2 obtain v where v: "w = ttuple (Formula.fv \<psi>1) v"
          and satb: "Formula.sat \<sigma> Map.empty v m \<psi>1" by auto
        have mem_iff: "(w |` Formula.fv \<phi>1 \<in> tsl \<sigma> \<phi>1 l) = Formula.sat \<sigma> Map.empty v l \<phi>1" for l
          unfolding v IH1 by (rule rms)
        have "Formula.sat \<sigma> Map.empty v k (Formula.Until \<phi>1 I' \<psi>1)"
          using m(1,2) satb cont by (auto simp: mem_iff intro!: exI[of _ m])
        then show "w \<in> {ttuple (Formula.fv \<psi>1) v | v. Formula.sat \<sigma> Map.empty v k (Formula.Until \<phi>1 I' \<psi>1)}"
          using v by auto
      next
        fix w assume "w \<in> {ttuple (Formula.fv \<psi>1) v | v. Formula.sat \<sigma> Map.empty v k (Formula.Until \<phi>1 I' \<psi>1)}"
        then obtain v where v: "w = ttuple (Formula.fv \<psi>1) v"
          and sat: "Formula.sat \<sigma> Map.empty v k (Formula.Until \<phi>1 I' \<psi>1)" by auto
        from sat obtain m where m: "m \<ge> k" "mem (\<tau> \<sigma> m - \<tau> \<sigma> k) I'"
          "Formula.sat \<sigma> Map.empty v m \<psi>1" "\<forall>l \<in> {k ..< m}. Formula.sat \<sigma> Map.empty v l \<phi>1"
          by auto
        have inb: "w \<in> tsl \<sigma> \<psi>1 m" using IH2 v m(3) by auto
        have mem_iff: "(w |` Formula.fv \<phi>1 \<in> tsl \<sigma> \<phi>1 l) = Formula.sat \<sigma> Map.empty v l \<phi>1" for l
          unfolding v IH1 by (rule rms)
        show "w \<in> {w. (k, w) \<in> t_root \<sigma> (Formula.Until \<phi>1 I' \<psi>1) j}"
          unfolding mem_Collect_eq EM
          using jc jj m(1,2,4) inb by (auto simp: mem_iff intro!: exI[of _ m])
      qed
      then show ?thesis using jj dec fvU by simp
    qed
  qed
qed simp_all

text \<open>
  On the infinite traces of the AFP formalization, every time-point's verdict
  relation is emitted, tagged with the time-point, exactly at its decision point.
\<close>

corollary t_root_verdict:
  assumes "tsafe_root \<phi>"
  shows "{w. (k, w) \<in> t_root \<sigma> \<phi> (t_dec \<sigma> \<phi> k)} =
     {ttuple (Formula.fv \<phi>) v | v. Formula.sat \<sigma> Map.empty v k \<phi>}"
  using t_root_correct[OF assms] by simp

text \<open>
  The compiler's EVENTUALLY path (compile_eventually_root) is the register machine
  without the alive register; in MFOTL, EVENTUALLY phi is TRUE UNTIL phi, so its
  verdict at k is the projection of phi's satisfying assignments over the window.
\<close>

theorem ev_root_correct:
  assumes safe: "tsafe \<phi>"
  shows "(k, w) \<in> t_ev_root I (\<tau> \<sigma>) (tsl \<sigma> \<phi>) j \<longleftrightarrow>
    t_fclose I (\<tau> \<sigma>) k j \<and>
    w \<in> {ttuple (Formula.fv \<phi>) v | v. \<exists>m \<ge> k. mem (\<tau> \<sigma> m - \<tau> \<sigma> k) I \<and>
       Formula.sat \<sigma> Map.empty v m \<phi>}"
proof -
  have ts_mono: "\<And>j k. j \<le> k \<Longrightarrow> \<tau> \<sigma> j \<le> \<tau> \<sigma> k" by simp
  show ?thesis
    by (auto simp: t_ev_root_iff[OF ts_mono] tsl_correct[OF safe])
qed

end
