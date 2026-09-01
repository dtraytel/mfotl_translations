theory MFOTL_To_QTL
  imports "MFODL_Monitor_Optimized.Formula"
begin

section \<open>Correctness of the MFOTL to QTL translation\<close>

text \<open>
  This theory formalizes the translation from past-only MFOTL to QTL (the policy
  language of the DejaVu monitor) given in Appendix A of the MonitoringFace paper,
  together with its correctness statement (Theorem 1), and extends it beyond the
  appendix' fragment: the supported fragment admits the order relations < and <= as
  atoms and arbitrary metric intervals on the past operators.  Since QTL has no
  arithmetic, a metric constraint is translated by letting gamma insert the
  timestamps and the per-interval thresholds as data into the encoded trace, and
  binding them with QTL's quantifiers (see the subsection on encoding intervals).

  MFOTL is not redefined here: we reuse the syntax (type Formula.formula) and the
  semantics (Formula.sat) of the AFP entry MFODL_Monitor_Optimized, and single out
  the past-only fragment with the predicate "supported" below.  QTL, its
  traces, and the restricted traces that the trace encoding produces are defined
  from scratch, following the appendix.  Because this theory compares several readings
  of QTL's equality and quantifiers, satisfaction is defined once, as gsat, parameterized
  by the interpretation of equality and by the range of the domain quantifier; qsat
  (the appendix), dsat (DejaVu's implementation), ksat (DejaVu's documentation) and psat
  (the encoding proposed in FMCAD 2017) are instances of it.

  Two deviations from the appendix are worth pointing out.

  \<^item> The appendix translates negation by rho(NOT phi) = NOT rho(phi).  With this
    clause Theorem 1 is FALSE: every other clause of rho produces a formula guarded
    by the separator atom e(), so that it can only hold at separator positions,
    whereas NOT rho(phi) holds at every non-separator position.  Since rho evaluates
    its arguments at non-separator positions as well (inside the S operators
    introduced for the previous and the since operator), spurious satisfactions
    arise.  The subsection on the unsoundness of the appendix' translation of
    negation exhibits a counterexample: for the formula
    Prev (NOT TT), which no trace ever satisfies, the translation holds at every
    separator position whose database is non-empty.  We therefore verify the
    corrected clause rho(NOT phi) = e() AND NOT rho(phi).  The translation as
    printed in the appendix is called rho_p below, the corrected one rho.

  \<^item> The appendix leaves the order of the events of one database in the encoded
    trace unspecified.  We fix an arbitrary enumeration (db_list) of each database,
    which must therefore be finite.  The position function iota is defined via the
    lengths of these enumerations; lemma iota_card shows that these are the
    cardinalities |D_j| used in the paper.

  A separate, final section formalizes the semantics DejaVu actually implements for
  equality and quantification (dsat), which is not the one of the appendix: equality is
  restricted to the values the tool has enumerated, and DejaVu has a seen-bounded as
  well as a domain quantifier.  Under that semantics the translation of the appendix is
  unsound even with negation repaired (theorems rho_unsound_Eq_Const and
  rho_unsound_Eq_Var), and a corrected translation rho_D is given and proved correct
  (rho_D_correct, rho_D_correct_db_vals).  Correctness needs the constants of the policy
  to be primed; letting the encoding gamma insert the priming event into every block
  discharges that premise, so that the final theorem rho_D_correct_prime has no side
  condition on the trace beyond the freshness of the auxiliary predicate names.  The section closes by refuting an
  alternative reading of DejaVu, in which equality would be standard and quantifiers
  seen-bounded whenever a relation occurs below them (dsat_neq_ksat).  That second
  reading is the one SPIN 2018, Sect. 5 prescribes, and the implementation does not
  follow it, so dsat models the code and ksat the documentation.  Both are targeted:
  rho_D is correct for the implemented semantics (it emits equalities and needs the
  constants primed as data), and rho_K is correct for the documented one as well as for
  the implemented one, by emitting no equality at all -- an equality with a constant
  becomes a lookup of a priming event carrying that constant, which no quantifier
  bounding can affect (rho_K_correct_ksat, rho_K_correct_dsat).  The section closes by
  comparing both with the published semantics of QTL: the core logic of all the papers
  has no equality, SPIN 2018 documents the seen-restricted relations that dsat
  formalizes, and the earlier encoding proposed in FMCAD 2017 is a third reading,
  different from both the classical one and the implemented one
  (three_readings_of_equality_differ).

  The main results are:
  rho_correct (Theorem 1 for the corrected translation, with the definitions of the
  where operator inlined, covering metric intervals and order relations),
  rho_correct_ivl_aux (the same statement for the canonical instantiation of the
  auxiliary events, assuming only fresh auxiliary names), T_correct (the same
  statement for the translation T, which uses QTL's where operator exactly as in the
  appendix), their variants rho_correct_card and T_correct_card that spell out the
  position map as in the paper, restricted_gamma (the encoded traces are restricted
  traces), dec_gamma (the encoding is lossless: the MFOTL trace can be decoded from
  the encoded QTL trace), and rho_p_not_correct (the counterexample refuting
  Theorem 1 as stated).  For DejaVu's own semantics: rho_D_correct_prime, which is
  Theorem 1 for the corrected translation rho_D, DejaVu's implemented semantics dsat,
  and the priming event inserted by gamma; rho_K_correct_ksat together with
  rho_K_correct_dsat, which are Theorem 1 for the translation rho_K under the
  documented and the implemented semantics alike; and rho_unsound_Less together with
  ksat_unsound_Less, which show that an inequality over a variable survives under
  neither of DejaVu's semantics, so the DejaVu-facing translations stay non-metric
  and decide inequalities between constants at translation time.
\<close>

subsection \<open>QTL traces\<close>

text \<open>
  A QTL trace is a stream of timestamp-event pairs, where each event is a single
  ground atom (in contrast to MFOTL, where each time-point carries a whole database).
  As for MFOTL traces, timestamps are monotone and eventually exceed every bound.
\<close>

typedef 'a qtrace = "{s :: ('a \<times> nat) stream. ssorted (smap snd s) \<and> sincreasing (smap snd s)}"
  by (intro exI[of _ "smap (\<lambda>i. (undefined, i)) nats"])
    (auto simp: stream.map_comp stream.map_ident cong: stream.map_cong)

setup_lifting type_definition_qtrace

lift_definition \<Gamma>\<^sub>Q :: "'a qtrace \<Rightarrow> nat \<Rightarrow> 'a" is "\<lambda>s i. fst (s !! i)" .
lift_definition \<tau>\<^sub>Q :: "'a qtrace \<Rightarrow> nat \<Rightarrow> nat" is "\<lambda>s i. snd (s !! i)" .

lemma \<tau>\<^sub>Q_mono[simp]: "i \<le> j \<Longrightarrow> \<tau>\<^sub>Q \<sigma> i \<le> \<tau>\<^sub>Q \<sigma> j"
  by transfer (auto simp: ssorted_iff_mono)

lemma ex_le_\<tau>\<^sub>Q: "\<exists>j\<ge>i. x \<le> \<tau>\<^sub>Q \<sigma> j"
  by (transfer fixing: i x) (auto dest!: sincreasing_grD[of _ i x] less_imp_le)

text \<open>
  The values that have occurred in the trace up to a position.  DejaVu enumerates the
  data values it encounters and can only talk about enumerated values; see the section
  on DejaVu's semantics below.
\<close>

definition known :: "Formula.event qtrace \<Rightarrow> nat \<Rightarrow> event_data set" where
  "known \<pi> k = (\<Union>j\<le>k. set (snd (\<Gamma>\<^sub>Q \<pi> j)))"

lemma known_mono: "k \<le> k' \<Longrightarrow> known \<pi> k \<subseteq> known \<pi> k'"
  by (fastforce simp: known_def)

subsection \<open>QTL syntax and semantics\<close>

text \<open>
  QTL's terms are MFOTL's terms; the fragment of MFOTL that is translated only uses
  variables and constants, which is exactly QTL's term language.  QTL's where
  operator is modelled by QLet, whose second argument is the arity of the defined
  predicate (the length of the parameter list x in "p(x) := phi").  As the
  definitions are non-recursive, interpreting them by an environment V of predicate
  interpretations (as in MFODL's Let) agrees with the appendix' definition by
  substitution.
\<close>

text \<open>
  QTL's atomic relations: equality and the four order relations of DejaVu's grammar.
  They are interpreted on event_data via the order of the AFP entry.
\<close>

datatype qrel = RelEq | RelLess | RelLessEq | RelGreater | RelGreaterEq

primrec rel_of :: "qrel \<Rightarrow> event_data \<Rightarrow> event_data \<Rightarrow> bool" where
  "rel_of RelEq = (=)"
| "rel_of RelLess = (<)"
| "rel_of RelLessEq = (\<le>)"
| "rel_of RelGreater = (\<lambda>a b. b < a)"
| "rel_of RelGreaterEq = (\<lambda>a b. b \<le> a)"

datatype qformula =
    QTT
  | QRel qrel "Formula.trm" "Formula.trm"
  | QPred Formula.name "Formula.trm list"
  | QNeg "qformula"
  | QAnd "qformula" "qformula"
  | QExists "qformula"
  | QExistsS "qformula"
  | QPrev "qformula"
  | QSince "qformula" "qformula"
  | QLet Formula.name nat "qformula" "qformula"

abbreviation QEq where "QEq \<equiv> QRel RelEq"
abbreviation QLess where "QLess \<equiv> QRel RelLess"
abbreviation QLessEq where "QLessEq \<equiv> QRel RelLessEq"

text \<open>
  The semantics is parameterized by the interpretation of the atomic relations and by
  the range of the domain quantifier.  The three semantics compared in this theory --
  the one of the appendix, the one DejaVu implements, and the one its documentation
  prescribes -- differ in exactly these two places and agree on every other clause, and
  instantiating one definition makes that a fact rather than an observation about four
  copies.

  qsat is the semantics of the appendix: the relations are those of the domain, and
  the quantifier ranges over the whole domain.  The seen-bounded quantifier QExistsS is
  the same in all of them.
\<close>

fun gsat :: "(qrel \<Rightarrow> Formula.event qtrace \<Rightarrow> nat \<Rightarrow> event_data \<Rightarrow> event_data \<Rightarrow> bool) \<Rightarrow>
    (qformula \<Rightarrow> Formula.event qtrace \<Rightarrow> nat \<Rightarrow> event_data set) \<Rightarrow>
    Formula.event qtrace \<Rightarrow> (Formula.name \<rightharpoonup> nat \<Rightarrow> event_data list set) \<Rightarrow>
    event_data list \<Rightarrow> nat \<Rightarrow> qformula \<Rightarrow> bool" where
  "gsat rel rng \<sigma> V v i QTT = True"
| "gsat rel rng \<sigma> V v i (QRel r t1 t2) = rel r \<sigma> i (Formula.eval_trm v t1) (Formula.eval_trm v t2)"
| "gsat rel rng \<sigma> V v i (QPred p ts) = (case V p of
       None \<Rightarrow> \<Gamma>\<^sub>Q \<sigma> i = (p, map (Formula.eval_trm v) ts)
     | Some X \<Rightarrow> map (Formula.eval_trm v) ts \<in> X i)"
| "gsat rel rng \<sigma> V v i (QNeg \<phi>) = (\<not> gsat rel rng \<sigma> V v i \<phi>)"
| "gsat rel rng \<sigma> V v i (QAnd \<phi> \<psi>) = (gsat rel rng \<sigma> V v i \<phi> \<and> gsat rel rng \<sigma> V v i \<psi>)"
| "gsat rel rng \<sigma> V v i (QExists \<phi>) = (\<exists>z \<in> rng \<phi> \<sigma> i. gsat rel rng \<sigma> V (z # v) i \<phi>)"
| "gsat rel rng \<sigma> V v i (QExistsS \<phi>) = (\<exists>z \<in> known \<sigma> i. gsat rel rng \<sigma> V (z # v) i \<phi>)"
| "gsat rel rng \<sigma> V v i (QPrev \<phi>) = (0 < i \<and> gsat rel rng \<sigma> V v (i - 1) \<phi>)"
| "gsat rel rng \<sigma> V v i (QSince \<phi> \<psi>) =
    (\<exists>j\<le>i. gsat rel rng \<sigma> V v j \<psi> \<and> (\<forall>k \<in> {j <.. i}. gsat rel rng \<sigma> V v k \<phi>))"
| "gsat rel rng \<sigma> V v i (QLet p n \<phi> \<psi>) =
    gsat rel rng \<sigma> (V(p \<mapsto> \<lambda>i. {w. length w = n \<and> gsat rel rng \<sigma> V w i \<phi>})) v i \<psi>"

abbreviation dom_rel :: "qrel \<Rightarrow> Formula.event qtrace \<Rightarrow> nat \<Rightarrow> event_data \<Rightarrow> event_data \<Rightarrow> bool"
  where "dom_rel \<equiv> \<lambda>r _ _ a b. rel_of r a b"

abbreviation dom_rng :: "qformula \<Rightarrow> Formula.event qtrace \<Rightarrow> nat \<Rightarrow> event_data set"
  where "dom_rng \<equiv> \<lambda>_ _ _. UNIV"

abbreviation qsat :: "Formula.event qtrace \<Rightarrow> (Formula.name \<rightharpoonup> nat \<Rightarrow> event_data list set) \<Rightarrow>
    event_data list \<Rightarrow> nat \<Rightarrow> qformula \<Rightarrow> bool"
  where "qsat \<equiv> gsat dom_rel dom_rng"
definition QOr :: "qformula \<Rightarrow> qformula \<Rightarrow> qformula" where
  "QOr \<phi> \<psi> = QNeg (QAnd (QNeg \<phi>) (QNeg \<psi>))"

lemma gsat_QOr[simp]:
  "gsat eq rng \<sigma> V v i (QOr \<phi> \<psi>) = (gsat eq rng \<sigma> V v i \<phi> \<or> gsat eq rng \<sigma> V v i \<psi>)"
  by (simp add: QOr_def)

text \<open>Whether a formula contains an atomic relation.\<close>

fun has_rel :: "qformula \<Rightarrow> bool" where
  "has_rel QTT = False"
| "has_rel (QRel r t1 t2) = True"
| "has_rel (QPred p ts) = False"
| "has_rel (QNeg \<phi>) = has_rel \<phi>"
| "has_rel (QAnd \<phi> \<psi>) = (has_rel \<phi> \<or> has_rel \<psi>)"
| "has_rel (QExists \<phi>) = has_rel \<phi>"
| "has_rel (QExistsS \<phi>) = has_rel \<phi>"
| "has_rel (QPrev \<phi>) = has_rel \<phi>"
| "has_rel (QSince \<phi> \<psi>) = (has_rel \<phi> \<or> has_rel \<psi>)"
| "has_rel (QLet p n \<phi> \<psi>) = (has_rel \<phi> \<or> has_rel \<psi>)"

fun supported :: "Formula.formula \<Rightarrow> bool" where
  "supported (Formula.Pred p ts) = (\<forall>t \<in> set ts. Formula.is_Var t \<or> Formula.is_Const t)"
| "supported (Formula.Eq t1 t2) =
    ((Formula.is_Var t1 \<or> Formula.is_Const t1) \<and> (Formula.is_Var t2 \<or> Formula.is_Const t2))"
| "supported (Formula.Less t1 t2) =
    ((Formula.is_Var t1 \<or> Formula.is_Const t1) \<and> (Formula.is_Var t2 \<or> Formula.is_Const t2))"
| "supported (Formula.LessEq t1 t2) =
    ((Formula.is_Var t1 \<or> Formula.is_Const t1) \<and> (Formula.is_Var t2 \<or> Formula.is_Const t2))"
| "supported (Formula.Neg \<phi>) = supported \<phi>"
| "supported (Formula.Or \<phi> \<psi>) = (supported \<phi> \<and> supported \<psi>)"
| "supported (Formula.And \<phi> \<psi>) = (supported \<phi> \<and> supported \<psi>)"
| "supported (Formula.Exists \<phi>) = supported \<phi>"
| "supported (Formula.Prev I \<phi>) = supported \<phi>"
| "supported (Formula.Since \<phi> I \<psi>) = (supported \<phi> \<and> supported \<psi>)"
| "supported _ = False"

fun preds :: "Formula.formula \<Rightarrow> Formula.name set" where
  "preds (Formula.Pred p ts) = {p}"
| "preds (Formula.Eq t1 t2) = {}"
| "preds (Formula.Neg \<phi>) = preds \<phi>"
| "preds (Formula.Or \<phi> \<psi>) = preds \<phi> \<union> preds \<psi>"
| "preds (Formula.And \<phi> \<psi>) = preds \<phi> \<union> preds \<psi>"
| "preds (Formula.Exists \<phi>) = preds \<phi>"
| "preds (Formula.Prev I \<phi>) = preds \<phi>"
| "preds (Formula.Since \<phi> I \<psi>) = preds \<phi> \<union> preds \<psi>"
| "preds _ = {}"

lemma mem_all[simp]: "mem n all"
  by (transfer) simp

subsection \<open>Encoding traces\<close>

text \<open>
  The encoding gamma lists the events of each database individually and separates
  consecutive databases by the fresh nullary event e, keeping the timestamp of the
  database.  In addition, gamma takes the auxiliary events that the trace converter
  inserts into each block explicitly as an argument A (a list of events per
  time-point): this is how the converter primes the constants of a policy for DejaVu,
  and it happens in the encoding only, leaving the MFOTL trace untouched.  A block
  therefore consists of the auxiliary events A i followed by an enumeration of the
  database.  The position "iota A sigma i" is the separator that terminates the block
  of the i-th database, "blk A sigma i" is the first position of that block, and
  "bidx A sigma k" is the index of the database whose block contains position k.
\<close>

definition db_list :: "Formula.event trace \<Rightarrow> nat \<Rightarrow> Formula.event list" where
  "db_list \<sigma> i = (SOME xs. set xs = \<Gamma> \<sigma> i \<and> distinct xs)"

definition blk_list :: "(nat \<Rightarrow> Formula.event list) \<Rightarrow> Formula.event trace \<Rightarrow> nat \<Rightarrow> Formula.event list" where
  "blk_list A \<sigma> i = A i @ db_list \<sigma> i"

abbreviation no_aux :: "nat \<Rightarrow> Formula.event list" where
  "no_aux \<equiv> \<lambda>_. []"

definition \<iota> :: "(nat \<Rightarrow> Formula.event list) \<Rightarrow> Formula.event trace \<Rightarrow> nat \<Rightarrow> nat" where
  "\<iota> A \<sigma> i = i + (\<Sum>j\<le>i. length (blk_list A \<sigma> j))"

definition blk :: "(nat \<Rightarrow> Formula.event list) \<Rightarrow> Formula.event trace \<Rightarrow> nat \<Rightarrow> nat" where
  "blk A \<sigma> i = \<iota> A \<sigma> i - length (blk_list A \<sigma> i)"

definition bidx :: "(nat \<Rightarrow> Formula.event list) \<Rightarrow> Formula.event trace \<Rightarrow> nat \<Rightarrow> nat" where
  "bidx A \<sigma> k = (LEAST i. k \<le> \<iota> A \<sigma> i)"

definition \<gamma>_at :: "(nat \<Rightarrow> Formula.event list) \<Rightarrow> Formula.name \<Rightarrow> Formula.event trace \<Rightarrow> nat \<Rightarrow> (Formula.event \<times> nat)" where
  "\<gamma>_at A e \<sigma> k = ((if k = \<iota> A \<sigma> (bidx A \<sigma> k) then (e, [])
      else blk_list A \<sigma> (bidx A \<sigma> k) ! (k - blk A \<sigma> (bidx A \<sigma> k))), \<tau> \<sigma> (bidx A \<sigma> k))"

definition \<gamma> :: "(nat \<Rightarrow> Formula.event list) \<Rightarrow> Formula.name \<Rightarrow> Formula.event trace \<Rightarrow> Formula.event qtrace" where
  "\<gamma> A e \<sigma> = Abs_qtrace (smap (\<gamma>_at A e \<sigma>) nats)"

lemma \<iota>_Suc: "\<iota> A \<sigma> (Suc i) = Suc (\<iota> A \<sigma> i + length (blk_list A \<sigma> (Suc i)))"
  by (simp add: \<iota>_def)

lemma \<iota>_0: "\<iota> A \<sigma> 0 = length (blk_list A \<sigma> 0)"
  by (simp add: \<iota>_def)

lemma \<iota>_strict_mono: "i < j \<Longrightarrow> \<iota> A \<sigma> i < \<iota> A \<sigma> j"
proof (induct j)
  case (Suc j) then show ?case by (cases "i = j") (auto simp: \<iota>_Suc)
qed simp

lemma \<iota>_mono: "i \<le> j \<Longrightarrow> \<iota> A \<sigma> i \<le> \<iota> A \<sigma> j"
  using \<iota>_strict_mono[of i j A \<sigma>] by (cases "i = j") auto

lemma \<iota>_less_iff: "\<iota> A \<sigma> i < \<iota> A \<sigma> j \<longleftrightarrow> i < j"
  by (metis \<iota>_strict_mono \<iota>_mono leD not_le_imp_less)

lemma \<iota>_le_iff: "\<iota> A \<sigma> i \<le> \<iota> A \<sigma> j \<longleftrightarrow> i \<le> j"
  by (metis \<iota>_less_iff leD not_le_imp_less)

lemma \<iota>_ge: "i \<le> \<iota> A \<sigma> i"
  by (induct i) (auto simp: \<iota>_Suc)

lemma blk_0: "blk A \<sigma> 0 = 0"
  by (simp add: blk_def \<iota>_0)

lemma blk_Suc: "blk A \<sigma> (Suc i) = Suc (\<iota> A \<sigma> i)"
  by (simp add: blk_def \<iota>_Suc)

lemma blk_le: "blk A \<sigma> i \<le> \<iota> A \<sigma> i"
  by (simp add: blk_def)

lemma blk_length: "\<iota> A \<sigma> i - blk A \<sigma> i = length (blk_list A \<sigma> i)"
  by (cases i) (auto simp: blk_def \<iota>_0 \<iota>_Suc)

lemma bidx_le: "k \<le> \<iota> A \<sigma> (bidx A \<sigma> k)"
  unfolding bidx_def by (rule LeastI[of "\<lambda>i. k \<le> \<iota> A \<sigma> i" k]) (rule \<iota>_ge)

lemma bidx_ge: "blk A \<sigma> (bidx A \<sigma> k) \<le> k"
proof (cases "bidx A \<sigma> k")
  case 0 then show ?thesis by (simp add: blk_0)
next
  case (Suc j)
  then have "\<not> (k \<le> \<iota> A \<sigma> j)" using not_less_Least[of j "\<lambda>i. k \<le> \<iota> A \<sigma> i"] unfolding bidx_def by auto
  then show ?thesis using Suc by (simp add: blk_Suc)
qed

lemma bidx_eq: "blk A \<sigma> i \<le> k \<Longrightarrow> k \<le> \<iota> A \<sigma> i \<Longrightarrow> bidx A \<sigma> k = i"
proof -
  assume a: "blk A \<sigma> i \<le> k" "k \<le> \<iota> A \<sigma> i"
  have "bidx A \<sigma> k \<le> i" unfolding bidx_def using a(2) by (rule Least_le)
  moreover have "\<not> bidx A \<sigma> k < i"
  proof
    assume "bidx A \<sigma> k < i"
    then obtain j where j: "i = Suc j" "bidx A \<sigma> k \<le> j" by (cases i) auto
    then have "\<iota> A \<sigma> (bidx A \<sigma> k) \<le> \<iota> A \<sigma> j" by (simp add: \<iota>_mono)
    also have "\<dots> < blk A \<sigma> i" using j by (simp add: blk_Suc)
    finally show False using a(1) bidx_le[of k A \<sigma>] by simp
  qed
  ultimately show ?thesis by simp
qed

lemma bidx_\<iota>[simp]: "bidx A \<sigma> (\<iota> A \<sigma> i) = i"
  by (rule bidx_eq) (auto simp: blk_le)

lemma bidx_mono:
  assumes "k \<le> k'"
  shows "bidx A \<sigma> k \<le> bidx A \<sigma> k'"
proof -
  have "k \<le> \<iota> A \<sigma> (bidx A \<sigma> k')"
    using assms bidx_le[of k' A \<sigma>] by simp
  from Least_le[of "\<lambda>i. k \<le> \<iota> A \<sigma> i", OF this] show ?thesis
    unfolding bidx_def .
qed

lemma db_list_set: "finite (\<Gamma> \<sigma> i) \<Longrightarrow> set (db_list \<sigma> i) = \<Gamma> \<sigma> i"
  and db_list_distinct: "finite (\<Gamma> \<sigma> i) \<Longrightarrow> distinct (db_list \<sigma> i)"
  using someI_ex[OF finite_distinct_list[of "\<Gamma> \<sigma> i"]] unfolding db_list_def by auto

lemma length_db_list: "finite (\<Gamma> \<sigma> i) \<Longrightarrow> length (db_list \<sigma> i) = card (\<Gamma> \<sigma> i)"
  by (metis db_list_set db_list_distinct distinct_card)

lemma set_blk_list: "finite (\<Gamma> \<sigma> i) \<Longrightarrow> set (blk_list A \<sigma> i) = set (A i) \<union> \<Gamma> \<sigma> i"
  by (simp add: blk_list_def db_list_set)

lemma distinct_blk_list:
  "finite (\<Gamma> \<sigma> i) \<Longrightarrow> distinct (A i) \<Longrightarrow> set (A i) \<inter> \<Gamma> \<sigma> i = {} \<Longrightarrow> distinct (blk_list A \<sigma> i)"
  by (auto simp: blk_list_def db_list_distinct db_list_set)

lemma length_blk_list:
  "finite (\<Gamma> \<sigma> i) \<Longrightarrow> length (blk_list A \<sigma> i) = length (A i) + card (\<Gamma> \<sigma> i)"
  by (simp add: blk_list_def length_db_list)

lemma \<iota>_card:
  "(\<And>j. finite (\<Gamma> \<sigma> j)) \<Longrightarrow> \<iota> A \<sigma> i = i + (\<Sum>j\<le>i. length (A j) + card (\<Gamma> \<sigma> j))"
  by (simp add: \<iota>_def length_blk_list)

lemma \<iota>_card_no_aux: "(\<And>j. finite (\<Gamma> \<sigma> j)) \<Longrightarrow> \<iota> no_aux \<sigma> i = i + (\<Sum>j\<le>i. card (\<Gamma> \<sigma> j))"
  by (simp add: \<iota>_card)

lemma fst_\<gamma>_at[simp]: "fst (\<gamma>_at A e \<sigma> k) =
  (if k = \<iota> A \<sigma> (bidx A \<sigma> k) then (e, []) else blk_list A \<sigma> (bidx A \<sigma> k) ! (k - blk A \<sigma> (bidx A \<sigma> k)))"
  by (simp add: \<gamma>_at_def)

lemma snd_\<gamma>_at[simp]: "snd (\<gamma>_at A e \<sigma> k) = \<tau> \<sigma> (bidx A \<sigma> k)"
  by (simp add: \<gamma>_at_def)

lemma snth_smap_\<gamma>_at: "smap snd (smap (\<gamma>_at A e \<sigma>) nats) !! k = \<tau> \<sigma> (bidx A \<sigma> k)"
  by simp

lemma \<gamma>_wf: "smap (\<gamma>_at A e \<sigma>) nats \<in> {s. ssorted (smap snd s) \<and> sincreasing (smap snd s)}"
proof -
  have "ssorted (smap snd (smap (\<gamma>_at A e \<sigma>) nats))"
    by (auto simp: ssorted_iff_mono snth_smap_\<gamma>_at intro!: \<tau>_mono bidx_mono)
  moreover have "sincreasing (smap snd (smap (\<gamma>_at A e \<sigma>) nats))"
  proof (rule sincreasingI)
    fix x :: nat
    obtain j where "Suc x \<le> \<tau> \<sigma> j" using ex_le_\<tau> by blast
    then have "x < smap snd (smap (\<gamma>_at A e \<sigma>) nats) !! (\<iota> A \<sigma> j)"
      by (simp add: snth_smap_\<gamma>_at)
    then show "\<exists>i. x < smap snd (smap (\<gamma>_at A e \<sigma>) nats) !! i" ..
  qed
  ultimately show ?thesis by simp
qed

lemma \<Gamma>\<^sub>Q_\<gamma>: "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k = fst (\<gamma>_at A e \<sigma> k)"
  by (simp add: \<gamma>_def \<Gamma>\<^sub>Q.rep_eq Abs_qtrace_inverse[OF \<gamma>_wf])

lemma \<tau>\<^sub>Q_\<gamma>: "\<tau>\<^sub>Q (\<gamma> A e \<sigma>) k = \<tau> \<sigma> (bidx A \<sigma> k)"
  by (simp add: \<gamma>_def \<tau>\<^sub>Q.rep_eq Abs_qtrace_inverse[OF \<gamma>_wf] \<gamma>_at_def)

lemma \<Gamma>\<^sub>Q_\<iota>[simp]: "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) (\<iota> A \<sigma> i) = (e, [])"
  by (simp add: \<Gamma>\<^sub>Q_\<gamma> \<gamma>_at_def)

lemma \<tau>\<^sub>Q_\<iota>[simp]: "\<tau>\<^sub>Q (\<gamma> A e \<sigma>) (\<iota> A \<sigma> i) = \<tau> \<sigma> i"
  by (simp add: \<tau>\<^sub>Q_\<gamma>)

lemma \<Gamma>\<^sub>Q_block:
  assumes "blk A \<sigma> i \<le> k" "k < \<iota> A \<sigma> i"
  shows "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k = blk_list A \<sigma> i ! (k - blk A \<sigma> i)"
  using assms by (simp add: \<Gamma>\<^sub>Q_\<gamma> \<gamma>_at_def bidx_eq)

lemma \<Gamma>\<^sub>Q_block_mem:
  assumes "finite (\<Gamma> \<sigma> i)" "blk A \<sigma> i \<le> k" "k < \<iota> A \<sigma> i"
  shows "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k \<in> set (A i) \<union> \<Gamma> \<sigma> i"
proof -
  have "k - blk A \<sigma> i < length (blk_list A \<sigma> i)"
    using assms(2,3) blk_length[of A \<sigma> i] by simp
  then show ?thesis
    using assms by (simp add: \<Gamma>\<^sub>Q_block set_blk_list[symmetric])
qed

lemma block_mem_\<Gamma>\<^sub>Q:
  assumes "finite (\<Gamma> \<sigma> i)" "d \<in> set (A i) \<union> \<Gamma> \<sigma> i"
  shows "\<exists>k. blk A \<sigma> i \<le> k \<and> k < \<iota> A \<sigma> i \<and> \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k = d"
proof -
  from assms obtain m where m: "m < length (blk_list A \<sigma> i)" "blk_list A \<sigma> i ! m = d"
    by (metis set_blk_list in_set_conv_nth)
  have lt: "blk A \<sigma> i + m < \<iota> A \<sigma> i"
    using m(1) blk_length[of A \<sigma> i] blk_le[of A \<sigma> i] by simp
  have "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) (blk A \<sigma> i + m) = d"
    using \<Gamma>\<^sub>Q_block[of A \<sigma> i "blk A \<sigma> i + m"] lt m(2) by simp
  with lt show ?thesis
    by (intro exI[of _ "blk A \<sigma> i + m"]) simp
qed

subsection \<open>Block structure of the encoded trace\<close>

text \<open>
  The locale collects the assumptions on the trace converter: databases are finite and
  do not contain the separator event, and the auxiliary events that the converter
  inserts into each block (the second component of gamma) carry names from a reserved
  set N that is disjoint from the trace's own predicate names and from e.
\<close>

locale efree =
  fixes e :: Formula.name and N :: "Formula.name set"
    and A :: "nat \<Rightarrow> Formula.event list" and \<sigma> :: "Formula.event trace"
  assumes fin: "\<And>i. finite (\<Gamma> \<sigma> i)"
    and fresh: "\<And>i. (e, []) \<notin> \<Gamma> \<sigma> i"
    and aux_names: "\<And>i d. d \<in> set (A i) \<Longrightarrow> fst d \<in> N"
    and aux_distinct: "\<And>i. distinct (A i)"
    and e_notin_N: "e \<notin> N"
    and db_names: "\<And>i d. d \<in> \<Gamma> \<sigma> i \<Longrightarrow> fst d \<notin> N"
begin

lemma aux_db_disjoint: "set (A i) \<inter> \<Gamma> \<sigma> i = {}"
  using aux_names db_names by fastforce

lemma aux_e_free: "(e, []) \<notin> set (A i)"
  using aux_names e_notin_N by fastforce

lemma blk_dist: "distinct (blk_list A \<sigma> i)"
  using distinct_blk_list[OF fin aux_distinct aux_db_disjoint] .

lemma block_fresh: "d \<in> set (A i) \<union> \<Gamma> \<sigma> i \<Longrightarrow> d \<noteq> (e, [])"
  using fresh aux_e_free by auto

lemma e_pos_iff: "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k = (e, []) \<longleftrightarrow> (\<exists>i. k = \<iota> A \<sigma> i)"
proof (rule iffI)
  assume *: "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k = (e, [])"
  have "k = \<iota> A \<sigma> (bidx A \<sigma> k)"
  proof (rule ccontr)
    assume "k \<noteq> \<iota> A \<sigma> (bidx A \<sigma> k)"
    then have "k < \<iota> A \<sigma> (bidx A \<sigma> k)" using bidx_le[of k A \<sigma>] by simp
    then have "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k \<in> set (A (bidx A \<sigma> k)) \<union> \<Gamma> \<sigma> (bidx A \<sigma> k)"
      using \<Gamma>\<^sub>Q_block_mem[OF fin bidx_ge] by simp
    with * block_fresh show False by blast
  qed
  then show "\<exists>i. k = \<iota> A \<sigma> i" ..
qed auto

lemma e_pos_lt_blk:
  assumes "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m = (e, [])" "m < \<iota> A \<sigma> i"
  shows "m < blk A \<sigma> i"
proof -
  from assms(1) obtain i' where i': "m = \<iota> A \<sigma> i'" using e_pos_iff by blast
  with assms(2) have "i' < i" by (simp add: \<iota>_less_iff)
  then obtain a where a: "i = Suc a" "i' \<le> a" by (cases i) auto
  then show ?thesis using i' \<iota>_mono[of i' a A \<sigma>] by (simp add: blk_Suc)
qed

lemma blk_not_e:
  assumes "blk A \<sigma> i \<le> m" "m < \<iota> A \<sigma> i"
  shows "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, [])"
  using assms e_pos_lt_blk by fastforce

lemma prev_block:
  assumes guarded: "\<And>j. Q j \<Longrightarrow> \<exists>i'. j = \<iota> A \<sigma> i'"
  shows "(0 < \<iota> A \<sigma> i \<and> (\<exists>j \<le> \<iota> A \<sigma> i - 1. Q j \<and> (\<forall>m \<in> {j <.. \<iota> A \<sigma> i - 1}. \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, []))))
    \<longleftrightarrow> (0 < i \<and> Q (\<iota> A \<sigma> (i - 1)))"
proof (rule iffI)
  assume "0 < \<iota> A \<sigma> i \<and> (\<exists>j \<le> \<iota> A \<sigma> i - 1. Q j \<and> (\<forall>m \<in> {j <.. \<iota> A \<sigma> i - 1}. \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, [])))"
  then obtain j where j: "0 < \<iota> A \<sigma> i" "j \<le> \<iota> A \<sigma> i - 1" "Q j"
    "\<And>m. j < m \<Longrightarrow> m \<le> \<iota> A \<sigma> i - 1 \<Longrightarrow> \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, [])" by auto
  from guarded[OF j(3)] obtain i' where i': "j = \<iota> A \<sigma> i'" by blast
  from j(1,2) i' have "\<iota> A \<sigma> i' < \<iota> A \<sigma> i" by simp
  then have "i' < i" by (simp add: \<iota>_less_iff)
  then have pos: "0 < i" by simp
  have "i' = i - 1"
  proof (rule ccontr)
    assume "i' \<noteq> i - 1"
    with \<open>i' < i\<close> have "i' < i - 1" by simp
    then have "\<iota> A \<sigma> i' < \<iota> A \<sigma> (i - 1)" by (simp add: \<iota>_strict_mono)
    moreover have "\<iota> A \<sigma> (i - 1) \<le> \<iota> A \<sigma> i - 1"
      using pos \<iota>_strict_mono[of "i - 1" i A \<sigma>] by simp
    ultimately show False using j(4)[of "\<iota> A \<sigma> (i - 1)"] i' by simp
  qed
  with pos j(3) i' show "0 < i \<and> Q (\<iota> A \<sigma> (i - 1))" by simp
next
  assume R: "0 < i \<and> Q (\<iota> A \<sigma> (i - 1))"
  then have lt: "\<iota> A \<sigma> (i - 1) < \<iota> A \<sigma> i" by (simp add: \<iota>_strict_mono)
  have "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, [])" if "\<iota> A \<sigma> (i - 1) < m" "m \<le> \<iota> A \<sigma> i - 1" for m
  proof -
    have "blk A \<sigma> i \<le> m" using that(1) R by (cases i) (auto simp: blk_Suc)
    moreover have "m < \<iota> A \<sigma> i" using that(2) lt by simp
    ultimately show ?thesis by (rule blk_not_e)
  qed
  with R lt show "0 < \<iota> A \<sigma> i \<and> (\<exists>j \<le> \<iota> A \<sigma> i - 1. Q j \<and> (\<forall>m \<in> {j <.. \<iota> A \<sigma> i - 1}. \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, [])))"
    by (intro conjI exI[of _ "\<iota> A \<sigma> (i - 1)"]) auto
qed

lemma pred_block:
  assumes "p \<noteq> e"
  shows "(0 < \<iota> A \<sigma> i \<and> (\<exists>j \<le> \<iota> A \<sigma> i - 1. \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) j = (p, w)
            \<and> (\<forall>m \<in> {j <.. \<iota> A \<sigma> i - 1}. \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, []))))
    \<longleftrightarrow> (p, w) \<in> set (A i) \<union> \<Gamma> \<sigma> i"
proof (rule iffI)
  assume "0 < \<iota> A \<sigma> i \<and> (\<exists>j \<le> \<iota> A \<sigma> i - 1. \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) j = (p, w)
            \<and> (\<forall>m \<in> {j <.. \<iota> A \<sigma> i - 1}. \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, [])))"
  then obtain j where j: "0 < \<iota> A \<sigma> i" "j \<le> \<iota> A \<sigma> i - 1" "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) j = (p, w)"
    "\<And>m. j < m \<Longrightarrow> m \<le> \<iota> A \<sigma> i - 1 \<Longrightarrow> \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, [])" by auto
  from j(1,2) have jlt: "j < \<iota> A \<sigma> i" by simp
  have "blk A \<sigma> i \<le> j"
  proof (cases i)
    case 0 then show ?thesis by (simp add: blk_0)
  next
    case (Suc a)
    have "\<not> j \<le> \<iota> A \<sigma> a"
    proof
      assume le: "j \<le> \<iota> A \<sigma> a"
      have lt: "\<iota> A \<sigma> a < \<iota> A \<sigma> i" using Suc by (simp add: \<iota>_strict_mono)
      show False
      proof (cases "j = \<iota> A \<sigma> a")
        case True
        with j(3) assms show False by simp
      next
        case False
        with le have "j < \<iota> A \<sigma> a" by simp
        with lt show False using j(4)[of "\<iota> A \<sigma> a"] by fastforce
      qed
    qed
    then show ?thesis using Suc by (simp add: blk_Suc)
  qed
  with jlt j(3) show "(p, w) \<in> set (A i) \<union> \<Gamma> \<sigma> i" using \<Gamma>\<^sub>Q_block_mem[OF fin] by metis
next
  assume "(p, w) \<in> set (A i) \<union> \<Gamma> \<sigma> i"
  from block_mem_\<Gamma>\<^sub>Q[where A = A and e = e, OF fin this] obtain k
    where k: "blk A \<sigma> i \<le> k" "k < \<iota> A \<sigma> i" "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k = (p, w)" by blast
  have "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, [])" if "k < m" "m \<le> \<iota> A \<sigma> i - 1" for m
    using that k(1,2) by (intro blk_not_e[of i m]) auto
  with k show "0 < \<iota> A \<sigma> i \<and> (\<exists>j \<le> \<iota> A \<sigma> i - 1. \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) j = (p, w)
            \<and> (\<forall>m \<in> {j <.. \<iota> A \<sigma> i - 1}. \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, [])))"
    by (intro conjI exI[of _ k]) auto
qed

text \<open>
  For a predicate of the trace's signature the lookup sees exactly the database; for a
  reserved auxiliary name it sees exactly the inserted events.
\<close>

corollary pred_block_db:
  assumes "p \<noteq> e" "p \<notin> N"
  shows "(0 < \<iota> A \<sigma> i \<and> (\<exists>j \<le> \<iota> A \<sigma> i - 1. \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) j = (p, w)
            \<and> (\<forall>m \<in> {j <.. \<iota> A \<sigma> i - 1}. \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, []))))
    \<longleftrightarrow> (p, w) \<in> \<Gamma> \<sigma> i"
  using pred_block[OF assms(1), of i w] aux_names assms(2) by fastforce

corollary pred_block_aux:
  assumes "p \<in> N"
  shows "(0 < \<iota> A \<sigma> i \<and> (\<exists>j \<le> \<iota> A \<sigma> i - 1. \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) j = (p, w)
            \<and> (\<forall>m \<in> {j <.. \<iota> A \<sigma> i - 1}. \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, []))))
    \<longleftrightarrow> (p, w) \<in> set (A i)"
  using pred_block[of p i w] db_names e_notin_N assms by fastforce

lemma since_block:
  assumes guarded: "\<And>j. Q2 j \<Longrightarrow> \<exists>i'. j = \<iota> A \<sigma> i'"
  shows "(\<exists>j \<le> \<iota> A \<sigma> i. Q2 j \<and> (\<forall>m \<in> {j <.. \<iota> A \<sigma> i}. Q1 m \<or> \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, [])))
    \<longleftrightarrow> (\<exists>i' \<le> i. Q2 (\<iota> A \<sigma> i') \<and> (\<forall>m' \<in> {i' <.. i}. Q1 (\<iota> A \<sigma> m')))"
proof (rule iffI)
  assume "\<exists>j \<le> \<iota> A \<sigma> i. Q2 j \<and> (\<forall>m \<in> {j <.. \<iota> A \<sigma> i}. Q1 m \<or> \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, []))"
  then obtain j where j: "j \<le> \<iota> A \<sigma> i" "Q2 j"
    "\<And>m. j < m \<Longrightarrow> m \<le> \<iota> A \<sigma> i \<Longrightarrow> Q1 m \<or> \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, [])" by auto
  from guarded[OF j(2)] obtain i' where i': "j = \<iota> A \<sigma> i'" by blast
  with j(1) have "i' \<le> i" by (simp add: \<iota>_le_iff)
  moreover have "Q1 (\<iota> A \<sigma> m')" if "i' < m'" "m' \<le> i" for m'
    using j(3)[of "\<iota> A \<sigma> m'"] that i' by (simp add: \<iota>_less_iff \<iota>_le_iff)
  ultimately show "\<exists>i' \<le> i. Q2 (\<iota> A \<sigma> i') \<and> (\<forall>m' \<in> {i' <.. i}. Q1 (\<iota> A \<sigma> m'))"
    using j(2) i' by (intro exI[of _ i']) auto
next
  assume "\<exists>i' \<le> i. Q2 (\<iota> A \<sigma> i') \<and> (\<forall>m' \<in> {i' <.. i}. Q1 (\<iota> A \<sigma> m'))"
  then obtain i' where i': "i' \<le> i" "Q2 (\<iota> A \<sigma> i')"
    "\<And>m'. i' < m' \<Longrightarrow> m' \<le> i \<Longrightarrow> Q1 (\<iota> A \<sigma> m')" by auto
  have "Q1 m \<or> \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, [])" if "\<iota> A \<sigma> i' < m" "m \<le> \<iota> A \<sigma> i" for m
  proof (cases "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m = (e, [])")
    case True
    then obtain m' where "m = \<iota> A \<sigma> m'" using e_pos_iff by blast
    with that i'(3)[of m'] show ?thesis by (simp add: \<iota>_less_iff \<iota>_le_iff)
  qed simp
  with i' show "\<exists>j \<le> \<iota> A \<sigma> i. Q2 j \<and> (\<forall>m \<in> {j <.. \<iota> A \<sigma> i}. Q1 m \<or> \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, []))"
    by (intro exI[of _ "\<iota> A \<sigma> i'"]) (auto simp: \<iota>_le_iff)
qed

end

subsection \<open>Restricted traces\<close>

text \<open>
  Not every QTL trace encodes a sequence of databases.  The restricted traces are
  those that are separated by the fresh nullary event e: separators occur infinitely
  often, timestamps are constant within a block delimited by separators, and no
  event is repeated inside a block.  The encoding gamma produces such traces.
\<close>

definition restricted :: "Formula.name \<Rightarrow> Formula.event qtrace \<Rightarrow> bool" where
  "restricted e \<pi> \<longleftrightarrow>
     (\<forall>k. \<exists>k'\<ge>k. \<Gamma>\<^sub>Q \<pi> k' = (e, []))
   \<and> (\<forall>k. \<Gamma>\<^sub>Q \<pi> k \<noteq> (e, []) \<longrightarrow> \<tau>\<^sub>Q \<pi> k = \<tau>\<^sub>Q \<pi> (Suc k))
   \<and> (\<forall>k k'. k < k' \<longrightarrow> (\<forall>m \<in> {k ..< k'}. \<Gamma>\<^sub>Q \<pi> m \<noteq> (e, [])) \<longrightarrow> \<Gamma>\<^sub>Q \<pi> k \<noteq> \<Gamma>\<^sub>Q \<pi> k')"

context efree begin

lemma not_e_less:
  assumes "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k \<noteq> (e, [])"
  shows "k < \<iota> A \<sigma> (bidx A \<sigma> k)"
proof -
  have "k \<noteq> \<iota> A \<sigma> (bidx A \<sigma> k)" using assms e_pos_iff by blast
  then show ?thesis using bidx_le[of k A \<sigma>] by simp
qed

lemma bidx_Suc_eq:
  assumes "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k \<noteq> (e, [])"
  shows "bidx A \<sigma> (Suc k) = bidx A \<sigma> k"
  using not_e_less[OF assms] bidx_ge[of A \<sigma> k] by (intro bidx_eq) auto

lemma same_block_bidx:
  assumes "k < k'" "\<And>m. k \<le> m \<Longrightarrow> m < k' \<Longrightarrow> \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, [])"
  shows "bidx A \<sigma> k = bidx A \<sigma> k'"
proof (rule ccontr)
  assume "bidx A \<sigma> k \<noteq> bidx A \<sigma> k'"
  with bidx_mono[OF less_imp_le[OF assms(1)], of A \<sigma>] have less: "bidx A \<sigma> k < bidx A \<sigma> k'" by simp
  then obtain a where a: "bidx A \<sigma> k' = Suc a" "bidx A \<sigma> k \<le> a" by (cases "bidx A \<sigma> k'") auto
  have "k \<le> \<iota> A \<sigma> (bidx A \<sigma> k)" by (rule bidx_le)
  moreover have "\<iota> A \<sigma> (bidx A \<sigma> k) \<le> \<iota> A \<sigma> a" using a(2) by (rule \<iota>_mono)
  moreover have "\<iota> A \<sigma> a < k'" using a(1) bidx_ge[of A \<sigma> k'] by (simp add: blk_Suc)
  ultimately show False using assms(2)[of "\<iota> A \<sigma> (bidx A \<sigma> k)"] by simp
qed

lemma restricted_\<gamma>: "restricted e (\<gamma> A e \<sigma>)"
  unfolding restricted_def
proof (intro conjI allI impI ballI)
  fix k show "\<exists>k'\<ge>k. \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k' = (e, [])"
    by (intro exI[of _ "\<iota> A \<sigma> k"]) (simp add: \<iota>_ge)
next
  fix k assume "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k \<noteq> (e, [])"
  then show "\<tau>\<^sub>Q (\<gamma> A e \<sigma>) k = \<tau>\<^sub>Q (\<gamma> A e \<sigma>) (Suc k)"
    by (simp add: \<tau>\<^sub>Q_\<gamma> bidx_Suc_eq)
next
  fix k k' assume kk': "k < k'" and noe: "\<forall>m \<in> {k ..< k'}. \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, [])"
  show "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k \<noteq> \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k'"
  proof (cases "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k' = (e, [])")
    case True
    then show ?thesis using noe kk' by auto
  next
    case False
    let ?i = "bidx A \<sigma> k"
    have i: "bidx A \<sigma> k' = ?i" using kk' noe by (intro same_block_bidx[symmetric]) auto
    have knoe: "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k \<noteq> (e, [])" using noe kk' by auto
    have k: "blk A \<sigma> ?i \<le> k" "k < \<iota> A \<sigma> ?i"
      using bidx_ge[of A \<sigma> k] not_e_less[OF knoe] by auto
    have k': "blk A \<sigma> ?i \<le> k'" "k' < \<iota> A \<sigma> ?i"
      using bidx_ge[of A \<sigma> k'] not_e_less[OF False] i by auto
    have "k - blk A \<sigma> ?i \<noteq> k' - blk A \<sigma> ?i" using kk' k(1) k'(1) by simp
    moreover have "k - blk A \<sigma> ?i < length (blk_list A \<sigma> ?i)"
        "k' - blk A \<sigma> ?i < length (blk_list A \<sigma> ?i)"
      using k k' blk_length[of A \<sigma> ?i] by simp_all
    ultimately show ?thesis
      using blk_dist k k'
      by (simp add: \<Gamma>\<^sub>Q_block nth_eq_iff_index_eq)
  qed
qed

end

subsection \<open>Decoding restricted traces\<close>

text \<open>
  The encoding loses no information: the MFOTL trace can be read back off the
  encoded QTL trace by splitting it at the separators.  Here "sep e pi i" is the
  position of the i-th separator of pi.
\<close>

primrec sep :: "Formula.name \<Rightarrow> Formula.event qtrace \<Rightarrow> nat \<Rightarrow> nat" where
  "sep e \<pi> 0 = (LEAST k. \<Gamma>\<^sub>Q \<pi> k = (e, []))"
| "sep e \<pi> (Suc i) = (LEAST k. sep e \<pi> i < k \<and> \<Gamma>\<^sub>Q \<pi> k = (e, []))"

definition dec_at :: "Formula.name set \<Rightarrow> Formula.name \<Rightarrow> Formula.event qtrace \<Rightarrow> nat \<Rightarrow> (Formula.event set \<times> nat)" where
  "dec_at N e \<pi> i = ({d \<in> {\<Gamma>\<^sub>Q \<pi> k | k. (if i = 0 then 0 else Suc (sep e \<pi> (i - 1))) \<le> k \<and> k < sep e \<pi> i}.
       fst d \<notin> N},
     \<tau>\<^sub>Q \<pi> (sep e \<pi> i))"

definition dec :: "Formula.name set \<Rightarrow> Formula.name \<Rightarrow> Formula.event qtrace \<Rightarrow> Formula.event trace" where
  "dec N e \<pi> = Abs_trace (smap (dec_at N e \<pi>) nats)"

context efree begin

lemma sep_\<gamma>: "sep e (\<gamma> A e \<sigma>) i = \<iota> A \<sigma> i"
proof (induct i)
  case 0
  show ?case
  proof (simp, rule Least_equality)
    show "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) (\<iota> A \<sigma> 0) = (e, [])" by simp
    show "\<iota> A \<sigma> 0 \<le> k" if "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k = (e, [])" for k
      using that e_pos_iff \<iota>_mono[of 0 _ A \<sigma>] by auto
  qed
next
  case (Suc i)
  have "(LEAST k. \<iota> A \<sigma> i < k \<and> \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k = (e, [])) = \<iota> A \<sigma> (Suc i)"
  proof (rule Least_equality)
    show "\<iota> A \<sigma> i < \<iota> A \<sigma> (Suc i) \<and> \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) (\<iota> A \<sigma> (Suc i)) = (e, [])"
      by (simp add: \<iota>_strict_mono)
    show "\<iota> A \<sigma> (Suc i) \<le> k" if "\<iota> A \<sigma> i < k \<and> \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k = (e, [])" for k
      using that e_pos_iff by (auto simp: \<iota>_less_iff \<iota>_le_iff)
  qed
  with Suc show ?case by simp
qed

lemma dec_at_\<gamma>: "dec_at N e (\<gamma> A e \<sigma>) i = (\<Gamma> \<sigma> i, \<tau> \<sigma> i)"
proof -
  have blk: "(if i = 0 then 0 else Suc (sep e (\<gamma> A e \<sigma>) (i - 1))) = blk A \<sigma> i"
    by (cases i) (auto simp: sep_\<gamma> blk_0 blk_Suc)
  have "{\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k | k. blk A \<sigma> i \<le> k \<and> k < \<iota> A \<sigma> i} = set (A i) \<union> \<Gamma> \<sigma> i"
  proof (intro set_eqI iffI)
    fix d assume "d \<in> {\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k | k. blk A \<sigma> i \<le> k \<and> k < \<iota> A \<sigma> i}"
    then show "d \<in> set (A i) \<union> \<Gamma> \<sigma> i"
      using \<Gamma>\<^sub>Q_block_mem[OF fin] by auto
  next
    fix d assume d: "d \<in> set (A i) \<union> \<Gamma> \<sigma> i"
    obtain k where "blk A \<sigma> i \<le> k" "k < \<iota> A \<sigma> i" "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k = d"
      using block_mem_\<Gamma>\<^sub>Q[where A = A and e = e, OF fin d] by blast
    then show "d \<in> {\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k | k. blk A \<sigma> i \<le> k \<and> k < \<iota> A \<sigma> i}"
      by auto
  qed
  moreover have "{d \<in> set (A i) \<union> \<Gamma> \<sigma> i. fst d \<notin> N} = \<Gamma> \<sigma> i"
    using aux_names db_names by fastforce
  ultimately show ?thesis
    by (simp add: dec_at_def blk sep_\<gamma>)
qed

theorem dec_\<gamma>: "dec N e (\<gamma> A e \<sigma>) = \<sigma>"
proof -
  have "smap (dec_at N e (\<gamma> A e \<sigma>)) nats = Rep_trace \<sigma>"
    by (rule stream_eq_iff[THEN iffD2, rule_format])
      (simp add: dec_at_\<gamma> \<Gamma>.rep_eq \<tau>.rep_eq prod_eq_iff)
  then show ?thesis
    by (simp add: dec_def Rep_trace_inverse)
qed

end

subsection \<open>Shifting de Bruijn indices\<close>

text \<open>
  The metric translation below binds auxiliary variables (interval bounds and a
  timestamp) around the recursive translations, so the free de Bruijn indices of the
  latter must be shifted past the new binders.
\<close>

primrec shift_trm :: "nat \<Rightarrow> Formula.trm \<Rightarrow> Formula.trm" where
  "shift_trm n (Formula.Var x) = Formula.Var (if x < n then x else Suc x)"
| "shift_trm n (Formula.Const c) = Formula.Const c"
| "shift_trm n (Formula.Plus t1 t2) = Formula.Plus (shift_trm n t1) (shift_trm n t2)"
| "shift_trm n (Formula.Minus t1 t2) = Formula.Minus (shift_trm n t1) (shift_trm n t2)"
| "shift_trm n (Formula.UMinus t) = Formula.UMinus (shift_trm n t)"
| "shift_trm n (Formula.Mult t1 t2) = Formula.Mult (shift_trm n t1) (shift_trm n t2)"
| "shift_trm n (Formula.Div t1 t2) = Formula.Div (shift_trm n t1) (shift_trm n t2)"
| "shift_trm n (Formula.Mod t1 t2) = Formula.Mod (shift_trm n t1) (shift_trm n t2)"
| "shift_trm n (Formula.F2i t) = Formula.F2i (shift_trm n t)"
| "shift_trm n (Formula.I2f t) = Formula.I2f (shift_trm n t)"

lemma eval_trm_shift_trm:
  "Formula.eval_trm (u @ z # w) (shift_trm (length u) t) = Formula.eval_trm (u @ w) t"
  by (induct t) (auto simp: nth_append nth_Cons')

primrec qshift :: "nat \<Rightarrow> qformula \<Rightarrow> qformula" where
  "qshift n QTT = QTT"
| "qshift n (QRel r t1 t2) = QRel r (shift_trm n t1) (shift_trm n t2)"
| "qshift n (QPred p ts) = QPred p (map (shift_trm n) ts)"
| "qshift n (QNeg \<phi>) = QNeg (qshift n \<phi>)"
| "qshift n (QAnd \<phi> \<psi>) = QAnd (qshift n \<phi>) (qshift n \<psi>)"
| "qshift n (QExists \<phi>) = QExists (qshift (Suc n) \<phi>)"
| "qshift n (QExistsS \<phi>) = QExistsS (qshift (Suc n) \<phi>)"
| "qshift n (QPrev \<phi>) = QPrev (qshift n \<phi>)"
| "qshift n (QSince \<phi> \<psi>) = QSince (qshift n \<phi>) (qshift n \<psi>)"
| "qshift n (QLet p m \<phi> \<psi>) = QLet p m \<phi> (qshift n \<psi>)"

lemma has_rel_qshift[simp]: "has_rel (qshift n \<psi>) = has_rel \<psi>"
  by (induct \<psi> arbitrary: n) auto

lemma gsat_qshift:
  assumes rng: "\<And>m \<psi>. rng (qshift m \<psi>) = rng \<psi>"
  shows "gsat rel rng \<pi> V (u @ z # w) i (qshift (length u) \<psi>) = gsat rel rng \<pi> V (u @ w) i \<psi>"
proof (induct \<psi> arbitrary: u i V)
  case (QRel r t1 t2)
  then show ?case by (simp add: eval_trm_shift_trm)
next
  case (QPred p ts)
  have *: "map (Formula.eval_trm (u @ z # w)) (map (shift_trm (length u)) ts)
      = map (Formula.eval_trm (u @ w)) ts"
    by (simp add: eval_trm_shift_trm)
  show ?case by (simp only: qshift.simps gsat.simps *)
next
  case (QExists \<psi>)
  have "gsat rel rng \<pi> V (za # (u @ z # w)) i (qshift (Suc (length u)) \<psi>)
      = gsat rel rng \<pi> V (za # (u @ w)) i \<psi>" for za
    using QExists.hyps[of V "za # u" i] by simp
  then show ?case by (simp add: rng)
next
  case (QExistsS \<psi>)
  have "gsat rel rng \<pi> V (za # (u @ z # w)) i (qshift (Suc (length u)) \<psi>)
      = gsat rel rng \<pi> V (za # (u @ w)) i \<psi>" for za
    using QExistsS.hyps[of V "za # u" i] by simp
  then show ?case by simp
qed simp_all

lemma qsat_qshift0: "qsat \<pi> V (z # v) i (qshift 0 \<psi>) = qsat \<pi> V v i \<psi>"
  using gsat_qshift[of dom_rng dom_rel \<pi> V "[]" z v i \<psi>] by simp

subsection \<open>Encoding intervals as data\<close>

text \<open>
  QTL has no arithmetic, so a metric constraint "tau i - tau j in I" cannot be
  evaluated by the policy alone.  Instead the trace converter computes, at every
  time-point i and for every interval I of the policy, the two thresholds between
  which the timestamp of a past time-point j has to lie, and inserts them as data:
  gamma's auxiliary events carry the timestamp itself (predicate tn) and, per
  interval, the two thresholds (predicate bn).  The interval is identified by its
  endpoints, which are part of the event, so a single predicate name serves all
  intervals; an infinite right endpoint is encoded by a non-numeric marker and its
  threshold as 0, which is below every timestamp.  All arithmetic happens in the
  converter, over the integers, so no truncation cases arise.
\<close>

definition lft_enc :: "\<I> \<Rightarrow> event_data" where
  "lft_enc I = EInt (of_nat (left I))"

definition rgt_enc :: "\<I> \<Rightarrow> event_data" where
  "rgt_enc I = (case right I of \<infinity> \<Rightarrow> EString (STR ''inf'') | enat b \<Rightarrow> EInt (of_nat b))"

definition lo_val :: "\<I> \<Rightarrow> nat \<Rightarrow> event_data" where
  "lo_val I t = EInt (of_nat t - of_nat (left I))"

definition hi_val :: "\<I> \<Rightarrow> nat \<Rightarrow> event_data" where
  "hi_val I t = (case right I of \<infinity> \<Rightarrow> EInt 0 | enat b \<Rightarrow> EInt (of_nat t - of_nat b))"

definition bnd_enc :: "\<I> \<Rightarrow> nat \<Rightarrow> event_data list" where
  "bnd_enc I t = [lft_enc I, rgt_enc I, lo_val I t, hi_val I t]"

lemma ivl_eqI: "left I = left I' \<Longrightarrow> right I = right I' \<Longrightarrow> I = I'"
  by transfer (auto simp: prod_eq_iff)

lemma lft_rgt_enc_inj:
  assumes "lft_enc I = lft_enc I'" "rgt_enc I = rgt_enc I'"
  shows "I = I'"
proof (rule ivl_eqI)
  show "left I = left I'"
    using assms(1) by (simp add: lft_enc_def)
  show "right I = right I'"
    using assms(2) by (auto simp: rgt_enc_def split: enat.splits)
qed

lemma bnd_enc_eq_iff: "bnd_enc I t = bnd_enc I' t \<longleftrightarrow> I = I'"
  by (auto simp: bnd_enc_def dest: lft_rgt_enc_inj)

lemma mem_encoded:
  assumes "tj \<le> ti"
  shows "(hi_val I ti \<le> EInt (of_nat tj) \<and> EInt (of_nat tj) \<le> lo_val I ti)
    \<longleftrightarrow> mem (ti - tj) I"
proof (cases "right I")
  case infinity
  then show ?thesis using assms
    by (auto simp: hi_val_def lo_val_def le_diff_eq le_diff_conv2 simp flip: of_nat_add)
next
  case (enat b)
  then show ?thesis using assms
    by (auto simp: hi_val_def lo_val_def le_diff_eq diff_le_eq le_diff_conv le_diff_conv2
        simp flip: of_nat_add)
qed

text \<open>The intervals of the metric operators of a formula, other than [0, oo).\<close>

fun ivls :: "Formula.formula \<Rightarrow> \<I> set" where
  "ivls (Formula.Neg \<phi>) = ivls \<phi>"
| "ivls (Formula.Or \<phi> \<psi>) = ivls \<phi> \<union> ivls \<psi>"
| "ivls (Formula.And \<phi> \<psi>) = ivls \<phi> \<union> ivls \<psi>"
| "ivls (Formula.Exists \<phi>) = ivls \<phi>"
| "ivls (Formula.Prev I \<phi>) = (if I = all then {} else {I}) \<union> ivls \<phi>"
| "ivls (Formula.Since \<phi> I \<psi>) = (if I = all then {} else {I}) \<union> ivls \<phi> \<union> ivls \<psi>"
| "ivls _ = {}"

lemma finite_ivls: "finite (ivls \<phi>)"
  by (induct \<phi>) auto

subsection \<open>The formula translation\<close>

text \<open>
  The translation rho of the appendix, with the definitions
  "P(x) := e() AND Prev ((NOT e()) S p(x))" inlined and with the clause for negation
  corrected (see the introduction).
\<close>

abbreviation Ev :: "Formula.name \<Rightarrow> qformula" where "Ev e \<equiv> QPred e []"

abbreviation lookup :: "Formula.name \<Rightarrow> Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> qformula" where
  "lookup e p ts \<equiv> QAnd (Ev e) (QPrev (QSince (QNeg (Ev e)) (QPred p ts)))"

text \<open>
  At a separator position, with the interval thresholds h and l bound to de Bruijn
  indices 1 and 2, the following formula states that the timestamp of the current
  block lies between the thresholds.
\<close>

definition ts_between :: "Formula.name \<Rightarrow> Formula.name \<Rightarrow> qformula" where
  "ts_between e tn = QExists (QAnd (lookup e tn [Formula.Var 0])
     (QAnd (QLessEq (Formula.Var 1) (Formula.Var 0)) (QLessEq (Formula.Var 0) (Formula.Var 2))))"

fun \<rho> :: "Formula.name \<Rightarrow> Formula.name \<Rightarrow> Formula.name \<Rightarrow> Formula.formula \<Rightarrow> qformula" where
  "\<rho> e tn bn (Formula.Pred p ts) = QAnd (Ev e) (QPrev (QSince (QNeg (Ev e)) (QPred p ts)))"
| "\<rho> e tn bn (Formula.Eq t1 t2) = QAnd (Ev e) (QEq t1 t2)"
| "\<rho> e tn bn (Formula.Less t1 t2) = QAnd (Ev e) (QLess t1 t2)"
| "\<rho> e tn bn (Formula.LessEq t1 t2) = QAnd (Ev e) (QLessEq t1 t2)"
| "\<rho> e tn bn (Formula.Neg \<phi>) = QAnd (Ev e) (QNeg (\<rho> e tn bn \<phi>))"
| "\<rho> e tn bn (Formula.Or \<phi> \<psi>) = QOr (\<rho> e tn bn \<phi>) (\<rho> e tn bn \<psi>)"
| "\<rho> e tn bn (Formula.And \<phi> \<psi>) = QAnd (\<rho> e tn bn \<phi>) (\<rho> e tn bn \<psi>)"
| "\<rho> e tn bn (Formula.Exists \<phi>) = QExists (\<rho> e tn bn \<phi>)"
| "\<rho> e tn bn (Formula.Prev I \<phi>) = (if I = all
     then QAnd (Ev e) (QPrev (QSince (QNeg (Ev e)) (\<rho> e tn bn \<phi>)))
     else QAnd (Ev e) (QExists (QExists (QAnd
       (lookup e bn [Formula.Const (lft_enc I), Formula.Const (rgt_enc I),
          Formula.Var 1, Formula.Var 0])
       (QPrev (QSince (QNeg (Ev e))
          (QAnd (qshift 0 (qshift 0 (\<rho> e tn bn \<phi>))) (ts_between e tn))))))))"
| "\<rho> e tn bn (Formula.Since \<phi> I \<psi>) = (if I = all
     then QAnd (Ev e) (QSince (QOr (\<rho> e tn bn \<phi>) (QNeg (Ev e))) (\<rho> e tn bn \<psi>))
     else QAnd (Ev e) (QExists (QExists (QAnd
       (lookup e bn [Formula.Const (lft_enc I), Formula.Const (rgt_enc I),
          Formula.Var 1, Formula.Var 0])
       (QSince (QOr (qshift 0 (qshift 0 (\<rho> e tn bn \<phi>))) (QNeg (Ev e)))
          (QAnd (qshift 0 (qshift 0 (\<rho> e tn bn \<psi>))) (ts_between e tn)))))))"
| "\<rho> e tn bn _ = undefined"

lemma qsat_Ev[simp]: "qsat \<pi> Map.empty v k (Ev e) = (\<Gamma>\<^sub>Q \<pi> k = (e, []))"
  by simp

lemma \<rho>_guarded: "supported \<phi> \<Longrightarrow> \<Gamma>\<^sub>Q \<pi> k \<noteq> (e, []) \<Longrightarrow> \<not> qsat \<pi> Map.empty v k (\<rho> e tn bn \<phi>)"
  by (induct \<phi> arbitrary: v) auto

context efree begin

lemma guarded_\<iota>:
  assumes "supported \<phi>" "qsat (\<gamma> A e \<sigma>) Map.empty v j (\<rho> e tn bn \<phi>)"
  shows "\<exists>i'. j = \<iota> A \<sigma> i'"
proof -
  have "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) j = (e, [])"
    using \<rho>_guarded[OF assms(1), of "\<gamma> A e \<sigma>" j e v] assms(2) by blast
  then show ?thesis using e_pos_iff by blast
qed

lemma ts_between_guarded:
  "qsat (\<gamma> A e \<sigma>) Map.empty v' k (ts_between e tn) \<Longrightarrow> \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k = (e, [])"
  by (auto simp: ts_between_def)

lemma qsat_lookup_aux:
  assumes "p \<in> N"
  shows "qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> i) (lookup e p ts)
    \<longleftrightarrow> (p, map (Formula.eval_trm v) ts) \<in> set (A i)"
  using pred_block_aux[OF assms, of i "map (Formula.eval_trm v) ts"] by simp

lemma ts_between_sat:
  assumes tn: "tn \<in> N"
    and TS: "\<And>j w. ((tn, w) \<in> set (A j)) = (w = [EInt (of_nat (\<tau> \<sigma> j))])"
  shows "qsat (\<gamma> A e \<sigma>) Map.empty (zh # zl # v) (\<iota> A \<sigma> j) (ts_between e tn)
    \<longleftrightarrow> zh \<le> EInt (of_nat (\<tau> \<sigma> j)) \<and> EInt (of_nat (\<tau> \<sigma> j)) \<le> zl"
proof -
  have "qsat (\<gamma> A e \<sigma>) Map.empty (zt # zh # zl # v) (\<iota> A \<sigma> j) (lookup e tn [Formula.Var 0])
      \<longleftrightarrow> zt = EInt (of_nat (\<tau> \<sigma> j))" for zt
    using qsat_lookup_aux[OF tn, of "zt # zh # zl # v" j "[Formula.Var 0]"] by (simp add: TS)
  then show ?thesis by (auto simp: ts_between_def)
qed

lemma bnd_lookup:
  assumes bn: "bn \<in> N"
    and BND: "\<And>j w. ((bn, w) \<in> set (A j)) = (\<exists>I \<in> IS. w = bnd_enc I (\<tau> \<sigma> j))"
    and I: "I \<in> IS"
  shows "qsat (\<gamma> A e \<sigma>) Map.empty (zh # zl # v) (\<iota> A \<sigma> i)
      (lookup e bn [Formula.Const (lft_enc I), Formula.Const (rgt_enc I),
         Formula.Var 1, Formula.Var 0])
    \<longleftrightarrow> zl = lo_val I (\<tau> \<sigma> i) \<and> zh = hi_val I (\<tau> \<sigma> i)"
proof -
  have "((bn, [lft_enc I, rgt_enc I, zl, zh]) \<in> set (A i))
      \<longleftrightarrow> (zl = lo_val I (\<tau> \<sigma> i) \<and> zh = hi_val I (\<tau> \<sigma> i))"
  proof
    assume "(bn, [lft_enc I, rgt_enc I, zl, zh]) \<in> set (A i)"
    then obtain I' where "I' \<in> IS" and *: "[lft_enc I, rgt_enc I, zl, zh] = bnd_enc I' (\<tau> \<sigma> i)"
      using BND by auto
    then have "I' = I" using lft_rgt_enc_inj[of I I'] by (auto simp: bnd_enc_def)
    with * show "zl = lo_val I (\<tau> \<sigma> i) \<and> zh = hi_val I (\<tau> \<sigma> i)" by (simp add: bnd_enc_def)
  next
    assume "zl = lo_val I (\<tau> \<sigma> i) \<and> zh = hi_val I (\<tau> \<sigma> i)"
    then show "(bn, [lft_enc I, rgt_enc I, zl, zh]) \<in> set (A i)"
      using I by (auto simp: BND bnd_enc_def)
  qed
  then show ?thesis
    using qsat_lookup_aux[OF bn, of "zh # zl # v" i
      "[Formula.Const (lft_enc I), Formula.Const (rgt_enc I), Formula.Var 1, Formula.Var 0]"]
    by simp
qed

theorem \<rho>_correct:
  assumes AUX: "IS = {} \<or> (tn \<in> N \<and> bn \<in> N \<and>
      (\<forall>j w. ((tn, w) \<in> set (A j)) = (w = [EInt (of_nat (\<tau> \<sigma> j))])) \<and>
      (\<forall>j w. ((bn, w) \<in> set (A j)) = (\<exists>I \<in> IS. w = bnd_enc I (\<tau> \<sigma> j))))"
  shows "supported \<phi> \<Longrightarrow> e \<notin> preds \<phi> \<Longrightarrow> \<forall>p \<in> preds \<phi>. p \<notin> N \<Longrightarrow> ivls \<phi> \<subseteq> IS \<Longrightarrow>
    qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> i) (\<rho> e tn bn \<phi>) \<longleftrightarrow> Formula.sat \<sigma> Map.empty v i \<phi>"
proof (induct \<phi> arbitrary: v i)
  case (Pred p ts)
  then have ne: "p \<noteq> e" and nN: "p \<notin> N" by auto
  have "qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> i) (\<rho> e tn bn (Formula.Pred p ts)) \<longleftrightarrow>
    (0 < \<iota> A \<sigma> i \<and> (\<exists>j \<le> \<iota> A \<sigma> i - 1. \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) j = (p, map (Formula.eval_trm v) ts) \<and>
       (\<forall>m \<in> {j <.. \<iota> A \<sigma> i - 1}. \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, []))))"
    by simp
  also have "\<dots> \<longleftrightarrow> (p, map (Formula.eval_trm v) ts) \<in> \<Gamma> \<sigma> i"
    by (rule pred_block_db[OF ne nN])
  finally show ?case by simp
next
  case (Prev I \<phi>)
  from Prev.prems have sup: "supported \<phi>" and pr: "e \<notin> preds \<phi>"
    and prN: "\<forall>p \<in> preds \<phi>. p \<notin> N" and prI: "ivls \<phi> \<subseteq> IS" by (auto split: if_splits)
  show ?case
  proof (cases "I = all")
    case True
    have "qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> i) (\<rho> e tn bn (Formula.Prev I \<phi>)) \<longleftrightarrow>
      (0 < \<iota> A \<sigma> i \<and> (\<exists>j \<le> \<iota> A \<sigma> i - 1. qsat (\<gamma> A e \<sigma>) Map.empty v j (\<rho> e tn bn \<phi>) \<and>
         (\<forall>m \<in> {j <.. \<iota> A \<sigma> i - 1}. \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, []))))"
      using True by simp
    also have "\<dots> \<longleftrightarrow> (0 < i \<and> qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> (i - 1)) (\<rho> e tn bn \<phi>))"
      by (rule prev_block) (rule guarded_\<iota>[OF sup])
    also have "\<dots> \<longleftrightarrow> Formula.sat \<sigma> Map.empty v i (Formula.Prev I \<phi>)"
      using Prev.hyps[OF sup pr prN prI] True by (simp split: nat.split)
    finally show ?thesis .
  next
    case False
    with Prev.prems have Imem: "I \<in> IS" by auto
    then have "IS \<noteq> {}" by auto
    with AUX have tn: "tn \<in> N" and bn: "bn \<in> N"
      and TS: "\<And>j w. ((tn, w) \<in> set (A j)) = (w = [EInt (of_nat (\<tau> \<sigma> j))])"
      and BND: "\<And>j w. ((bn, w) \<in> set (A j)) = (\<exists>I \<in> IS. w = bnd_enc I (\<tau> \<sigma> j))"
      by auto
    let ?lo = "lo_val I (\<tau> \<sigma> i)" and ?hi = "hi_val I (\<tau> \<sigma> i)"
    let ?body = "QAnd (qshift 0 (qshift 0 (\<rho> e tn bn \<phi>))) (ts_between e tn)"
    have grd: "\<And>v' j. qsat (\<gamma> A e \<sigma>) Map.empty v' j ?body \<Longrightarrow> \<exists>i'. j = \<iota> A \<sigma> i'"
      using ts_between_guarded e_pos_iff by fastforce
    have body: "qsat (\<gamma> A e \<sigma>) Map.empty (?hi # ?lo # v) (\<iota> A \<sigma> j) ?body
        \<longleftrightarrow> (qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> j) (\<rho> e tn bn \<phi>) \<and> mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I)"
      if "j \<le> i" for j
      by (simp add: qsat_qshift0 ts_between_sat[OF tn TS]
          mem_encoded[OF \<tau>_mono[OF that], of I])
    have "qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> i) (\<rho> e tn bn (Formula.Prev I \<phi>))
      \<longleftrightarrow> (\<exists>zl zh. (zl = ?lo \<and> zh = ?hi) \<and>
          (0 < \<iota> A \<sigma> i \<and> (\<exists>j \<le> \<iota> A \<sigma> i - 1.
             qsat (\<gamma> A e \<sigma>) Map.empty (zh # zl # v) j ?body \<and>
             (\<forall>m \<in> {j <.. \<iota> A \<sigma> i - 1}. \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, [])))))"
      using False bnd_lookup[OF bn BND Imem] by simp
    also have "\<dots> \<longleftrightarrow> (0 < \<iota> A \<sigma> i \<and> (\<exists>j \<le> \<iota> A \<sigma> i - 1.
        qsat (\<gamma> A e \<sigma>) Map.empty (?hi # ?lo # v) j ?body \<and>
        (\<forall>m \<in> {j <.. \<iota> A \<sigma> i - 1}. \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, []))))"
      by auto
    also have "\<dots> \<longleftrightarrow> (0 < i \<and> qsat (\<gamma> A e \<sigma>) Map.empty (?hi # ?lo # v) (\<iota> A \<sigma> (i - 1)) ?body)"
      by (rule prev_block) (rule grd)
    also have "\<dots> \<longleftrightarrow> (0 < i \<and> qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> (i - 1)) (\<rho> e tn bn \<phi>) \<and>
        mem (\<tau> \<sigma> i - \<tau> \<sigma> (i - 1)) I)"
      using body[of "i - 1"] by auto
    also have "\<dots> \<longleftrightarrow> Formula.sat \<sigma> Map.empty v i (Formula.Prev I \<phi>)"
      using Prev.hyps[OF sup pr prN prI] by (auto split: nat.split)
    finally show ?thesis .
  qed
next
  case (Since \<phi> I \<psi>)
  from Since.prems have sup1: "supported \<phi>" and sup2: "supported \<psi>"
    and pr1: "e \<notin> preds \<phi>" and pr2: "e \<notin> preds \<psi>"
    and pr1N: "\<forall>p \<in> preds \<phi>. p \<notin> N" and pr2N: "\<forall>p \<in> preds \<psi>. p \<notin> N"
    and pr1I: "ivls \<phi> \<subseteq> IS" and pr2I: "ivls \<psi> \<subseteq> IS" by (auto split: if_splits)
  show ?case
  proof (cases "I = all")
    case True
    have "qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> i) (\<rho> e tn bn (Formula.Since \<phi> I \<psi>)) \<longleftrightarrow>
      (\<exists>j \<le> \<iota> A \<sigma> i. qsat (\<gamma> A e \<sigma>) Map.empty v j (\<rho> e tn bn \<psi>) \<and>
        (\<forall>m \<in> {j <.. \<iota> A \<sigma> i}. qsat (\<gamma> A e \<sigma>) Map.empty v m (\<rho> e tn bn \<phi>) \<or>
           \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, [])))"
      using True by simp
    also have "\<dots> \<longleftrightarrow> (\<exists>i' \<le> i. qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> i') (\<rho> e tn bn \<psi>) \<and>
        (\<forall>m' \<in> {i' <.. i}. qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> m') (\<rho> e tn bn \<phi>)))"
      by (rule since_block) (rule guarded_\<iota>[OF sup2])
    also have "\<dots> \<longleftrightarrow> Formula.sat \<sigma> Map.empty v i (Formula.Since \<phi> I \<psi>)"
      using Since.hyps(1)[OF sup1 pr1 pr1N pr1I] Since.hyps(2)[OF sup2 pr2 pr2N pr2I] True
      by simp
    finally show ?thesis .
  next
    case False
    with Since.prems have Imem: "I \<in> IS" by auto
    then have "IS \<noteq> {}" by auto
    with AUX have tn: "tn \<in> N" and bn: "bn \<in> N"
      and TS: "\<And>j w. ((tn, w) \<in> set (A j)) = (w = [EInt (of_nat (\<tau> \<sigma> j))])"
      and BND: "\<And>j w. ((bn, w) \<in> set (A j)) = (\<exists>I \<in> IS. w = bnd_enc I (\<tau> \<sigma> j))"
      by auto
    let ?lo = "lo_val I (\<tau> \<sigma> i)" and ?hi = "hi_val I (\<tau> \<sigma> i)"
    let ?bodyl = "qshift 0 (qshift 0 (\<rho> e tn bn \<phi>))"
    let ?body = "QAnd (qshift 0 (qshift 0 (\<rho> e tn bn \<psi>))) (ts_between e tn)"
    have grd: "\<And>v' j. qsat (\<gamma> A e \<sigma>) Map.empty v' j ?body \<Longrightarrow> \<exists>i'. j = \<iota> A \<sigma> i'"
      using ts_between_guarded e_pos_iff by fastforce
    have body: "qsat (\<gamma> A e \<sigma>) Map.empty (?hi # ?lo # v) (\<iota> A \<sigma> j) ?body
        \<longleftrightarrow> (qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> j) (\<rho> e tn bn \<psi>) \<and> mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I)"
      if "j \<le> i" for j
      by (simp add: qsat_qshift0 ts_between_sat[OF tn TS]
          mem_encoded[OF \<tau>_mono[OF that], of I])
    have "qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> i) (\<rho> e tn bn (Formula.Since \<phi> I \<psi>))
      \<longleftrightarrow> (\<exists>zl zh. (zl = ?lo \<and> zh = ?hi) \<and>
          (\<exists>j \<le> \<iota> A \<sigma> i. qsat (\<gamma> A e \<sigma>) Map.empty (zh # zl # v) j ?body \<and>
            (\<forall>m \<in> {j <.. \<iota> A \<sigma> i}. qsat (\<gamma> A e \<sigma>) Map.empty (zh # zl # v) m ?bodyl \<or>
               \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, []))))"
      using False bnd_lookup[OF bn BND Imem] by simp
    also have "\<dots> \<longleftrightarrow> (\<exists>j \<le> \<iota> A \<sigma> i. qsat (\<gamma> A e \<sigma>) Map.empty (?hi # ?lo # v) j ?body \<and>
        (\<forall>m \<in> {j <.. \<iota> A \<sigma> i}. qsat (\<gamma> A e \<sigma>) Map.empty (?hi # ?lo # v) m ?bodyl \<or>
           \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) m \<noteq> (e, [])))"
      by auto
    also have "\<dots> \<longleftrightarrow> (\<exists>i' \<le> i. qsat (\<gamma> A e \<sigma>) Map.empty (?hi # ?lo # v) (\<iota> A \<sigma> i') ?body \<and>
        (\<forall>m' \<in> {i' <.. i}. qsat (\<gamma> A e \<sigma>) Map.empty (?hi # ?lo # v) (\<iota> A \<sigma> m') ?bodyl))"
      by (rule since_block) (rule grd)
    also have "\<dots> \<longleftrightarrow> (\<exists>i' \<le> i. (qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> i') (\<rho> e tn bn \<psi>) \<and>
        mem (\<tau> \<sigma> i - \<tau> \<sigma> i') I) \<and>
        (\<forall>m' \<in> {i' <.. i}. qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> m') (\<rho> e tn bn \<phi>)))"
      using body by (auto simp: qsat_qshift0)
    also have "\<dots> \<longleftrightarrow> Formula.sat \<sigma> Map.empty v i (Formula.Since \<phi> I \<psi>)"
      using Since.hyps(1)[OF sup1 pr1 pr1N pr1I] Since.hyps(2)[OF sup2 pr2 pr2N pr2I]
      by auto
    finally show ?thesis .
  qed
qed simp_all

corollary \<rho>_correct_nonmetric:
  assumes "supported \<phi>" "e \<notin> preds \<phi>" "\<forall>p \<in> preds \<phi>. p \<notin> N" "ivls \<phi> = {}"
  shows "qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> i) (\<rho> e tn bn \<phi>) \<longleftrightarrow> Formula.sat \<sigma> Map.empty v i \<phi>"
  using \<rho>_correct[of "{}" tn bn \<phi> v i] assms by auto

text \<open>
  Spelling out the position map, this is Theorem 1 as stated in the appendix.
\<close>

corollary \<rho>_correct_card:
  assumes AUX: "IS = {} \<or> (tn \<in> N \<and> bn \<in> N \<and>
      (\<forall>j w. ((tn, w) \<in> set (A j)) = (w = [EInt (of_nat (\<tau> \<sigma> j))])) \<and>
      (\<forall>j w. ((bn, w) \<in> set (A j)) = (\<exists>I \<in> IS. w = bnd_enc I (\<tau> \<sigma> j))))"
  shows "supported \<phi> \<Longrightarrow> e \<notin> preds \<phi> \<Longrightarrow> \<forall>p \<in> preds \<phi>. p \<notin> N \<Longrightarrow> ivls \<phi> \<subseteq> IS \<Longrightarrow>
    qsat (\<gamma> A e \<sigma>) Map.empty v (i + (\<Sum>j\<le>i. length (A j) + card (\<Gamma> \<sigma> j))) (\<rho> e tn bn \<phi>)
      \<longleftrightarrow> Formula.sat \<sigma> Map.empty v i \<phi>"
  using \<rho>_correct[OF AUX, of \<phi> v i] by (simp add: \<iota>_card[OF fin, symmetric])

end

text \<open>
  The canonical instantiation of gamma's auxiliary events for a metric policy: every
  block carries the timestamp event and one bounds event per interval of the policy.
  The resulting correctness statement assumes only that the two auxiliary predicate
  names are fresh -- for the policy, for the trace's signature, and for each other.
\<close>

definition ivl_aux :: "Formula.name \<Rightarrow> Formula.name \<Rightarrow> \<I> list \<Rightarrow> Formula.trace \<Rightarrow>
    nat \<Rightarrow> Formula.event list" where
  "ivl_aux tn bn Is \<sigma> = (\<lambda>i. (tn, [EInt (of_nat (\<tau> \<sigma> i))]) #
     map (\<lambda>I. (bn, bnd_enc I (\<tau> \<sigma> i))) Is)"

theorem \<rho>_correct_ivl_aux:
  assumes \<phi>: "supported \<phi>" "e \<notin> preds \<phi>" "tn \<notin> preds \<phi>" "bn \<notin> preds \<phi>"
    and names: "e \<noteq> tn" "e \<noteq> bn" "tn \<noteq> bn"
    and \<sigma>: "\<And>i. finite (\<Gamma> \<sigma> i)" "\<And>i. (e, []) \<notin> \<Gamma> \<sigma> i"
      "\<And>i p w. (p, w) \<in> \<Gamma> \<sigma> i \<Longrightarrow> p \<noteq> tn \<and> p \<noteq> bn"
    and Is: "set Is = ivls \<phi>" "distinct Is"
  shows "qsat (\<gamma> (ivl_aux tn bn Is \<sigma>) e \<sigma>) Map.empty v (\<iota> (ivl_aux tn bn Is \<sigma>) \<sigma> i)
      (\<rho> e tn bn \<phi>)
    \<longleftrightarrow> Formula.sat \<sigma> Map.empty v i \<phi>"
proof -
  have db: "fst d \<notin> {tn, bn}" if "d \<in> \<Gamma> \<sigma> i" for d i
    using \<sigma>(3)[of "fst d" "snd d" i] that by auto
  interpret efree e "{tn, bn}" "ivl_aux tn bn Is \<sigma>" \<sigma>
    using \<sigma>(1,2) names db
    by unfold_locales
      (auto simp: ivl_aux_def distinct_map bnd_enc_eq_iff inj_on_def Is(2))
  have TS: "((tn, w) \<in> set (ivl_aux tn bn Is \<sigma> j)) = (w = [EInt (of_nat (\<tau> \<sigma> j))])" for j w
    using names(3) by (auto simp: ivl_aux_def)
  have BND: "((bn, w) \<in> set (ivl_aux tn bn Is \<sigma> j)) = (\<exists>I \<in> ivls \<phi>. w = bnd_enc I (\<tau> \<sigma> j))"
    for j w
    using names(3) Is(1) by (auto simp: ivl_aux_def)
  have AUX: "ivls \<phi> = {} \<or> (tn \<in> {tn, bn} \<and> bn \<in> {tn, bn} \<and>
      (\<forall>j w. ((tn, w) \<in> set (ivl_aux tn bn Is \<sigma> j)) = (w = [EInt (of_nat (\<tau> \<sigma> j))])) \<and>
      (\<forall>j w. ((bn, w) \<in> set (ivl_aux tn bn Is \<sigma> j)) = (\<exists>I \<in> ivls \<phi>. w = bnd_enc I (\<tau> \<sigma> j))))"
    using TS BND by auto
  show ?thesis
    by (rule \<rho>_correct[OF AUX \<phi>(1,2) _ subset_refl]) (use \<phi>(3,4) in auto)
qed

subsection \<open>The translation using QTL definitions\<close>

text \<open>
  The appendix defines the translation as "rho(phi) where P(x) := e() AND
  Prev ((NOT e()) S p(x))" for all p in the signature.  Below, sig is the signature
  (a list of predicate names with their arities) and P is the injective renaming of
  predicate names used for the definitions.  The theorem T_correct is Theorem 1 in
  its original formulation, for the corrected translation of negation.
\<close>

definition qbody :: "Formula.name \<Rightarrow> Formula.name \<Rightarrow> nat \<Rightarrow> qformula" where
  "qbody e p n = QAnd (Ev e) (QPrev (QSince (QNeg (Ev e)) (QPred p (map Formula.Var [0 ..< n]))))"

fun \<rho>\<^sub>P :: "Formula.name \<Rightarrow> Formula.name \<Rightarrow> Formula.name \<Rightarrow> (Formula.name \<Rightarrow> Formula.name) \<Rightarrow> Formula.formula \<Rightarrow> qformula" where
  "\<rho>\<^sub>P e tn bn P (Formula.Pred p ts) = QPred (P p) ts"
| "\<rho>\<^sub>P e tn bn P (Formula.Eq t1 t2) = QAnd (Ev e) (QEq t1 t2)"
| "\<rho>\<^sub>P e tn bn P (Formula.Less t1 t2) = QAnd (Ev e) (QLess t1 t2)"
| "\<rho>\<^sub>P e tn bn P (Formula.LessEq t1 t2) = QAnd (Ev e) (QLessEq t1 t2)"
| "\<rho>\<^sub>P e tn bn P (Formula.Neg \<phi>) = QAnd (Ev e) (QNeg (\<rho>\<^sub>P e tn bn P \<phi>))"
| "\<rho>\<^sub>P e tn bn P (Formula.Or \<phi> \<psi>) = QOr (\<rho>\<^sub>P e tn bn P \<phi>) (\<rho>\<^sub>P e tn bn P \<psi>)"
| "\<rho>\<^sub>P e tn bn P (Formula.And \<phi> \<psi>) = QAnd (\<rho>\<^sub>P e tn bn P \<phi>) (\<rho>\<^sub>P e tn bn P \<psi>)"
| "\<rho>\<^sub>P e tn bn P (Formula.Exists \<phi>) = QExists (\<rho>\<^sub>P e tn bn P \<phi>)"
| "\<rho>\<^sub>P e tn bn P (Formula.Prev I \<phi>) = (if I = all
     then QAnd (Ev e) (QPrev (QSince (QNeg (Ev e)) (\<rho>\<^sub>P e tn bn P \<phi>)))
     else QAnd (Ev e) (QExists (QExists (QAnd
       (lookup e bn [Formula.Const (lft_enc I), Formula.Const (rgt_enc I),
          Formula.Var 1, Formula.Var 0])
       (QPrev (QSince (QNeg (Ev e))
          (QAnd (qshift 0 (qshift 0 (\<rho>\<^sub>P e tn bn P \<phi>))) (ts_between e tn))))))))"
| "\<rho>\<^sub>P e tn bn P (Formula.Since \<phi> I \<psi>) = (if I = all
     then QAnd (Ev e) (QSince (QOr (\<rho>\<^sub>P e tn bn P \<phi>) (QNeg (Ev e))) (\<rho>\<^sub>P e tn bn P \<psi>))
     else QAnd (Ev e) (QExists (QExists (QAnd
       (lookup e bn [Formula.Const (lft_enc I), Formula.Const (rgt_enc I),
          Formula.Var 1, Formula.Var 0])
       (QSince (QOr (qshift 0 (qshift 0 (\<rho>\<^sub>P e tn bn P \<phi>))) (QNeg (Ev e)))
          (QAnd (qshift 0 (qshift 0 (\<rho>\<^sub>P e tn bn P \<psi>))) (ts_between e tn)))))))"
| "\<rho>\<^sub>P e tn bn P _ = undefined"

definition T :: "Formula.name \<Rightarrow> Formula.name \<Rightarrow> Formula.name \<Rightarrow> (Formula.name \<Rightarrow> Formula.name) \<Rightarrow> (Formula.name \<times> nat) list \<Rightarrow> Formula.formula \<Rightarrow> qformula" where
  "T e tn bn P sig \<phi> = foldr (\<lambda>(p, n) \<psi>. QLet (P p) n (qbody e p n) \<psi>) sig (\<rho>\<^sub>P e tn bn P \<phi>)"

fun wf_arity :: "(Formula.name \<rightharpoonup> nat) \<Rightarrow> Formula.formula \<Rightarrow> bool" where
  "wf_arity ar (Formula.Pred p ts) = (ar p = Some (length ts))"
| "wf_arity ar (Formula.Eq t1 t2) = True"
| "wf_arity ar (Formula.Neg \<phi>) = wf_arity ar \<phi>"
| "wf_arity ar (Formula.Or \<phi> \<psi>) = (wf_arity ar \<phi> \<and> wf_arity ar \<psi>)"
| "wf_arity ar (Formula.And \<phi> \<psi>) = (wf_arity ar \<phi> \<and> wf_arity ar \<psi>)"
| "wf_arity ar (Formula.Exists \<phi>) = wf_arity ar \<phi>"
| "wf_arity ar (Formula.Prev I \<phi>) = wf_arity ar \<phi>"
| "wf_arity ar (Formula.Since \<phi> I \<psi>) = (wf_arity ar \<phi> \<and> wf_arity ar \<psi>)"
| "wf_arity ar _ = True"

definition Vsig :: "Formula.event qtrace \<Rightarrow> Formula.name \<Rightarrow> (Formula.name \<Rightarrow> Formula.name) \<Rightarrow> (Formula.name \<times> nat) list \<Rightarrow>
    (Formula.name \<rightharpoonup> nat \<Rightarrow> event_data list set)" where
  "Vsig \<pi> e P sig q = (if q \<in> range P then
     (case map_of sig (inv P q) of None \<Rightarrow> None
      | Some n \<Rightarrow> Some (\<lambda>k. {w. length w = n \<and> qsat \<pi> Map.empty w k (qbody e (inv P q) n)}))
     else None)"

lemma Vsig_notin[simp]: "q \<notin> range P \<Longrightarrow> Vsig \<pi> e P sig q = None"
  by (simp add: Vsig_def)

lemma Vsig_Nil[simp]: "Vsig \<pi> e P [] = Map.empty"
  by (rule ext) (simp add: Vsig_def)

lemma Vsig_P_None: "inj P \<Longrightarrow> map_of sig p = None \<Longrightarrow> Vsig \<pi> e P sig (P p) = None"
  by (simp add: Vsig_def)

lemma Vsig_P_Some: "inj P \<Longrightarrow> map_of sig p = Some n \<Longrightarrow>
  Vsig \<pi> e P sig (P p) = Some (\<lambda>k. {w. length w = n \<and> qsat \<pi> Map.empty w k (qbody e p n)})"
  by (simp add: Vsig_def)

lemma Vsig_Cons:
  assumes "inj P" "p \<notin> fst ` set sig"
  shows "Vsig \<pi> e P ((p, n) # sig) =
    (Vsig \<pi> e P sig)(P p \<mapsto> \<lambda>k. {w. length w = n \<and> qsat \<pi> Map.empty w k (qbody e p n)})"
proof
  fix q
  show "Vsig \<pi> e P ((p, n) # sig) q =
    ((Vsig \<pi> e P sig)(P p \<mapsto> \<lambda>k. {w. length w = n \<and> qsat \<pi> Map.empty w k (qbody e p n)})) q"
  proof (cases "q \<in> range P")
    case True
    then obtain p' where q: "q = P p'" by auto
    then have inv: "inv P q = p'" using assms(1) by simp
    show ?thesis
    proof (cases "p' = p")
      case True
      then show ?thesis using q inv by (simp add: Vsig_def)
    next
      case False
      then have "P p' \<noteq> P p" using assms(1) by (simp add: inj_eq)
      then show ?thesis using q inv False by (simp add: Vsig_def)
    qed
  qed (auto simp: Vsig_def)
qed

lemma qsat_qbody_empty:
  assumes "dom V \<subseteq> range P" "e \<notin> range P" "p \<notin> range P"
  shows "qsat \<pi> V w k (qbody e p n) = qsat \<pi> Map.empty w k (qbody e p n)"
proof -
  have "V e = None" and "V p = None" using assms by (auto simp: domIff)
  then show ?thesis by (simp add: qbody_def)
qed

lemma qsat_foldr_QLet:
  assumes "inj P" "e \<notin> range P" "fst ` set sig \<inter> range P = {}" "distinct (map fst sig)"
    "dom V \<subseteq> range P"
  shows "qsat \<pi> V v k (foldr (\<lambda>(p, n) \<psi>. QLet (P p) n (qbody e p n) \<psi>) sig \<psi>\<^sub>0)
    = qsat \<pi> (V ++ Vsig \<pi> e P sig) v k \<psi>\<^sub>0"
  using assms(3-)
proof (induct sig arbitrary: V)
  case Nil
  show ?case by simp
next
  case (Cons pn sig)
  obtain p n where pn: "pn = (p, n)" by (cases pn)
  let ?f = "\<lambda>k. {w. length w = n \<and> qsat \<pi> Map.empty w k (qbody e p n)}"
  have p: "p \<notin> range P" "p \<notin> fst ` set sig" using Cons.prems(1,2) pn by auto
  have c1: "fst ` set sig \<inter> range P = {}" using Cons.prems(1) by auto
  have c2: "distinct (map fst sig)" using Cons.prems(2) by auto
  have dom': "dom (V(P p \<mapsto> ?f)) \<subseteq> range P" using Cons.prems(3) by auto
  have none: "P p \<notin> dom (Vsig \<pi> e P sig)"
    using Vsig_P_None[OF assms(1), of sig p \<pi> e] p(2) by (simp add: map_of_eq_None_iff domIff)
  have "qsat \<pi> V v k (foldr (\<lambda>(p, n) \<psi>. QLet (P p) n (qbody e p n) \<psi>) (pn # sig) \<psi>\<^sub>0)
    = qsat \<pi> (V(P p \<mapsto> ?f)) v k (foldr (\<lambda>(p, n) \<psi>. QLet (P p) n (qbody e p n) \<psi>) sig \<psi>\<^sub>0)"
    using qsat_qbody_empty[OF Cons.prems(3) assms(2) p(1)] pn by simp
  also have "\<dots> = qsat \<pi> (V(P p \<mapsto> ?f) ++ Vsig \<pi> e P sig) v k \<psi>\<^sub>0"
    by (rule Cons.hyps[OF c1 c2 dom'])
  also have "V(P p \<mapsto> ?f) ++ Vsig \<pi> e P sig = V ++ Vsig \<pi> e P (pn # sig)"
    by (simp add: pn Vsig_Cons[OF assms(1) p(2)] map_add_upd_left[OF none])
  finally show ?case .
qed

lemma qsat_qbody_Pred:
  "qsat \<pi> Map.empty (map (Formula.eval_trm v) ts) k (qbody e p (length ts))
     = qsat \<pi> Map.empty v k (\<rho> e tn bn (Formula.Pred p ts))"
proof -
  let ?w = "map (Formula.eval_trm v) ts"
  have "map (Formula.eval_trm ?w) (map Formula.Var [0 ..< length ts]) = map ((!) ?w) [0 ..< length ?w]"
    by (simp add: comp_def)
  also have "\<dots> = ?w"
    by (rule map_nth)
  finally show ?thesis
    by (simp add: qbody_def)
qed

lemma qsat_\<rho>\<^sub>P:
  assumes P: "inj P" "e \<notin> range P" "tn \<notin> range P" "bn \<notin> range P"
  shows "supported \<phi> \<Longrightarrow> (\<forall>p \<in> preds \<phi>. p \<notin> range P) \<Longrightarrow> wf_arity (map_of sig) \<phi> \<Longrightarrow>
    qsat \<pi> (Vsig \<pi> e P sig) v k (\<rho>\<^sub>P e tn bn P \<phi>) = qsat \<pi> Map.empty v k (\<rho> e tn bn \<phi>)"
proof (induct \<phi> arbitrary: v k)
  case (Pred p ts)
  then have "map_of sig p = Some (length ts)" by simp
  then show ?case
    using qsat_qbody_Pred[of \<pi> v ts k e p] by (simp add: Vsig_P_Some[OF P(1)])
next
  case (Prev I \<phi>)
  show ?case
  proof (cases "I = all")
    case True
    with Prev show ?thesis by (simp add: P(2))
  next
    case False
    with Prev show ?thesis
      by (simp add: P(2,3,4) qsat_qshift0 ts_between_def)
  qed
next
  case (Since \<phi> I \<psi>)
  show ?case
  proof (cases "I = all")
    case True
    with Since show ?thesis by (simp add: P(2))
  next
    case False
    with Since show ?thesis
      by (simp add: P(2,3,4) qsat_qshift0 ts_between_def)
  qed
qed (simp_all add: P(2))

theorem (in efree) T_correct:
  assumes P: "inj P" "e \<notin> range P" "tn \<notin> range P" "bn \<notin> range P"
    "fst ` set sig \<inter> range P = {}" "distinct (map fst sig)"
    and \<phi>: "supported \<phi>" "e \<notin> preds \<phi>" "preds \<phi> \<inter> range P = {}" "wf_arity (map_of sig) \<phi>"
      "\<forall>p \<in> preds \<phi>. p \<notin> N" "ivls \<phi> \<subseteq> IS"
    and AUX: "IS = {} \<or> (tn \<in> N \<and> bn \<in> N \<and>
      (\<forall>j w. ((tn, w) \<in> set (A j)) = (w = [EInt (of_nat (\<tau> \<sigma> j))])) \<and>
      (\<forall>j w. ((bn, w) \<in> set (A j)) = (\<exists>I \<in> IS. w = bnd_enc I (\<tau> \<sigma> j))))"
  shows "qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> i) (T e tn bn P sig \<phi>) \<longleftrightarrow> Formula.sat \<sigma> Map.empty v i \<phi>"
proof -
  have pr: "\<forall>p \<in> preds \<phi>. p \<notin> range P" using \<phi>(3) by auto
  have "qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> i) (T e tn bn P sig \<phi>)
      = qsat (\<gamma> A e \<sigma>) (Map.empty ++ Vsig (\<gamma> A e \<sigma>) e P sig) v (\<iota> A \<sigma> i) (\<rho>\<^sub>P e tn bn P \<phi>)"
    unfolding T_def by (rule qsat_foldr_QLet[OF P(1,2,5,6)]) simp
  also have "\<dots> = qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> i) (\<rho> e tn bn \<phi>)"
    using qsat_\<rho>\<^sub>P[OF P(1,2,3,4) \<phi>(1) pr \<phi>(4)] by simp
  also have "\<dots> = Formula.sat \<sigma> Map.empty v i \<phi>"
    by (rule \<rho>_correct[OF AUX \<phi>(1,2,5,6)])
  finally show ?thesis .
qed

corollary (in efree) T_correct_card:
  assumes P: "inj P" "e \<notin> range P" "tn \<notin> range P" "bn \<notin> range P"
    "fst ` set sig \<inter> range P = {}" "distinct (map fst sig)"
    and \<phi>: "supported \<phi>" "e \<notin> preds \<phi>" "preds \<phi> \<inter> range P = {}" "wf_arity (map_of sig) \<phi>"
      "\<forall>p \<in> preds \<phi>. p \<notin> N" "ivls \<phi> \<subseteq> IS"
    and AUX: "IS = {} \<or> (tn \<in> N \<and> bn \<in> N \<and>
      (\<forall>j w. ((tn, w) \<in> set (A j)) = (w = [EInt (of_nat (\<tau> \<sigma> j))])) \<and>
      (\<forall>j w. ((bn, w) \<in> set (A j)) = (\<exists>I \<in> IS. w = bnd_enc I (\<tau> \<sigma> j))))"
  shows "qsat (\<gamma> A e \<sigma>) Map.empty v (i + (\<Sum>j\<le>i. length (A j) + card (\<Gamma> \<sigma> j))) (T e tn bn P sig \<phi>)
      \<longleftrightarrow> Formula.sat \<sigma> Map.empty v i \<phi>"
  using T_correct[OF P \<phi> AUX] by (simp add: \<iota>_card[OF fin, symmetric])

subsection \<open>The appendix' translation of negation is unsound\<close>

text \<open>
  rho_p is the translation exactly as printed in the appendix: it differs from rho
  only in the clause for negation.  For the formula Prev (NOT TT) the two sides of
  Theorem 1 disagree at every time-point with a non-empty database.  The same
  problem shows up for TT S (NOT TT) and, more realistically, for formulas such as
  Prev (NOT p(x)).
\<close>

fun \<rho>\<^sub>p :: "Formula.name \<Rightarrow> Formula.formula \<Rightarrow> qformula" where
  "\<rho>\<^sub>p e (Formula.Pred p ts) = QAnd (Ev e) (QPrev (QSince (QNeg (Ev e)) (QPred p ts)))"
| "\<rho>\<^sub>p e (Formula.Eq t1 t2) = QAnd (Ev e) (QEq t1 t2)"
| "\<rho>\<^sub>p e (Formula.Less t1 t2) = QAnd (Ev e) (QLess t1 t2)"
| "\<rho>\<^sub>p e (Formula.LessEq t1 t2) = QAnd (Ev e) (QLessEq t1 t2)"
| "\<rho>\<^sub>p e (Formula.Neg \<phi>) = QNeg (\<rho>\<^sub>p e \<phi>)"
| "\<rho>\<^sub>p e (Formula.Or \<phi> \<psi>) = QOr (\<rho>\<^sub>p e \<phi>) (\<rho>\<^sub>p e \<psi>)"
| "\<rho>\<^sub>p e (Formula.And \<phi> \<psi>) = QAnd (\<rho>\<^sub>p e \<phi>) (\<rho>\<^sub>p e \<psi>)"
| "\<rho>\<^sub>p e (Formula.Exists \<phi>) = QExists (\<rho>\<^sub>p e \<phi>)"
| "\<rho>\<^sub>p e (Formula.Prev I \<phi>) = QAnd (Ev e) (QPrev (QSince (QNeg (Ev e)) (\<rho>\<^sub>p e \<phi>)))"
| "\<rho>\<^sub>p e (Formula.Since \<phi> I \<psi>) = QAnd (Ev e) (QSince (QOr (\<rho>\<^sub>p e \<phi>) (QNeg (Ev e))) (\<rho>\<^sub>p e \<psi>))"
| "\<rho>\<^sub>p e _ = undefined"

lemma supported_TT[simp]: "supported Formula.TT"
  by (simp add: Formula.TT_def Formula.FF_def)

lemma preds_TT[simp]: "preds Formula.TT = {}"
  by (simp add: Formula.TT_def Formula.FF_def)

lemma qsat_\<rho>\<^sub>p_TT[simp]:
  "qsat \<pi> Map.empty v k (\<rho>\<^sub>p e Formula.TT) = (\<Gamma>\<^sub>Q \<pi> k = (e, []))"
  by (simp add: Formula.TT_def Formula.FF_def)

context efree begin

lemma last_block:
  assumes "\<Gamma> \<sigma> i \<noteq> {}"
  shows "blk A \<sigma> i < \<iota> A \<sigma> i" and "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) (\<iota> A \<sigma> i - 1) \<noteq> (e, [])"
proof -
  have "db_list \<sigma> i \<noteq> []"
    using assms db_list_set[OF fin, of i] by auto
  then obtain d ds where "db_list \<sigma> i = d # ds" by (cases "db_list \<sigma> i") auto
  with blk_length[of A \<sigma> i] show lt: "blk A \<sigma> i < \<iota> A \<sigma> i" by (auto simp: blk_list_def)
  show "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) (\<iota> A \<sigma> i - 1) \<noteq> (e, [])"
    using lt by (intro blk_not_e[of i "\<iota> A \<sigma> i - 1"]) auto
qed

text \<open>
  Whenever the database at time-point i is non-empty, the appendix' translation of
  Prev (Neg psi) is satisfied at the separator position of i, for every psi whose
  translation fails at the last event position of the block of i.  This is the case
  for every psi that the (correct) translation guards by the separator atom, e.g.,
  for TT and for atomic predicates.
\<close>

lemma \<rho>\<^sub>p_Prev_Neg_spurious:
  assumes "\<Gamma> \<sigma> i \<noteq> {}" "\<not> qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> i - 1) (\<rho>\<^sub>p e \<psi>)"
  shows "qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> i) (\<rho>\<^sub>p e (Formula.Prev I (Formula.Neg \<psi>)))"
  using last_block[OF assms(1)] assms(2)
  by (auto intro!: exI[of _ "\<iota> A \<sigma> i - 1"])

theorem \<rho>\<^sub>p_wrong:
  assumes "\<Gamma> \<sigma> i \<noteq> {}"
  shows "qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> i) (\<rho>\<^sub>p e (Formula.Prev all (Formula.Neg Formula.TT)))
    \<noteq> Formula.sat \<sigma> Map.empty v i (Formula.Prev all (Formula.Neg Formula.TT))"
  using \<rho>\<^sub>p_Prev_Neg_spurious[OF assms, of v Formula.TT all] last_block(2)[OF assms]
  by (simp split: nat.split)

text \<open>
  The same happens for the natural policy "at the previous time-point there was no
  p-event with these arguments", which the paper's translation claims to hold even
  when such an event is present.
\<close>

theorem \<rho>\<^sub>p_wrong_Pred:
  assumes "\<Gamma> \<sigma> i \<noteq> {}" "0 < i" "(p, map (Formula.eval_trm v) ts) \<in> \<Gamma> \<sigma> (i - 1)"
  shows "qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> i) (\<rho>\<^sub>p e (Formula.Prev all (Formula.Neg (Formula.Pred p ts))))
    \<noteq> Formula.sat \<sigma> Map.empty v i (Formula.Prev all (Formula.Neg (Formula.Pred p ts)))"
proof -
  have "\<not> qsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> i - 1) (\<rho>\<^sub>p e (Formula.Pred p ts))"
    using last_block(2)[OF assms(1)] by simp
  from \<rho>\<^sub>p_Prev_Neg_spurious[OF assms(1) this] assms(2,3) show ?thesis
    by (cases i) auto
qed

end

lift_definition demo :: "Formula.trace" is "smap (\<lambda>i. ({(STR ''p'', [])}, i)) nats"
  by (auto simp: stream.map_comp stream.map_ident cong: stream.map_cong)

lemma \<Gamma>_demo[simp]: "\<Gamma> demo i = {(STR ''p'', [])}"
  by transfer simp

lemma efree_demo: "efree (STR ''e'') {} no_aux demo"
  by unfold_locales auto

theorem \<rho>\<^sub>p_not_correct:
  fixes \<phi> :: "Formula.formula"
  defines "\<phi> \<equiv> Formula.Prev all (Formula.Neg Formula.TT)"
  shows "(\<forall>j. finite (\<Gamma> demo j)) \<and> (\<forall>j. (STR ''e'', []) \<notin> \<Gamma> demo j) \<and>
    supported \<phi> \<and> STR ''e'' \<notin> preds \<phi> \<and>
    qsat (\<gamma> no_aux (STR ''e'') demo) Map.empty [] (\<iota> no_aux demo 0) (\<rho>\<^sub>p (STR ''e'') \<phi>) \<and>
    \<not> Formula.sat demo Map.empty [] 0 \<phi>"
  using efree.\<rho>\<^sub>p_wrong[OF efree_demo, of 0 "[]"]
  by (simp add: \<phi>_def)

subsection \<open>DejaVu's semantics of equality and quantification\<close>

text \<open>
  The QTL semantics of the appendix, formalized by qsat above, interprets equality
  classically and lets the quantifiers range over the whole domain.  DejaVu does
  neither.  It enumerates the data values it observes, representing each of them by a
  bit pattern of a BDD, and reserves one pattern for all values that have not been
  enumerated.  Two consequences, both visible in the tool's sources:

  \<^item> Relations, equality among them, are built only from enumerated values and are
    accumulated over time (Ast.scala: "relation(x,op,y).or(pre(i))"; Monitor.scala:
    the functions relation and relationToConstant range over the values touched by the
    last event and the values enumerated before).  The reserved pattern for values that
    were never enumerated therefore satisfies no relation.  So an equality holds only
    for values that have already occurred in the trace, and its truth grows over time,
    whereas MFOTL equality is time-independent.

  \<^item> DejaVu offers two flavours of quantifier (README): the lower-case "exists x" ranges
    over the values seen so far, the upper-case "Exists x" over the whole domain.  The
    translator emits the upper-case ones, which is the right choice for MFOTL, but the
    upper-case quantifier does not repair equality: the extra, unenumerated values it
    ranges over satisfy no equality.

  dsat below is the resulting semantics.  It is gsat with the same quantifier range as
  qsat and a different equality, so that "differs from qsat in the clause for equality
  only" is how it is defined rather than something to be checked.  Note that known is
  monotone, which is what the accumulation of relation BDDs amounts to.

  The abstraction we make here is that a value is "known" as soon as it occurs anywhere
  in the trace.  DejaVu is finer: it enumerates a value for a specific variable, when
  that variable is matched against the value by an atom of the formula.  Our known is
  thus an over-approximation of DejaVu's enumeration; a translation proved correct here
  must additionally make sure that the constants it compares against are enumerated for
  the variables involved (see the discussion of priming below).
\<close>

abbreviation seen_rel :: "qrel \<Rightarrow> Formula.event qtrace \<Rightarrow> nat \<Rightarrow> event_data \<Rightarrow> event_data \<Rightarrow> bool"
  where "seen_rel \<equiv> \<lambda>r \<pi> i a b. rel_of r a b \<and> a \<in> known \<pi> i \<and> b \<in> known \<pi> i"

abbreviation dsat :: "Formula.event qtrace \<Rightarrow> (Formula.name \<rightharpoonup> nat \<Rightarrow> event_data list set) \<Rightarrow>
    event_data list \<Rightarrow> nat \<Rightarrow> qformula \<Rightarrow> bool"
  where "dsat \<equiv> gsat seen_rel dom_rng"

lemma (in efree) \<Gamma>\<^sub>Q_cases:
  "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k = (e, []) \<or> \<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k \<in> set (A (bidx A \<sigma> k)) \<union> \<Gamma> \<sigma> (bidx A \<sigma> k)"
proof (cases "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k = (e, [])")
  case False
  then have "k < \<iota> A \<sigma> (bidx A \<sigma> k)" by (rule not_e_less)
  with \<Gamma>\<^sub>Q_block_mem[OF fin bidx_ge] show ?thesis by simp
qed simp

subsubsection \<open>The translation of the appendix is unsound for DejaVu's equality\<close>

lemma snd_\<Gamma>\<^sub>Q_demo: "snd (\<Gamma>\<^sub>Q (\<gamma> no_aux (STR ''e'') demo) j) = []"
  using efree.\<Gamma>\<^sub>Q_cases[OF efree_demo, of j] by auto

lemma known_demo[simp]: "known (\<gamma> no_aux (STR ''e'') demo) k = {}"
  by (auto simp: known_def snd_\<Gamma>\<^sub>Q_demo)

text \<open>
  A constant that does not occur in the trace is never enumerated, so an equality with
  it is false for every assignment.  The MFOTL formula "EXISTS x. x = c" holds at every
  time-point, its translation holds at none.
\<close>

theorem \<rho>_unsound_Eq_Const:
  fixes c :: event_data
  defines "\<phi> \<equiv> Formula.Exists (Formula.Eq (Formula.Var 0) (Formula.Const c))"
  shows "supported \<phi>" "STR ''e'' \<notin> preds \<phi>"
    "Formula.sat demo Map.empty [] i \<phi>"
    "\<not> dsat (\<gamma> no_aux (STR ''e'') demo) Map.empty [] (\<iota> no_aux demo i) (\<rho> (STR ''e'') tn bn \<phi>)"
  by (simp_all add: \<phi>_def)

text \<open>
  Equality between two distinct variables is worse: no priming can repair it, since
  DejaVu keeps a separate enumeration per variable and the reserved pattern for
  unenumerated values cannot be matched up across variables.  The MFOTL formula
  "EXISTS x. EXISTS y. x = y" holds at every time-point, its translation at none.
\<close>

theorem \<rho>_unsound_Eq_Var:
  defines "\<phi> \<equiv> Formula.Exists (Formula.Exists (Formula.Eq (Formula.Var 0) (Formula.Var 1)))"
  shows "supported \<phi>" "STR ''e'' \<notin> preds \<phi>"
    "Formula.sat demo Map.empty [] i \<phi>"
    "\<not> dsat (\<gamma> no_aux (STR ''e'') demo) Map.empty [] (\<iota> no_aux demo i) (\<rho> (STR ''e'') tn bn \<phi>)"
  by (simp_all add: \<phi>_def)

text \<open>
  Inequalities over a variable fare no better, and this time priming cannot repair
  them: making the constant c known does not make the values below c known, so
  "EXISTS x. x < c" fails on every trace that does not happen to contain such a value.
  The corrected translations below therefore admit only inequalities between constants,
  which they decide at translation time.
\<close>

theorem \<rho>_unsound_Less:
  defines "\<phi> \<equiv> Formula.Exists (Formula.Less (Formula.Var 0) (Formula.Const (EInt 1)))"
  shows "supported \<phi>" "STR ''e'' \<notin> preds \<phi>"
    "Formula.sat demo Map.empty [] i \<phi>"
    "\<not> dsat (\<gamma> no_aux (STR ''e'') demo) Map.empty [] (\<iota> no_aux demo i) (\<rho> (STR ''e'') tn bn \<phi>)"
  by (auto simp add: \<phi>_def less_event_data_def intro!: exI[of _ "EInt 0"])

text \<open>
  Finally, this is why the translator must emit DejaVu's upper-case quantifiers: the
  seen-bounded ones do not agree with MFOTL's quantifiers.
\<close>

lemma QExistsS_neq_QExists:
  "\<not> dsat (\<gamma> no_aux (STR ''e'') demo) Map.empty [] k (QExistsS (QNeg (QPred (STR ''q'') [Formula.Var 0])))"
  "dsat (\<gamma> no_aux (STR ''e'') demo) Map.empty [] k (QExists (QNeg (QPred (STR ''q'') [Formula.Var 0])))"
  by (auto simp: snd_\<Gamma>\<^sub>Q_demo dest!: arg_cong[where f = snd])

subsubsection \<open>A corrected translation\<close>

text \<open>
  Two corrections are needed, one on the formula and one on the trace.

  On the formula: an equality is only emitted when one side is a variable and the other
  a constant, and it is emitted with the variable on the left (DejaVu's grammar demands
  that, and the current translator does not normalize).  All equalities that can be
  decided syntactically are decided: t = t becomes e(), and an equality between two
  distinct constants becomes false.  In particular "x = x" is no longer translated to
  DejaVu's "x = x", which would be false for values that have not been enumerated.
  Inequalities are admitted only between two constants and are likewise decided at
  translation time (rho_unsound_Less shows that an inequality over a variable is not
  translatable, priming or not).

  On the trace: the trace converter has to prime the constants of the policy, that is,
  the first database must contain an event carrying every constant that the policy
  compares a variable against.  This is what db_vals below expresses.  Priming is
  necessary: without it, a constant that never occurs in the trace is never enumerated,
  and the equality is false for every assignment (theorem rho_unsound_Eq_Const above).

  Equality between two distinct variables is excluded (dsupported) -- theorem
  rho_unsound_Eq_Var shows that it cannot be translated at all, since DejaVu enumerates
  values per variable and cannot match up two unenumerated values.  In MonPoly's safe
  fragment such an equality is a constraint whose variables are bound by predicates of
  the same conjunction, so that only enumerated values matter; making that precise
  needs the safety analysis and is left open here.

  Note also that our known over-approximates DejaVu's per-variable enumeration.  For an
  implementation this means that the priming event must make the constant enumerated
  for each variable it is compared with; a conjunct that mentions the priming predicate
  with that variable and is logically neutral, such as "prime(x) | !prime(x)", achieves
  this.
\<close>

fun consts_trm :: "Formula.trm \<Rightarrow> event_data set" where
  "consts_trm (Formula.Const c) = {c}"
| "consts_trm _ = {}"

fun eq_consts :: "Formula.formula \<Rightarrow> event_data set" where
  "eq_consts (Formula.Eq t1 t2) = consts_trm t1 \<union> consts_trm t2"
| "eq_consts (Formula.Neg \<phi>) = eq_consts \<phi>"
| "eq_consts (Formula.Or \<phi> \<psi>) = eq_consts \<phi> \<union> eq_consts \<psi>"
| "eq_consts (Formula.And \<phi> \<psi>) = eq_consts \<phi> \<union> eq_consts \<psi>"
| "eq_consts (Formula.Exists \<phi>) = eq_consts \<phi>"
| "eq_consts (Formula.Prev I \<phi>) = eq_consts \<phi>"
| "eq_consts (Formula.Since \<phi> I \<psi>) = eq_consts \<phi> \<union> eq_consts \<psi>"
| "eq_consts _ = {}"

fun dsupported :: "Formula.formula \<Rightarrow> bool" where
  "dsupported (Formula.Pred p ts) = supported (Formula.Pred p ts)"
| "dsupported (Formula.Eq t1 t2) =
    (supported (Formula.Eq t1 t2) \<and> (t1 = t2 \<or> \<not> (Formula.is_Var t1 \<and> Formula.is_Var t2)))"
| "dsupported (Formula.Less t1 t2) = (Formula.is_Const t1 \<and> Formula.is_Const t2)"
| "dsupported (Formula.LessEq t1 t2) = (Formula.is_Const t1 \<and> Formula.is_Const t2)"
| "dsupported (Formula.Neg \<phi>) = dsupported \<phi>"
| "dsupported (Formula.Or \<phi> \<psi>) = (dsupported \<phi> \<and> dsupported \<psi>)"
| "dsupported (Formula.And \<phi> \<psi>) = (dsupported \<phi> \<and> dsupported \<psi>)"
| "dsupported (Formula.Exists \<phi>) = dsupported \<phi>"
| "dsupported (Formula.Prev I \<phi>) = (I = all \<and> dsupported \<phi>)"
| "dsupported (Formula.Since \<phi> I \<psi>) = (dsupported \<phi> \<and> I = all \<and> dsupported \<psi>)"
| "dsupported _ = False"

lemma dsupported_supported: "dsupported \<phi> \<Longrightarrow> supported \<phi>"
  by (induct \<phi>) auto

lemma dsupported_ivls: "dsupported \<phi> \<Longrightarrow> ivls \<phi> = {}"
  by (induct \<phi>) auto

text \<open>
  The equalities that dsupported admits are of four shapes; all three translations of
  equality below are justified by this case distinction.
\<close>

lemma dsupported_Eq_cases:
  assumes "dsupported (Formula.Eq t1 t2)"
  shows "(\<exists>x. t1 = Formula.Var x \<and> t2 = Formula.Var x)
    \<or> (\<exists>x c. t1 = Formula.Var x \<and> t2 = Formula.Const c)
    \<or> (\<exists>c x. t1 = Formula.Const c \<and> t2 = Formula.Var x)
    \<or> (\<exists>c d. t1 = Formula.Const c \<and> t2 = Formula.Const d)"
  using assms by (cases t1; cases t2) auto

lemma dsupported_Less_cases:
  assumes "dsupported (Formula.Less t1 t2)"
  shows "\<exists>c d. t1 = Formula.Const c \<and> t2 = Formula.Const d"
  using assms by (cases t1; cases t2) auto

lemma dsupported_LessEq_cases:
  assumes "dsupported (Formula.LessEq t1 t2)"
  shows "\<exists>c d. t1 = Formula.Const c \<and> t2 = Formula.Const d"
  using assms by (cases t1; cases t2) auto

fun \<rho>\<^sub>D :: "Formula.name \<Rightarrow> Formula.formula \<Rightarrow> qformula" where
  "\<rho>\<^sub>D e (Formula.Pred p ts) = QAnd (Ev e) (QPrev (QSince (QNeg (Ev e)) (QPred p ts)))"
| "\<rho>\<^sub>D e (Formula.Eq t1 t2) =
    (if t1 = t2 then Ev e
     else if Formula.is_Var t1 then QAnd (Ev e) (QEq t1 t2)
     else if Formula.is_Var t2 then QAnd (Ev e) (QEq t2 t1)
     else QNeg QTT)"
| "\<rho>\<^sub>D e (Formula.Less (Formula.Const c) (Formula.Const d)) =
    (if c < d then Ev e else QNeg QTT)"
| "\<rho>\<^sub>D e (Formula.LessEq (Formula.Const c) (Formula.Const d)) =
    (if c \<le> d then Ev e else QNeg QTT)"
| "\<rho>\<^sub>D e (Formula.Neg \<phi>) = QAnd (Ev e) (QNeg (\<rho>\<^sub>D e \<phi>))"
| "\<rho>\<^sub>D e (Formula.Or \<phi> \<psi>) = QOr (\<rho>\<^sub>D e \<phi>) (\<rho>\<^sub>D e \<psi>)"
| "\<rho>\<^sub>D e (Formula.And \<phi> \<psi>) = QAnd (\<rho>\<^sub>D e \<phi>) (\<rho>\<^sub>D e \<psi>)"
| "\<rho>\<^sub>D e (Formula.Exists \<phi>) = QExists (\<rho>\<^sub>D e \<phi>)"
| "\<rho>\<^sub>D e (Formula.Prev I \<phi>) = QAnd (Ev e) (QPrev (QSince (QNeg (Ev e)) (\<rho>\<^sub>D e \<phi>)))"
| "\<rho>\<^sub>D e (Formula.Since \<phi> I \<psi>) = QAnd (Ev e) (QSince (QOr (\<rho>\<^sub>D e \<phi>) (QNeg (Ev e))) (\<rho>\<^sub>D e \<psi>))"
| "\<rho>\<^sub>D e _ = undefined"

text \<open>Under the appendix' QTL semantics the two translations agree.\<close>

lemma qsat_\<rho>\<^sub>D:
  "dsupported \<phi> \<Longrightarrow> qsat \<pi> V v k (\<rho>\<^sub>D e \<phi>) = qsat \<pi> V v k (\<rho> e tn bn \<phi>)"
proof (induct \<phi> arbitrary: v k)
  case (Eq t1 t2)
  from dsupported_Eq_cases[OF Eq.prems] show ?case by (elim disjE exE) auto
next
  case (Less t1 t2)
  from dsupported_Less_cases[OF Less.prems] show ?case by (elim exE) auto
next
  case (LessEq t1 t2)
  from dsupported_LessEq_cases[OF LessEq.prems] show ?case by (elim exE) auto
qed auto

text \<open>
  Under DejaVu's semantics the corrected translation agrees with the appendix' one,
  provided the constants compared against are known.
\<close>

context efree begin

lemma known_\<iota>0_e_pos:
  assumes "c \<in> known (\<gamma> A e \<sigma>) (\<iota> A \<sigma> 0)" "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k = (e, [])"
  shows "c \<in> known (\<gamma> A e \<sigma>) k"
proof -
  from assms(2) obtain i where i: "k = \<iota> A \<sigma> i" using e_pos_iff by blast
  have "\<iota> A \<sigma> 0 \<le> k" using i \<iota>_mono[of 0 i A \<sigma>] by simp
  from known_mono[OF this] assms(1) show ?thesis by blast
qed

lemma dsat_\<rho>\<^sub>D:
  "dsupported \<phi> \<Longrightarrow> eq_consts \<phi> \<subseteq> known (\<gamma> A e \<sigma>) (\<iota> A \<sigma> 0) \<Longrightarrow>
    dsat (\<gamma> A e \<sigma>) Map.empty v k (\<rho>\<^sub>D e \<phi>) = qsat (\<gamma> A e \<sigma>) Map.empty v k (\<rho>\<^sub>D e \<phi>)"
proof (induct \<phi> arbitrary: v k)
  case (Eq t1 t2)
  from dsupported_Eq_cases[OF Eq.prems(1)] show ?case
    using Eq.prems(2) by (elim disjE exE) (auto intro: known_\<iota>0_e_pos)
next
  case (Less t1 t2)
  from dsupported_Less_cases[OF Less.prems(1)] show ?case by (elim exE) auto
next
  case (LessEq t1 t2)
  from dsupported_LessEq_cases[OF LessEq.prems(1)] show ?case by (elim exE) auto
qed auto

theorem \<rho>\<^sub>D_correct:
  assumes "dsupported \<phi>" "e \<notin> preds \<phi>" "\<forall>p \<in> preds \<phi>. p \<notin> N"
    "eq_consts \<phi> \<subseteq> known (\<gamma> A e \<sigma>) (\<iota> A \<sigma> 0)"
  shows "dsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> i) (\<rho>\<^sub>D e \<phi>) \<longleftrightarrow> Formula.sat \<sigma> Map.empty v i \<phi>"
  using dsat_\<rho>\<^sub>D[OF assms(1,4)] qsat_\<rho>\<^sub>D[OF assms(1)]
    \<rho>_correct_nonmetric[OF dsupported_supported[OF assms(1)] assms(2,3)
      dsupported_ivls[OF assms(1)]]
  by simp

end

text \<open>
  The premise on the constants is discharged by priming the first database: it is
  enough that every constant the policy compares a variable against occurs as an
  argument of some event of the first database.
\<close>

definition db_vals :: "Formula.event set \<Rightarrow> event_data set" where
  "db_vals D = (\<Union>d \<in> D. set (snd d))"

lemma db_vals_mono: "D \<subseteq> D' \<Longrightarrow> db_vals D \<subseteq> db_vals D'"
  by (auto simp: db_vals_def)

lemma (in efree) db_vals_known: "db_vals (set (A 0) \<union> \<Gamma> \<sigma> 0) \<subseteq> known (\<gamma> A e \<sigma>) (\<iota> A \<sigma> 0)"
proof
  fix c assume "c \<in> db_vals (set (A 0) \<union> \<Gamma> \<sigma> 0)"
  then obtain d where d: "d \<in> set (A 0) \<union> \<Gamma> \<sigma> 0" "c \<in> set (snd d)" by (auto simp: db_vals_def)
  from block_mem_\<Gamma>\<^sub>Q[where A = A and e = e, OF fin d(1)] obtain k
    where k: "blk A \<sigma> 0 \<le> k" "k < \<iota> A \<sigma> 0" "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k = d" by blast
  with d(2) show "c \<in> known (\<gamma> A e \<sigma>) (\<iota> A \<sigma> 0)"
    by (auto simp: known_def intro!: exI[of _ k])
qed

corollary (in efree) \<rho>\<^sub>D_correct_db_vals:
  assumes "dsupported \<phi>" "e \<notin> preds \<phi>" "\<forall>p \<in> preds \<phi>. p \<notin> N" "eq_consts \<phi> \<subseteq> db_vals (\<Gamma> \<sigma> 0)"
  shows "dsat (\<gamma> A e \<sigma>) Map.empty v (\<iota> A \<sigma> i) (\<rho>\<^sub>D e \<phi>) \<longleftrightarrow> Formula.sat \<sigma> Map.empty v i \<phi>"
  using \<rho>\<^sub>D_correct[OF assms(1,2,3)] assms(4)
    db_vals_mono[of "\<Gamma> \<sigma> 0" "set (A 0) \<union> \<Gamma> \<sigma> 0"] db_vals_known by blast

subsubsection \<open>An alternative reading of DejaVu's semantics, and why it is not the one\<close>

text \<open>
  There is a second reading: equality is standard, and a quantifier turns into the
  seen-bounded one as soon as a relation over its variable occurs below it.  ksat below
  formalizes it.  This is not an invented alternative: it is what SPIN 2018, Sect. 5
  prescribes.  Having observed that a formula such as "ALL x. (p(x) -> EXISTS y. x > y)"
  is ambiguous, because the intended range of y is unclear, that paper writes: "To solve
  ambiguity, we chose an alternative implementation; we analyze the formulas, and if a
  relation contains an occurrence of a variable x in the scope of a quantification ALL x
  or EXISTS x, we change the quantification into the seen-bounded one."

  The implementation does not do this.  The seen-bounded quantifiers are constructed
  only by the parser, from the lower-case keywords (Parser.scala; this holds for every
  commit in the repository's history), the boundedness flag reaching declareVariables
  comes from that keyword alone, and Exists translates to the plain abstraction
  "now(i).exist(quantvar)" with no seen conjunct.  So the documented rewriting and the
  code diverge, and dsat models the code while ksat models the documentation.

  In DejaVu a variable ranges over the bit patterns of the values enumerated for it,
  plus one reserved pattern standing for everything not enumerated.  Negation is the
  plain complement of the BDD (Ast.scala: "now(i).not()") and existential quantification
  the plain abstraction over all patterns ("now(i).exist(quantvar)"), so the reserved
  pattern survives both.  What it does not survive is a relation, since relation BDDs
  are built from enumerated values only.  Under the alternative reading a quantifier
  would be restricted to the enumerated values, and the reserved pattern would never
  contribute at all.

  DejaVu's own regression suite decides between the two.  Test16 runs the same log
  against "Forall x . Exists y . (x < y & P a(x,y))" and its lower-case variant
  "forall x . exists y . (x < y & P a(x,y))".  The expected verdicts are all seven
  events for the upper-case specification and events 2 to 6 for the lower-case one.
  The upper-case property is violated everywhere precisely because the reserved pattern
  for x satisfies no relation, so the body is false for it and the Forall fails at every
  position -- exactly what dsat predicts, and not what the alternative reading predicts,
  which would make the two specifications agree.  Under the rewriting of SPIN 2018,
  Sect. 5 the upper-case specification would be turned into the lower-case one and both
  would yield events 2 to 6.

  Which of the two a translation should target is not a formality: under ksat the
  quantifiers of a translated policy would silently range over seen values wherever an
  equality occurs below them, so that the corrected translation below would need MFOTL's
  range restriction, rather than priming, to be correct.  We target the implementation.
\<close>

abbreviation seen_rng :: "qformula \<Rightarrow> Formula.event qtrace \<Rightarrow> nat \<Rightarrow> event_data set"
  where "seen_rng \<equiv> \<lambda>\<phi> \<pi> i. if has_rel \<phi> then known \<pi> i else UNIV"

abbreviation ksat :: "Formula.event qtrace \<Rightarrow> (Formula.name \<rightharpoonup> nat \<Rightarrow> event_data list set) \<Rightarrow>
    event_data list \<Rightarrow> nat \<Rightarrow> qformula \<Rightarrow> bool"
  where "ksat \<equiv> gsat dom_rel seen_rng"

text \<open>
  The two disagree on "EXISTS x. x \<noteq> c", which DejaVu evaluates to true (the reserved
  pattern is not equal to c) and the alternative reading to false.
\<close>

theorem dsat_neq_ksat:
  fixes c :: event_data
  defines "\<psi> \<equiv> QExists (QNeg (QEq (Formula.Var 0) (Formula.Const c)))"
  shows "dsat (\<gamma> no_aux (STR ''e'') demo) Map.empty [] k \<psi>"
    and "\<not> ksat (\<gamma> no_aux (STR ''e'') demo) Map.empty [] k \<psi>"
  by (simp_all add: \<psi>_def)

text \<open>
  Under the documented semantics the translated inequality of rho_unsound_Less fails
  for the other reason: the emitted relation makes the quantifier seen-bounded.
\<close>

theorem ksat_unsound_Less:
  defines "\<phi> \<equiv> Formula.Exists (Formula.Less (Formula.Var 0) (Formula.Const (EInt 1)))"
  shows "Formula.sat demo Map.empty [] i \<phi>"
    and "\<not> ksat (\<gamma> no_aux (STR ''e'') demo) Map.empty [] (\<iota> no_aux demo i) (\<rho> (STR ''e'') tn bn \<phi>)"
  by (auto simp add: \<phi>_def less_event_data_def intro!: exI[of _ "EInt 0"])

subsubsection \<open>Priming as part of the trace conversion\<close>

text \<open>
  The premise on the constants is discharged once and for all by letting the trace
  conversion insert a priming event into every block of the encoded trace: a single
  event, with a fresh predicate name and all constants of the policy as its arguments.
  The insertion happens in gamma itself (its first argument), so the MFOTL trace and
  hence the right-hand side of the correctness statement are untouched; inserting into
  the first block only would work just as well, that being exactly the premise of
  rho_D_correct_db_vals.
\<close>

lemma finite_consts_trm[simp]: "finite (consts_trm t)"
  by (cases t) auto

lemma finite_eq_consts: "finite (eq_consts \<phi>)"
  by (induct \<phi>) auto

definition prime_args :: "Formula.formula \<Rightarrow> event_data list" where
  "prime_args \<phi> = (SOME xs. set xs = eq_consts \<phi> \<and> distinct xs)"

lemma set_prime_args[simp]: "set (prime_args \<phi>) = eq_consts \<phi>"
  and distinct_prime_args[simp]: "distinct (prime_args \<phi>)"
  using someI_ex[OF finite_distinct_list[OF finite_eq_consts]]
  unfolding prime_args_def by auto

definition prime_aux :: "Formula.name \<Rightarrow> Formula.formula \<Rightarrow> nat \<Rightarrow> Formula.event list" where
  "prime_aux k \<phi> = (\<lambda>i. [(k, prime_args \<phi>)])"

theorem \<rho>\<^sub>D_correct_prime:
  assumes \<phi>: "dsupported \<phi>" "e \<notin> preds \<phi>" and k: "k \<notin> preds \<phi>" "k \<noteq> e"
    and \<sigma>: "\<And>i. finite (\<Gamma> \<sigma> i)" "\<And>i. (e, []) \<notin> \<Gamma> \<sigma> i" "\<And>i p w. (p, w) \<in> \<Gamma> \<sigma> i \<Longrightarrow> p \<noteq> k"
  shows "dsat (\<gamma> (prime_aux k \<phi>) e \<sigma>) Map.empty v (\<iota> (prime_aux k \<phi>) \<sigma> i) (\<rho>\<^sub>D e \<phi>)
     \<longleftrightarrow> Formula.sat \<sigma> Map.empty v i \<phi>"
proof -
  have db: "fst d \<notin> {k}" if "d \<in> \<Gamma> \<sigma> i" for d i
    using \<sigma>(3)[of "fst d" "snd d" i] that by auto
  interpret efree e "{k}" "prime_aux k \<phi>" \<sigma>
    using \<sigma>(1,2) k(2) db by unfold_locales (auto simp: prime_aux_def)
  have "eq_consts \<phi> \<subseteq> db_vals (set (prime_aux k \<phi> 0) \<union> \<Gamma> \<sigma> 0)"
    by (auto simp: db_vals_def prime_aux_def)
  with db_vals_known have "eq_consts \<phi> \<subseteq> known (\<gamma> (prime_aux k \<phi>) e \<sigma>) (\<iota> (prime_aux k \<phi>) \<sigma> 0)"
    by blast
  from \<rho>\<^sub>D_correct[OF \<phi>(1,2) _ this] k(1) show ?thesis by auto
qed

subsubsection \<open>Comparison with the published semantics of QTL\<close>

text \<open>
  How does dsat relate to the QTL of the DejaVu papers?

  \<^item> The core logic carries no equality.  Its grammar is the same in all of them
    (FMCAD 2017, Sect. III; FMSD 2018, Sect. 2; SPIN 2018, Sect. 2; the RV 2018 and RV
    2020 tutorials; ATVA 2020 for the timed version):
      phi ::= true | p(a) | p(x) | !phi | phi & phi | (-)phi | phi S phi | EXISTS x. phi
    with the standard semantics, quantification ranging over the whole domain.  On that
    fragment dsat and qsat coincide -- they differ in the clause for QEq only -- so our
    dsat is a conservative extension of the core published semantics.  Relations are an
    extension, treated in a separate section of two of the papers, see below.

  \<^item> SPIN 2018, Sect. 5 ("Arithmetic Relations") gives relations the semantics dsat
    formalizes: "now(x > y) returns a 1 when x0, ..., x(k-1) represents the enumeration
    for some seen value a, and y0, ..., y(k-1) represents the enumeration of some seen
    value b, where b > a", updated incrementally by "now(x > y) := or(pre(x > y), B)".
    That is the restriction to enumerated values and the accumulation over time, which
    is exactly what our known and its monotonicity express, and what Ast.scala and
    Monitor.scala implement.  So the clause of dsat for equality is the documented one.
    The same section then prescribes the quantifier rewriting that the implementation
    does not perform; see the discussion of ksat above.

  \<^item> The papers explain why the domain quantifier is sound: an enumeration (the pattern
    11...1) is reserved for "all values not seen so far", so that, e.g., EXISTS x. !P
    g(x) is true even when every enumeration is in use (FMSD 2018, Sect. 3.3).  FMSD
    2018, Sect. 3.4 makes this precise: sets of assignments are "bounded semi-finite
    sets" over (Delta_1 + {oo}) x ... x (Delta_n + {oo}), where Delta_i are the values
    seen for the i-th variable and oo denotes all the others (Definition 1); the classes
    they denote are equal or disjoint (Lemma 1), and union, intersection and complement
    commute with the denotation (Theorem 1).  That is exactly the invariant the
    implementation maintains, and it is why negation and quantification are faithful.

  \<^item> Equality does not fit that invariant, and this is a consequence of the papers' own
    Definition 1, not an artefact of our modelling.  A representable set of assignments
    is a union of classes; the class where both x and y are oo contains equal as well as
    distinct pairs, so {(u,v). u = v} is not representable, and neither is {u. u = c}
    when c is not enumerated.  Theorems rho_unsound_Eq_Var and rho_unsound_Eq_Const
    above are instances of that limit, and priming the constants is exactly the
    condition c in Delta_x that makes an equality with a constant representable.

  \<^item> An earlier and different encoding is proposed in FMCAD 2017, Sect. IV
    ("Comparing variables"): "This is encoded as a BDD representing x0 = y0 & x1 = y1 &
    ... & x(k-1) = y(k-1)", i.e., bitwise equality of the two enumerations.  That is not
    what DejaVu implements, and the two disagree on unseen values: bitwise equality
    makes oo equal to oo, whereas the relation BDDs of the implementation never contain
    oo at all.  psat below formalizes the paper's proposal.  Note also that bitwise
    equality is only meaningful if the two variables share one enumeration, i.e., if the
    enumeration is per domain, as FMCAD 2017 has it; the implementation enumerates per
    variable, as FMSD 2018, Sect. 3.4 has it, which is presumably why it computes
    relations by iterating over value pairs instead.

  \<^item> The seen-bounded quantifier is published: FMCAD 2017, Sect. IV and FMSD 2018,
    Sect. 3.3 ("Quantifying over Values Seen so Far") add a construct seen(y) and write
    the bounded quantification as EXISTS x. (seen(x) & !P g(x)).  Our QExistsS is that
    combination, and DejaVu's lower-case quantifiers are its surface syntax.

  The theorem below shows that the three readings of equality are pairwise different, on
  two formulas that contain no predicates at all.  Neither the implementation (dsat) nor
  the paper's proposal (psat) is the classical reading (qsat).
\<close>

definition pat :: "Formula.event qtrace \<Rightarrow> nat \<Rightarrow> event_data \<Rightarrow> event_data option" where
  "pat \<pi> k u = (if u \<in> known \<pi> k then Some u else None)"

abbreviation bitwise_rel :: "qrel \<Rightarrow> Formula.event qtrace \<Rightarrow> nat \<Rightarrow> event_data \<Rightarrow> event_data \<Rightarrow> bool"
  where "bitwise_rel \<equiv> \<lambda>r \<pi> i a b. (case r of RelEq \<Rightarrow> pat \<pi> i a = pat \<pi> i b
    | _ \<Rightarrow> rel_of r a b \<and> a \<in> known \<pi> i \<and> b \<in> known \<pi> i)"

abbreviation psat :: "Formula.event qtrace \<Rightarrow> (Formula.name \<rightharpoonup> nat \<Rightarrow> event_data list set) \<Rightarrow>
    event_data list \<Rightarrow> nat \<Rightarrow> qformula \<Rightarrow> bool"
  where "psat \<equiv> gsat bitwise_rel dom_rng"

theorem three_readings_of_equality_differ:
  defines "\<psi>\<^sub>1 \<equiv> QExists (QExists (QEq (Formula.Var 0) (Formula.Var 1)))"
      and "\<psi>\<^sub>2 \<equiv> QExists (QExists (QNeg (QEq (Formula.Var 0) (Formula.Var 1))))"
  shows "qsat (\<gamma> no_aux (STR ''e'') demo) Map.empty [] k \<psi>\<^sub>1"
    and "\<not> dsat (\<gamma> no_aux (STR ''e'') demo) Map.empty [] k \<psi>\<^sub>1"
    and "psat (\<gamma> no_aux (STR ''e'') demo) Map.empty [] k \<psi>\<^sub>1"
    and "qsat (\<gamma> no_aux (STR ''e'') demo) Map.empty [] k \<psi>\<^sub>2"
    and "dsat (\<gamma> no_aux (STR ''e'') demo) Map.empty [] k \<psi>\<^sub>2"
    and "\<not> psat (\<gamma> no_aux (STR ''e'') demo) Map.empty [] k \<psi>\<^sub>2"
proof -
  show "qsat (\<gamma> no_aux (STR ''e'') demo) Map.empty [] k \<psi>\<^sub>1"
    by (simp add: \<psi>\<^sub>1_def)
  show "\<not> dsat (\<gamma> no_aux (STR ''e'') demo) Map.empty [] k \<psi>\<^sub>1"
    by (simp add: \<psi>\<^sub>1_def)
  show "psat (\<gamma> no_aux (STR ''e'') demo) Map.empty [] k \<psi>\<^sub>1"
    by (simp add: \<psi>\<^sub>1_def pat_def)
  have ne: "(EInt 0 :: event_data) \<noteq> EString (STR '''')" by simp
  show "qsat (\<gamma> no_aux (STR ''e'') demo) Map.empty [] k \<psi>\<^sub>2"
    using ne by (auto simp: \<psi>\<^sub>2_def)
  show "dsat (\<gamma> no_aux (STR ''e'') demo) Map.empty [] k \<psi>\<^sub>2"
    by (simp add: \<psi>\<^sub>2_def)
  show "\<not> psat (\<gamma> no_aux (STR ''e'') demo) Map.empty [] k \<psi>\<^sub>2"
    by (simp add: \<psi>\<^sub>2_def pat_def)
qed

subsubsection \<open>A translation for the documented semantics\<close>

text \<open>
  Under ksat an equality is harmless in itself -- it is interpreted classically -- but it
  bounds every quantifier over a variable it mentions.  Priming does not repair that: a
  policy like "EXISTS x. (x \<noteq> c AND NOT p(x))" is satisfied by values outside the trace,
  and no priming makes those available to a seen-bounded quantifier.

  The translation below therefore emits no equality at all.  Instead of priming the
  constants as data, we prime them as events: the trace conversion adds, for every
  constant c of the policy, an event K c (c) with a predicate name K c reserved for that
  constant.  An equality x = c then becomes the lookup "P (K c)(x)", which holds for
  exactly the assignments with x = c, and contains no relation, so no quantifier is
  bounded.

  The result is stronger than rho_D: since rho_K produces no equality, all three
  semantics agree on its output, and it is correct for the documented semantics (ksat)
  as well as for the implemented one (dsat).  It also needs no assumption about the
  values in the trace -- only that the auxiliary predicate names are fresh.
\<close>

definition kaux :: "(event_data \<Rightarrow> Formula.name) \<Rightarrow> Formula.formula \<Rightarrow> nat \<Rightarrow> Formula.event list"
  where "kaux K \<phi> = (\<lambda>i. map (\<lambda>c. (K c, [c])) (prime_args \<phi>))"

lemma set_kaux: "set (kaux K \<phi> i) = (\<lambda>c. (K c, [c])) ` eq_consts \<phi>"
  by (simp add: kaux_def)

fun \<rho>\<^sub>K :: "Formula.name \<Rightarrow> (event_data \<Rightarrow> Formula.name) \<Rightarrow> Formula.formula \<Rightarrow> qformula" where
  "\<rho>\<^sub>K e K (Formula.Pred p ts) = QAnd (Ev e) (QPrev (QSince (QNeg (Ev e)) (QPred p ts)))"
| "\<rho>\<^sub>K e K (Formula.Eq (Formula.Var x) (Formula.Const c)) =
     QAnd (Ev e) (QSince QTT (QPred (K c) [Formula.Var x]))"
| "\<rho>\<^sub>K e K (Formula.Eq (Formula.Const c) (Formula.Var x)) =
     QAnd (Ev e) (QSince QTT (QPred (K c) [Formula.Var x]))"
| "\<rho>\<^sub>K e K (Formula.Eq t1 t2) = (if t1 = t2 then Ev e else QNeg QTT)"
| "\<rho>\<^sub>K e K (Formula.Less (Formula.Const c) (Formula.Const d)) =
    (if c < d then Ev e else QNeg QTT)"
| "\<rho>\<^sub>K e K (Formula.LessEq (Formula.Const c) (Formula.Const d)) =
    (if c \<le> d then Ev e else QNeg QTT)"
| "\<rho>\<^sub>K e K (Formula.Neg \<phi>) = QAnd (Ev e) (QNeg (\<rho>\<^sub>K e K \<phi>))"
| "\<rho>\<^sub>K e K (Formula.Or \<phi> \<psi>) = QOr (\<rho>\<^sub>K e K \<phi>) (\<rho>\<^sub>K e K \<psi>)"
| "\<rho>\<^sub>K e K (Formula.And \<phi> \<psi>) = QAnd (\<rho>\<^sub>K e K \<phi>) (\<rho>\<^sub>K e K \<psi>)"
| "\<rho>\<^sub>K e K (Formula.Exists \<phi>) = QExists (\<rho>\<^sub>K e K \<phi>)"
| "\<rho>\<^sub>K e K (Formula.Prev I \<phi>) = QAnd (Ev e) (QPrev (QSince (QNeg (Ev e)) (\<rho>\<^sub>K e K \<phi>)))"
| "\<rho>\<^sub>K e K (Formula.Since \<phi> I \<psi>) =
     QAnd (Ev e) (QSince (QOr (\<rho>\<^sub>K e K \<phi>) (QNeg (Ev e))) (\<rho>\<^sub>K e K \<psi>))"
| "\<rho>\<^sub>K e K _ = undefined"

text \<open>The translation emits no relation, so no quantifier of its output is bounded.\<close>

lemma has_rel_\<rho>\<^sub>K: "dsupported \<phi> \<Longrightarrow> \<not> has_rel (\<rho>\<^sub>K e K \<phi>)"
  by (induct \<phi> rule: \<rho>\<^sub>K.induct) (auto simp: QOr_def)

text \<open>
  On a formula without equality the three semantics cannot be told apart: the equality
  parameter is never consulted, and any two quantifier ranges that agree on
  equality-free formulas give the same verdict.
\<close>

lemma gsat_noeq:
  assumes rng: "\<And>\<phi> i. \<not> has_rel \<phi> \<Longrightarrow> rng \<phi> \<pi> i = rng' \<phi> \<pi> i"
  shows "\<not> has_rel \<psi> \<Longrightarrow> gsat eq rng \<pi> V v k \<psi> = gsat eq' rng' \<pi> V v k \<psi>"
proof (induct \<psi> arbitrary: V v k)
  case (QLet p n \<phi> \<psi>)
  then have "(\<lambda>i. {w. length w = n \<and> gsat eq rng \<pi> V w i \<phi>})
    = (\<lambda>i. {w. length w = n \<and> gsat eq' rng' \<pi> V w i \<phi>})" by auto
  with QLet show ?case by simp
qed (auto simp: rng)

lemma ksat_qsat: "\<not> has_rel \<psi> \<Longrightarrow> ksat \<pi> V v k \<psi> = qsat \<pi> V v k \<psi>"
  by (rule gsat_noeq) simp_all

lemma dsat_qsat_noeq: "\<not> has_rel \<psi> \<Longrightarrow> dsat \<pi> V v k \<psi> = qsat \<pi> V v k \<psi>"
  by (rule gsat_noeq) simp_all

context efree begin

text \<open>
  The lookup of a priming event is equivalent, at every separator position, to the
  equality it replaces -- and both are false elsewhere.
\<close>

lemma qsat_lookup:
  assumes K1: "(K c, [c]) \<in> set (A 0) \<union> \<Gamma> \<sigma> 0"
    and K2: "\<And>j r as. (r, as) \<in> set (A j) \<union> \<Gamma> \<sigma> j \<Longrightarrow> r = K c \<Longrightarrow> as = [c]"
    and K3: "K c \<noteq> e"
  shows "qsat (\<gamma> A e \<sigma>) Map.empty v k (QAnd (Ev e) (QSince QTT (QPred (K c) [Formula.Var x])))
       = qsat (\<gamma> A e \<sigma>) Map.empty v k (QAnd (Ev e) (QEq (Formula.Var x) (Formula.Const c)))"
proof (cases "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) k = (e, [])")
  case True
  have "qsat (\<gamma> A e \<sigma>) Map.empty v k (QSince QTT (QPred (K c) [Formula.Var x])) = (v ! x = c)"
  proof
    assume "qsat (\<gamma> A e \<sigma>) Map.empty v k (QSince QTT (QPred (K c) [Formula.Var x]))"
    then obtain j where j: "j \<le> k" "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) j = (K c, [v ! x])" by auto
    from \<Gamma>\<^sub>Q_cases[of j] j(2) K3
    have "(K c, [v ! x]) \<in> set (A (bidx A \<sigma> j)) \<union> \<Gamma> \<sigma> (bidx A \<sigma> j)" by auto
    from K2[OF this] show "v ! x = c" by simp
  next
    assume vx: "v ! x = c"
    from True obtain i where i: "k = \<iota> A \<sigma> i" using e_pos_iff by blast
    from block_mem_\<Gamma>\<^sub>Q[where A = A and e = e, OF fin K1] obtain j
      where j: "blk A \<sigma> 0 \<le> j" "j < \<iota> A \<sigma> 0" "\<Gamma>\<^sub>Q (\<gamma> A e \<sigma>) j = (K c, [c])" by blast
    from j(2) i have "j \<le> k" using \<iota>_mono[of 0 i A \<sigma>] by simp
    with j(3) vx show "qsat (\<gamma> A e \<sigma>) Map.empty v k (QSince QTT (QPred (K c) [Formula.Var x]))"
      by auto
  qed
  with True show ?thesis by simp
qed simp

lemma qsat_\<rho>\<^sub>K:
  assumes K1: "\<And>c. c \<in> C \<Longrightarrow> (K c, [c]) \<in> set (A 0) \<union> \<Gamma> \<sigma> 0"
    and K2: "\<And>j r as c. c \<in> C \<Longrightarrow> (r, as) \<in> set (A j) \<union> \<Gamma> \<sigma> j \<Longrightarrow> r = K c \<Longrightarrow> as = [c]"
    and K3: "\<And>c. K c \<noteq> e"
  shows "dsupported \<phi> \<Longrightarrow> eq_consts \<phi> \<subseteq> C \<Longrightarrow>
    qsat (\<gamma> A e \<sigma>) Map.empty v k (\<rho>\<^sub>K e K \<phi>) = qsat (\<gamma> A e \<sigma>) Map.empty v k (\<rho> e tn bn \<phi>)"
proof (induct \<phi> arbitrary: v k)
  case (Eq t1 t2)
  have look: "qsat (\<gamma> A e \<sigma>) Map.empty v k
        (QAnd (Ev e) (QSince QTT (QPred (K c) [Formula.Var x])))
      = qsat (\<gamma> A e \<sigma>) Map.empty v k (QAnd (Ev e) (QEq (Formula.Var x) (Formula.Const c)))"
    if "c \<in> C" for c x
  proof (rule qsat_lookup)
    show "(K c, [c]) \<in> set (A 0) \<union> \<Gamma> \<sigma> 0" by (rule K1[OF that])
    show "\<And>j r as. (r, as) \<in> set (A j) \<union> \<Gamma> \<sigma> j \<Longrightarrow> r = K c \<Longrightarrow> as = [c]"
      by (rule K2[OF that])
    show "K c \<noteq> e" by (rule K3)
  qed
  from dsupported_Eq_cases[OF Eq.prems(1)] show ?case
    using Eq.prems(2) look by (elim disjE exE) auto
next
  case (Less t1 t2)
  from dsupported_Less_cases[OF Less.prems(1)] show ?case by (elim exE) auto
next
  case (LessEq t1 t2)
  from dsupported_LessEq_cases[OF LessEq.prems(1)] show ?case by (elim exE) auto
qed auto

end

lemma \<rho>\<^sub>K_correct_qsat:
  assumes \<phi>: "dsupported \<phi>" "e \<notin> preds \<phi>" "\<And>c. K c \<notin> preds \<phi>"
    and K: "inj K" "\<And>c. K c \<noteq> e"
    and \<sigma>: "\<And>i. finite (\<Gamma> \<sigma> i)" "\<And>i. (e, []) \<notin> \<Gamma> \<sigma> i"
      "\<And>i r as c. (r, as) \<in> \<Gamma> \<sigma> i \<Longrightarrow> r \<noteq> K c"
  shows "qsat (\<gamma> (kaux K \<phi>) e \<sigma>) Map.empty v (\<iota> (kaux K \<phi>) \<sigma> i) (\<rho>\<^sub>K e K \<phi>)
     \<longleftrightarrow> Formula.sat \<sigma> Map.empty v i \<phi>"
proof -
  have db: "fst d \<notin> K ` eq_consts \<phi>" if "d \<in> \<Gamma> \<sigma> j" for d j
    using \<sigma>(3)[of "fst d" "snd d" j] that by auto
  have eN: "e \<notin> K ` eq_consts \<phi>"
    using K(2) by fastforce
  interpret efree e "K ` eq_consts \<phi>" "kaux K \<phi>" \<sigma>
    using \<sigma>(1,2) db eN K(1) by unfold_locales
      (auto simp: kaux_def distinct_map inj_on_def dest: injD)
  have K1: "(K c, [c]) \<in> set (kaux K \<phi> 0) \<union> \<Gamma> \<sigma> 0" if "c \<in> eq_consts \<phi>" for c
    using that by (auto simp: set_kaux)
  have K2: "as = [c]"
    if "c \<in> eq_consts \<phi>" "(r, as) \<in> set (kaux K \<phi> j) \<union> \<Gamma> \<sigma> j" "r = K c" for j r as c
    using that \<sigma>(3) K(1) by (auto simp: set_kaux dest: injD)
  have "qsat (\<gamma> (kaux K \<phi>) e \<sigma>) Map.empty v (\<iota> (kaux K \<phi>) \<sigma> i) (\<rho>\<^sub>K e K \<phi>)
      = qsat (\<gamma> (kaux K \<phi>) e \<sigma>) Map.empty v (\<iota> (kaux K \<phi>) \<sigma> i) (\<rho> e tn bn \<phi>)"
    by (rule qsat_\<rho>\<^sub>K[OF K1 K2 K(2) \<phi>(1) subset_refl])
  also have "\<dots> = Formula.sat \<sigma> Map.empty v i \<phi>"
    using \<phi>(3) dsupported_ivls[OF \<phi>(1)]
    by (intro \<rho>_correct_nonmetric[OF dsupported_supported[OF \<phi>(1)] \<phi>(2)]) auto
  finally show ?thesis .
qed

text \<open>
  Correctness for the documented semantics.  Only freshness of the auxiliary predicate
  names is assumed; nothing about the values in the trace.
\<close>

theorem \<rho>\<^sub>K_correct_ksat:
  assumes "dsupported \<phi>" "e \<notin> preds \<phi>" "\<And>c. K c \<notin> preds \<phi>"
    and "inj K" "\<And>c. K c \<noteq> e"
    and "\<And>i. finite (\<Gamma> \<sigma> i)" "\<And>i. (e, []) \<notin> \<Gamma> \<sigma> i"
      "\<And>i r as c. (r, as) \<in> \<Gamma> \<sigma> i \<Longrightarrow> r \<noteq> K c"
  shows "ksat (\<gamma> (kaux K \<phi>) e \<sigma>) Map.empty v (\<iota> (kaux K \<phi>) \<sigma> i) (\<rho>\<^sub>K e K \<phi>)
     \<longleftrightarrow> Formula.sat \<sigma> Map.empty v i \<phi>"
  using ksat_qsat[OF has_rel_\<rho>\<^sub>K[OF assms(1)]] \<rho>\<^sub>K_correct_qsat[OF assms] by simp

text \<open>
  The same translation is correct for the implemented semantics, without priming any
  values: it emits no relation, so dsat cannot differ from qsat on its output either.
\<close>

theorem \<rho>\<^sub>K_correct_dsat:
  assumes "dsupported \<phi>" "e \<notin> preds \<phi>" "\<And>c. K c \<notin> preds \<phi>"
    and "inj K" "\<And>c. K c \<noteq> e"
    and "\<And>i. finite (\<Gamma> \<sigma> i)" "\<And>i. (e, []) \<notin> \<Gamma> \<sigma> i"
      "\<And>i r as c. (r, as) \<in> \<Gamma> \<sigma> i \<Longrightarrow> r \<noteq> K c"
  shows "dsat (\<gamma> (kaux K \<phi>) e \<sigma>) Map.empty v (\<iota> (kaux K \<phi>) \<sigma> i) (\<rho>\<^sub>K e K \<phi>)
     \<longleftrightarrow> Formula.sat \<sigma> Map.empty v i \<phi>"
  using dsat_qsat_noeq[OF has_rel_\<rho>\<^sub>K[OF assms(1)]] \<rho>\<^sub>K_correct_qsat[OF assms] by simp

end
