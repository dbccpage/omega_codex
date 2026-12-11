import Aleph.«0.1.4.0.0.SeparationProgress»

/-!
# Aleph.«1.2.0.0.11.RuleCoverageBlindness»

AuthorityEffect: None.

Absorbed from `fm/lean/AnomalonCosmos/RuleCoverageBlindness.lean`.
Declarations keep their source statements and source names.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/


/-!
# Rule coverage blindness on Regime4, and the failed converse

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b,
`research/limit_and_observer/lean/LimitObserver.lean`
(`sealed_is_blind_where_covered`, `sealed_reads_admission_where_uncovered`,
`rival_separates_where_sealed_identifies`, `rival_agrees_where_uncovered`,
`separatesAt_eq_readsAt`, `behaviour_determines_separation`, `sealed_behaviour`,
`admission_only_behaviour`).

Layer: formal distinction. The module is not a structural obstruction, not an
operational specification and not a performed witnessing.

Two levels, kept apart.

Regime level (the value of this module). The legacy file works only on a pair of
Bool bits, so it says nothing about `MinimalSeparation.Regime4`. Here the
statements are about `Regime4`, `derivableWithRules` and `separable4`:
* `covered_context_identifies`: for every regime, rule list, context and pair of
  data, if the context's form is in the rule list then `derivableWithRules`
  agrees on the two plugged instances (hypothesis used: `c.form ∈ rules`).
* `full_coverage_no_rule_separation`: if every form index of the regime is in
  the rule list, no pair is separated under `derivableWithRules`.
* `rule_separation_converse_false` and `countermodel_explicit`: the converse of
  `MinimalSeparation.separableWithRules_implies_separable4` is false. The
  concrete regime `coveredRegime` (one datum pair, one unary form, one instance)
  has `separable4 coveredRegime 0 1` while the rule list `[0]` separates no pair
  at any well-formed context. Omega's `MinimalSeparation` states only the
  forward direction and has no countermodel; the legacy file has none either.
* Negative fixtures: `no_rules_separates` (the pair is separated with the empty
  rule list) and `uncovered_rule_still_separates` (the rule list `[1]` does not
  cover form 0, so coverage of the context's own form is what is needed).

Bool level (carried from the legacy file, trivial and labelled as such). The
declarations `sealedDerivable`, `admissionOnly`, `separatesAt`, `readsAt`,
`behaviour` are about a pair of Bools (coverage bit, admission bit), not about a
regime. `sealed_blind_where_covered_bool`, `sealed_reads_admission_bool`,
`rival_exists_bool`, `rival_agrees_bool`, `separatesAt_eq_readsAt_bool`,
`behaviour_determines_separation_bool`, `sealed_behaviour_bool`,
`admission_only_behaviour_bool` and `sixteen_readings_four_behaviours_bool` are
Bool-level facts, decided case by case. They are not regime results.

Provenance. The Bool-level declarations (`sealedDerivable`, `admissionOnly`,
`separatesAt`, `readsAt`, `behaviour` and the `_bool` theorems for blindness,
reading, rival and sealed/admission-only behaviour) follow the legacy file
closely, with a suffix and with `decide` in place of `rfl`; `separatesAt_eq_readsAt_bool`
and `behaviour_determines_separation_bool` are re-derived here with a different
structure. New here, with no legacy counterpart: all regime-level theorems
against `MinimalSeparation` (`covered_context_identifies`,
`full_coverage_no_rule_separation`, the countermodel and its fixtures),
`reading4`, `reading4_complete`, `tables`, `behaviourOf`, `tables_complete_bool`
and the preimage count in `sixteen_readings_four_behaviours_bool`.

Admissions: `S0_lean_core_host` (Lean 4 core host); the chosen readout at Bool
level is the pair (coverage, admission) with `sealedDerivable c a = c || a`
(the legacy transcription of `code/derivation/observe.py` line 52, not
re-checked here); the admission-only reading is supplied as a new Bool-level
reader; the chosen carrier at regime level is the explicit `Regime4` value
`coveredRegime` with `Nat` data. `DecidableEq` is used only through `decide` on
`Nat` and `List Nat`. The coverage of a form by a rule is the list membership
`c.form ∈ rules` of `derivableWithRules`, not a separate notion.

Restated against the legacy file: the legacy `separatesAt sealedDerivable true`
is the Bool shadow of `covered_context_identifies`; the Regime4 statements have
no legacy counterpart. The legacy hypothesis "coverage constant across data at a
fixed context" is built into the Bool signature `b coverage bi` and is stated
here in the docstring of `separatesAt` only. The sixteen readings are enumerated
as truth tables `reading4 t00 t01 t10 t11` and `reading4_complete` states that
every reading is one of them; the count of exactly four behaviours, with four preimages each, is a
`decide` over the enumeration `tables`. This is a count of behaviours, not a minimum: no
minimum or lower bound is claimed.

Left out: the legacy sections on refinement chains, growth and novelty are other
slices. OPEN: a characterisation of exactly which (regime, rule list, pair)
triples have `separable4` but no rule separation is not given; only the full
coverage sufficient condition and one explicit countermodel are carried.
-/
set_option autoImplicit false

namespace OmegaCodex.RuleCoverageBlindness

open OmegaCodex.MinimalSeparation

/-! ## Regime level -/

/-- A context whose form is covered by a rule identifies every pair of data under
`derivableWithRules`: both plugged instances have first component `c.form`, which
lies in `rules`. The coverage hypothesis `hcov` is the only hypothesis used. -/
theorem covered_context_identifies (r : Regime4) (rules : List Nat) (c : Ctx4)
    (hcov : c.form ∈ rules) (d d' : Nat) :
    derivableWithRules r rules (plug4 c d) ↔ derivableWithRules r rules (plug4 c d') :=
  ⟨fun _ => Or.inr hcov, fun _ => Or.inr hcov⟩

/-- If every form index of the regime is covered, no pair of data is separated
under `derivableWithRules` at any well-formed context. -/
theorem full_coverage_no_rule_separation (r : Regime4) (rules : List Nat)
    (hcov : ∀ k, k < r.forms.length → k ∈ rules) (d d' : Nat) :
    ¬ ∃ c : Ctx4, wfCtx4 r c ∧
      ¬ (derivableWithRules r rules (plug4 c d) ↔
          derivableWithRules r rules (plug4 c d')) := by
  rintro ⟨c, hwf, hne⟩
  exact hne (covered_context_identifies r rules c (hcov c.form hwf.1) d d')

/-- The countermodel: two data, one unary form, one instance carrying datum 0 at
form 0. -/
def coveredRegime : Regime4 := ⟨2, [1], [(0, [0])], []⟩

/-- The context with form 0 and one empty slot. -/
def holeCtx : Ctx4 := ⟨0, [none]⟩

/-- Explicit witnesses: the context `holeCtx` is well formed in `coveredRegime`,
and the plugged instance is derivable for datum 0 and not for datum 1. -/
theorem countermodel_explicit :
    wfCtx4 coveredRegime holeCtx ∧
    derivable4 coveredRegime (plug4 holeCtx 0) ∧
    ¬ derivable4 coveredRegime (plug4 holeCtx 1) := by
  decide

/-- `separable4` holds for the pair `0, 1` of `coveredRegime`. -/
theorem covered_separable4 : separable4 coveredRegime 0 1 :=
  ⟨holeCtx, countermodel_explicit.1, fun h => countermodel_explicit.2.2 (h.mp countermodel_explicit.2.1)⟩

/-- The same pair is not separated under the rule list `[0]`, at any context. -/
theorem covered_not_rule_separated (d d' : Nat) :
    ¬ ∃ c : Ctx4, wfCtx4 coveredRegime c ∧
      ¬ (derivableWithRules coveredRegime [0] (plug4 c d) ↔
          derivableWithRules coveredRegime [0] (plug4 c d')) := by
  refine full_coverage_no_rule_separation coveredRegime [0] ?_ d d'
  intro k hk
  have : k = 0 := by
    have : k < 1 := hk
    omega
  subst this
  decide

/-- **Main result.** The converse of `separableWithRules_implies_separable4` is
false: there are a regime, a rule list and a pair of data with `separable4` and
no separation under `derivableWithRules`. -/
theorem rule_separation_converse_false :
    ¬ ∀ (r : Regime4) (rules : List Nat) (d d' : Nat), separable4 r d d' →
      ∃ c : Ctx4, wfCtx4 r c ∧
        ¬ (derivableWithRules r rules (plug4 c d) ↔
            derivableWithRules r rules (plug4 c d')) :=
  fun h => covered_not_rule_separated 0 1 (h coveredRegime [0] 0 1 covered_separable4)

/-- Negative fixture: with the empty rule list the same pair is separated, so the
loss of separation in the countermodel comes from the rule `[0]`. -/
theorem no_rules_separates :
    ∃ c : Ctx4, wfCtx4 coveredRegime c ∧
      ¬ (derivableWithRules coveredRegime [] (plug4 c 0) ↔
          derivableWithRules coveredRegime [] (plug4 c 1)) :=
  ⟨holeCtx, countermodel_explicit.1, fun h => by
    rcases h.mp (Or.inl countermodel_explicit.2.1) with h1 | h1
    · exact countermodel_explicit.2.2 h1
    · revert h1; decide⟩

/-- Negative fixture: a rule list that does not contain the context's form (here
`[1]` against form 0) still separates, so coverage of the context's own form is
what blinds. -/
theorem uncovered_rule_still_separates :
    ∃ c : Ctx4, wfCtx4 coveredRegime c ∧
      ¬ (derivableWithRules coveredRegime [1] (plug4 c 0) ↔
          derivableWithRules coveredRegime [1] (plug4 c 1)) :=
  ⟨holeCtx, countermodel_explicit.1, fun h => by
    rcases h.mp (Or.inl countermodel_explicit.2.1) with h1 | h1
    · exact countermodel_explicit.2.2 h1
    · revert h1; decide⟩

/-! ## Bool level (not regime results) -/

/-- Bool level. The sealed reading of a pair of bits: coverage or admission. -/
def sealedDerivable (coverage admission : Bool) : Bool := coverage || admission

/-- Bool level. The admission-only reading. -/
def admissionOnly (_coverage admission : Bool) : Bool := admission

/-- Bool level. Whether a reading separates two admission bits at one coverage
value; coverage is the same for both data by construction. -/
def separatesAt (b : Bool → Bool → Bool) (coverage bi bj : Bool) : Bool :=
  b coverage bi != b coverage bj

/-- Bool level. Whether a reading varies with the admission bit at a coverage. -/
def readsAt (b : Bool → Bool → Bool) (coverage : Bool) : Bool :=
  b coverage false != b coverage true

/-- Bool level. The behaviour of a reading. -/
def behaviour (b : Bool → Bool → Bool) : Bool × Bool :=
  (readsAt b false, readsAt b true)

/-- Bool level. The sealed reading separates nothing where coverage holds. -/
theorem sealed_blind_where_covered_bool (bi bj : Bool) :
    separatesAt sealedDerivable true bi bj = false := by
  cases bi <;> cases bj <;> decide

/-- Bool level. Where coverage is absent the sealed reading separates exactly
when the admission bits differ. -/
theorem sealed_reads_admission_bool (bi bj : Bool) :
    separatesAt sealedDerivable false bi bj = (bi != bj) := by
  cases bi <;> cases bj <;> decide

/-- Bool level. At a covered context with admission bits `true, false` the sealed
reading identifies the pair and the admission-only reading separates it. -/
theorem rival_exists_bool :
    separatesAt sealedDerivable true true false = false ∧
    separatesAt admissionOnly true true false = true := by
  decide

/-- Bool level. The admission-only reading agrees with the sealed one wherever
coverage is absent. -/
theorem rival_agrees_bool (bi bj : Bool) :
    separatesAt admissionOnly false bi bj = separatesAt sealedDerivable false bi bj := by
  cases bi <;> cases bj <;> decide

/-- Bool level. Separation at a context factors through `readsAt`. -/
theorem separatesAt_eq_readsAt_bool (b : Bool → Bool → Bool) (coverage bi bj : Bool) :
    separatesAt b coverage bi bj = (readsAt b coverage && (bi != bj)) := by
  unfold separatesAt readsAt
  cases bi <;> cases bj <;>
    generalize b coverage false = x <;> generalize b coverage true = y <;>
    cases x <;> cases y <;> decide

/-- Bool level. Readings with equal behaviour separate the same pairs. -/
theorem behaviour_determines_separation_bool
    (b b' : Bool → Bool → Bool) (h : behaviour b = behaviour b')
    (coverage bi bj : Bool) :
    separatesAt b coverage bi bj = separatesAt b' coverage bi bj := by
  have key : ∀ cv : Bool, readsAt b cv = readsAt b' cv := by
    intro cv
    cases cv
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  rw [separatesAt_eq_readsAt_bool, separatesAt_eq_readsAt_bool, key coverage]

/-- Bool level. The sealed reading reads the admission bit only where coverage is
absent. -/
theorem sealed_behaviour_bool : behaviour sealedDerivable = (true, false) := by
  decide

/-- Bool level. The admission-only reading reads the admission bit everywhere. -/
theorem admission_only_behaviour_bool : behaviour admissionOnly = (true, true) := by
  decide

/-- Bool level. The truth table of a reading, as four bits
(coverage, admission) = (false,false), (false,true), (true,false), (true,true). -/
def reading4 (t00 t01 t10 t11 : Bool) : Bool → Bool → Bool
  | false, false => t00
  | false, true => t01
  | true, false => t10
  | true, true => t11

/-- Bool level. Every reading is one of the sixteen truth tables. -/
theorem reading4_complete (b : Bool → Bool → Bool) :
    b = reading4 (b false false) (b false true) (b true false) (b true true) := by
  funext x y
  cases x <;> cases y <;> rfl

/-- Bool level. The sixteen truth tables, as an explicit enumeration. -/
def tables : List (Bool × Bool × Bool × Bool) :=
  [false, true].flatMap fun a => [false, true].flatMap fun b =>
    [false, true].flatMap fun c => [false, true].map fun d => (a, b, c, d)

/-- Bool level. The behaviour of the reading with a given truth table. -/
def behaviourOf (t : Bool × Bool × Bool × Bool) : Bool × Bool :=
  behaviour (reading4 t.1 t.2.1 t.2.2.1 t.2.2.2)

/-- Bool level. The enumeration lists every truth table, and has 16 entries. -/
theorem tables_complete_bool :
    tables.length = 16 ∧ ∀ a b c d : Bool, (a, b, c, d) ∈ tables := by
  decide

/-- Bool level. The behaviour map on the sixteen tables takes exactly four
values: each of the four pairs has exactly four preimages, and these four
classes account for all sixteen tables, so no other value occurs. -/
theorem sixteen_readings_four_behaviours_bool :
    (tables.filter fun t => behaviourOf t == (true, true)).length = 4 ∧
    (tables.filter fun t => behaviourOf t == (true, false)).length = 4 ∧
    (tables.filter fun t => behaviourOf t == (false, true)).length = 4 ∧
    (tables.filter fun t => behaviourOf t == (false, false)).length = 4 ∧
    (tables.filter fun t => behaviourOf t == (true, true) ||
        behaviourOf t == (true, false) || behaviourOf t == (false, true) ||
        behaviourOf t == (false, false)).length = tables.length := by
  decide

end OmegaCodex.RuleCoverageBlindness

#print axioms OmegaCodex.RuleCoverageBlindness.full_coverage_no_rule_separation
#print axioms OmegaCodex.RuleCoverageBlindness.covered_context_identifies
