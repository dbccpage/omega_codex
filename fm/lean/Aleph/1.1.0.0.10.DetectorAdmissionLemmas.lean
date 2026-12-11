/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/DetectorAdmissionLemmas.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Detector admission Lemmas A, B, C: screening, two-signal table, threshold gate

Source: PFP (github.com/dbccpage/proposal_fidelity_protocol_pfp) at revision
`8050c66900899771766f33e8f5fdd200b7dd9120`. Lemma C is Paper 003 Appendix A.4. Paths and declarations used:
* `education/004_oepfp/lean4/ThymusScreening.lean` (`sound_all_iff`,
  `never_rejects_all_iff`, `both_all_iff`, `self_panel_soundness`, `control_admitted`,
  `control_fires_count`, `control_not_sound`, `control_implication_fails`), read for the
  statements only; it was never rebuilt at Lean 4.33;
* `papers/pfp/003_pfp_host_admitted_failure_detectors/paper.md` (Appendix A.1, A.2, A.3,
  A.5) and `papers/pfp/publication/author_review_2026_10_23/003/` (`paper.md`,
  `code/detector_lemmas.py`: `gate`, `hill_activates`, `sum_threshold_activates`,
  `sound_for_every_panel`, `rejects_no_harmless_rule`; `code/danger_gate.py`;
  `code/tests/test_two_signals_one_detector.py`);
* `wiki/EIS-Two-Signal-Gate.md` and `eis/domain/danger_gate.py` (the current table).

Layer: operational specification. A declared decision table and a declared screening rule
are fixed, and their formal consequences are derived. It is not a claim about any deployed
system, not a statement that any detector is correct, and not a performed witnessing.

Content, with the Lean names.
Screening (Lemma C), for `P E : U -> Bool` and panels `S : List U`. `sound_all_iff`:
screening is sound for every panel iff `E x = true -> P x = true` pointwise.
`never_rejects_all_iff`: screening never rejects a harmless rule for any panel iff
`P x = true -> E x = true` pointwise. `both_all_iff`: both iff `E x = P x` pointwise.
Self panel (`E = P = d`): `admitBool_iff` equates the Bool gate `admitBool d S`
(`S.all (!d .)`) with the Prop `admits d S`; `self_panel_zero_false_positives` states that
an admitted panel has `falsePositives d S = 0`; `self_panel_sound` is the soundness
instance; `zero_false_positives_iff_admitted` is the converse. Countermodel: a two-record
universe, a screen that keys on a name (constant false) and an executed predicate that
fires on one record: `name_screen_admits`, `name_screen_fires_once`,
`name_screen_not_sound`, `name_screen_violates_implication`.
Two-signal tables. Signal 1 is present iff the match count `m >= 1`; Signal 2 is
`Option Severity` (absent or present at one of four severities). `gateBaseline` is the
table of Paper 003 Appendix A.1 (the superseded baseline; the paper itself points to A.5
for the later change): none TOLERATED; S1 only DIAGNOSTIC_ONLY; S2 only DEFENSIVE_LOCKDOWN
if high or critical, else DIAGNOSTIC_ONLY; both QUARANTINED if high or critical, else
DEFENSIVE_LOCKDOWN. `gateCurrent` is the table of the wiki page and `danger_gate.py`: none
TOLERATED; S1 only DIAGNOSTIC_ONLY; S2 only DIAGNOSTIC_ONLY at every severity; both
QUARANTINED if high or critical, else DEFENSIVE_LOCKDOWN. `tables_differ_iff` states that
the two tables differ exactly on the cell S1 absent and S2 present at high or critical,
and `tables_agree_off_cell` the converse reading.
Lemma A (derived Signal 2 `g : Nat -> Option Severity`, decision at count `m` is
`tbl (decide (0 < m)) (g m)`): `derived_decision_zero` and `derived_decision_pos` give the
explicit function of `m`; `lemma_a_reach_current` and `lemma_a_reach_baseline` are the
reachability iffs for DIAGNOSTIC_ONLY under each table; `lemma_a_two_outcomes_current`
and `lemma_a_two_outcomes_baseline` state that when Signal 2 is present iff `m >= 1` at one
severity `sigma`, only TOLERATED and the both-present outcome occur and both occur.
Lemma B (Hill gate, cleared denominators, natural exponent): `hillFires p q K n S` is
`p * (K^n + S^n) <= q * S^n`, the threshold being `t = p/q`. `hill_iff_difference`:
for `p <= q` it holds iff `(q - p) * S^n >= p * K^n`. `hill_half_iff`: at `p = 1, q = 2`
and `n >= 1` it holds iff `K <= S`. `hill_zero_threshold` (t = 0, always fires),
`hill_one_threshold_never` (t = 1, never fires for `K > 0`, `q > 0`),
`hill_one_sensor_suffices` (signals summed; one sensor of value at least `K` suffices at
`t = 1/2`, any `n`), `hill_monotone` and `hill_one_sensor_every_threshold` (monotone in the
sum; one sensor that fires alone suffices at every `p <= q`), `sum_bounded_count` and
`hill_half_bounded_count` (if every signal is at most `u` and the sum reaches `T`, then
`T <= posCount xs * u`, with `posCount` the number of positive entries; at `t = 1/2`,
`K <= posCount xs * u`, so at least `ceil(K/u)` positive signals), `hill_half_count_attained`
(`ceil(K/u)` copies of `u` fire the gate: the bound is attained for all `K`, `n`, `u > 0`;
`hill_half_count_minimum` is the ceiling form `(K+u-1)/u <= posCount xs`); fixtures `bounded_count_needs_cap` (sum fixture), `bounded_count_one_fewer_fails`
and `bounded_count_two_reach` (through `hillFires 1 2 5 1`), `zero_padding_separates_counts`.
`hill_one_sensor_every_threshold` is conditional: if a single signal `x` in the list fires
the gate alone then the sum fires it; it says nothing at `t = 1` with `K > 0` (there the
hypothesis cannot hold, `hill_one_threshold_never`) and does not claim that some single
value fires for each `p < q`; that existence is not carried.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Bool-valued screened and executed predicates supplied (`P`, `E`), no decidability class.
* Panels are `List U` (finite, repetition allowed); every statement quantifies over members.
* Severity scale of four values `low < medium < high < critical`, supplied as an
  inductive type; Signal 2 present or absent is `Option Severity`; "defect count positive
  means present" is not modelled, only presence.
* Match count `m : Nat`; Signal 1 present iff `0 < m`.
* Nat scaling: the Hill threshold is `p/q` with natural `p`, `q`; signals and `K` are
  natural numbers (nonnegative rational data after a common denominator; no theorem here
  states the scale invariance). `q = 0` is admitted by the statements (the ratio `p/q` is
  then undefined and the inequality reads `p*(K^n+S^n) <= 0`); read `t = p/q` only for
  `q > 0`. No real-valued statement is made.
* Natural exponent `n >= 1` only.

Restated.
* The legacy two-signal table of Paper 003 A.1 and the current gate differ; both are
  defined, and the difference is located exactly (`tables_differ_iff`).
* The paper states Lemma A part 2 for the baseline. It is carried for the baseline
  (`lemma_a_reach_baseline`); for the current table the correct condition differs:
  DIAGNOSTIC_ONLY is reachable iff some `m >= 1` has `g m` absent, or `g 0` is present at
  any severity (`lemma_a_reach_current`). The low or medium restriction is dropped.
* "The decision depends on `m` alone" is not carried as a bare statement (substitution);
  the explicit function of `m` is given instead.
* The legacy checks use 13 Signal 2 values and counts 0..3 by enumeration; here `g` is an
  arbitrary function on all of `Nat` into five Signal 2 values, with proofs.
* The legacy Hill gate is over rationals with real exponent in the prose proof; here it is
  a cleared-denominator natural-number statement for integer `n >= 1`. The repository
  default exponent `n = 5/2` is not covered and stays a prose claim.
* The count is of positive entries (as in the legacy wording), not of list length.
* The legacy Lemma C Lean file used other names; names are changed and the proofs are new.

Left out: the exponent `5/2` and every non-integer exponent; the real-valued Hill
inequality `theta >= K (t/(1-t))^(1/n)` (needs roots); Lemma B part 2 second half (the
`(n,K,t)` gate equals the `(1,theta*,1/2)` gate, needs roots); the exact ceiling form
`ceil(theta*/u)` for `t != 1/2` (the bound `T <= posCount xs * u` and its attainment at `t = 1/2` are carried); the Signal 2 producer whitelist,
the closed registry of danger kinds and the independence check; the Python
enumerations (28,561 functions, 4,096 predicate pairs); any deployed-system reading.

Negative fixtures. `hill_iff_needs_p_le_q` shows `p <= q` is needed in
`hill_iff_difference` (truncated subtraction). `hill_half_needs_positive_exponent` shows
`n >= 1` is needed in `hill_half_iff`. `hill_one_needs_positive_K` shows `K > 0` is needed
for t = 1. The two-record screen fixture shows that admission by a screen that does not
test the executed predicate is not soundness (`E x -> P x` fails). `tables_differ_example`
is a decided cell where the two tables disagree.

Bound and minimum: `sum_bounded_count` and `hill_half_bounded_count` are a lower bound.
TASK: reach the threshold (sum at least `T`, or the gate at `t = 1/2` firing). COMPARISON
CLASS: lists of naturals with every entry at most `u`. COST MEASURE: number of positive
entries. `hill_half_count_attained` shows attainment at `ceil(K/u)` for `u > 0` and every `n`,
so at `t = 1/2` (with `n >= 1` for the bound) it is a minimum over that class; for other thresholds only the sum bound
`T <= posCount xs * u` is carried. The threshold equivalences are equalities of
predicates, not minima.
-/

namespace WitnessedDifference.DetectorAdmissionLemmas

/-! ## Lemma C: panel screening -/

section Screening

variable {U : Type}

/-- The screen admits the rule on panel `S`: no member satisfies the screened predicate. -/
def admits (P : U → Bool) (S : List U) : Prop := ∀ x, x ∈ S → P x = false

/-- The executed rule fires on panel `S`: some member satisfies the executed predicate. -/
def fires (E : U → Bool) (S : List U) : Prop := ∃ x, x ∈ S ∧ E x = true

/-- Screening is sound on `S`: admitted implies not firing. -/
def soundOn (P E : U → Bool) (S : List U) : Prop := admits P S → ¬ fires E S

/-- Screening rejects no harmless rule on `S`: not firing implies admitted. -/
def keepsHarmless (P E : U → Bool) (S : List U) : Prop := ¬ fires E S → admits P S

theorem sound_all_iff (P E : U → Bool) :
    (∀ S : List U, soundOn P E S) ↔ (∀ x, E x = true → P x = true) := by
  constructor
  · intro h x hE
    cases hP : P x with
    | true => rfl
    | false =>
      have hadm : admits P [x] := fun y hy => by
        have : y = x := List.mem_singleton.mp hy
        rw [this]; exact hP
      exact absurd ⟨x, List.mem_singleton_self x, hE⟩ (h [x] hadm)
  · intro h S hadm ⟨x, hx, hE⟩
    have h1 : P x = true := h x hE
    have h2 : P x = false := hadm x hx
    rw [h2] at h1
    exact Bool.noConfusion h1

theorem never_rejects_all_iff (P E : U → Bool) :
    (∀ S : List U, keepsHarmless P E S) ↔ (∀ x, P x = true → E x = true) := by
  constructor
  · intro h x hP
    cases hE : E x with
    | true => rfl
    | false =>
      have hnf : ¬ fires E [x] := fun ⟨y, hy, hEy⟩ => by
        have : y = x := List.mem_singleton.mp hy
        rw [this, hE] at hEy
        exact Bool.noConfusion hEy
      have h2 : P x = false := h [x] hnf x (List.mem_singleton_self x)
      rw [h2] at hP
      exact Bool.noConfusion hP
  · intro h S hnf x hx
    cases hP : P x with
    | false => rfl
    | true => exact absurd ⟨x, hx, h x hP⟩ hnf

theorem both_all_iff (P E : U → Bool) :
    ((∀ S : List U, soundOn P E S) ∧ (∀ S : List U, keepsHarmless P E S)) ↔
      (∀ x, E x = P x) := by
  constructor
  · intro ⟨h1, h2⟩ x
    have a := (sound_all_iff P E).mp h1 x
    have b := (never_rejects_all_iff P E).mp h2 x
    cases hE : E x with
    | true => exact (a hE).symm
    | false =>
      cases hP : P x with
      | false => rfl
      | true =>
        have := b hP
        rw [hE] at this
        exact Bool.noConfusion this
  · intro h
    exact ⟨(sound_all_iff P E).mpr (fun x hE => (h x).symm.trans hE),
      (never_rejects_all_iff P E).mpr (fun x hP => (h x).trans hP)⟩

/-- The Bool admission gate for the self panel case: every panel item is not detected. -/
def admitBool (d : U → Bool) (S : List U) : Bool := S.all (fun s => !d s)

/-- Number of panel items on which `d` fires. -/
def falsePositives (d : U → Bool) (S : List U) : Nat := (S.filter d).length

theorem admitBool_iff (d : U → Bool) (S : List U) :
    admitBool d S = true ↔ admits d S := by
  induction S with
  | nil => exact ⟨fun _ x hx => (nomatch hx), fun _ => rfl⟩
  | cons a t ih =>
    unfold admitBool at *
    rw [List.all_cons]
    constructor
    · intro h
      cases hd : d a with
      | true => rw [hd] at h; exact Bool.noConfusion h
      | false =>
        rw [hd] at h
        have ht : admits d t := ih.mp h
        intro y hy
        cases List.mem_cons.mp hy with
        | inl e => rw [e]; exact hd
        | inr m => exact ht y m
    · intro h
      have ha : d a = false := h a (List.mem_cons_self ..)
      have ht : admits d t := fun y hy => h y (List.mem_cons_of_mem a hy)
      rw [ha]
      exact ih.mpr ht

theorem self_panel_zero_false_positives (d : U → Bool) (S : List U)
    (h : admits d S) : falsePositives d S = 0 := by
  induction S with
  | nil => rfl
  | cons a t ih =>
    have ha : d a = false := h a (List.mem_cons_self ..)
    have ht : admits d t := fun y hy => h y (List.mem_cons_of_mem a hy)
    unfold falsePositives at *
    rw [List.filter_cons_of_neg (by rw [ha]; decide)]
    exact ih ht

theorem zero_false_positives_iff_admitted (d : U → Bool) (S : List U) :
    falsePositives d S = 0 ↔ admits d S := by
  induction S with
  | nil => exact ⟨fun _ x hx => (nomatch hx), fun _ => rfl⟩
  | cons a t ih =>
    constructor
    · intro h
      unfold falsePositives at h
      cases ha : d a with
      | true =>
        rw [List.filter_cons_of_pos (by rw [ha])] at h
        exact absurd h (Nat.succ_ne_zero _)
      | false =>
        rw [List.filter_cons_of_neg (by rw [ha]; decide)] at h
        have ht : admits d t := ih.mp h
        intro y hy
        cases List.mem_cons.mp hy with
        | inl e => rw [e]; exact ha
        | inr m => exact ht y m
    · intro h
      exact self_panel_zero_false_positives d _ h

theorem self_panel_sound (d : U → Bool) (S : List U) : soundOn d d S :=
  (sound_all_iff d d).mpr (fun _ hx => hx) S

end Screening

/-- Two-record universe for the name-versus-structure countermodel. -/
inductive Rec where
  | bareClaim
  | grounded
  deriving DecidableEq

/-- A screen that keys on a name and never flags any record. -/
def screenByName : Rec → Bool := fun _ => false

/-- The executed predicate fires on the record carrying no witness. -/
def executedNoWitness : Rec → Bool
  | .bareClaim => true
  | .grounded => false

theorem name_screen_admits : admits screenByName [Rec.bareClaim] := by
  intro x _
  rfl

theorem name_screen_fires_once : falsePositives executedNoWitness [Rec.bareClaim] = 1 := by
  decide

theorem name_screen_not_sound : ¬ soundOn screenByName executedNoWitness [Rec.bareClaim] := by
  intro h
  exact h name_screen_admits ⟨Rec.bareClaim, List.mem_singleton_self _, rfl⟩

theorem name_screen_violates_implication :
    ¬ (∀ x, executedNoWitness x = true → screenByName x = true) := by
  intro h
  have := h Rec.bareClaim rfl
  exact Bool.noConfusion this

/-! ## Two-signal tables -/

/-- Signal 2 severity scale (supplied). -/
inductive Severity where
  | low | medium | high | critical
  deriving DecidableEq

/-- Gate outcomes. -/
inductive Decision where
  | tolerated | diagnosticOnly | defensiveLockdown | quarantined
  deriving DecidableEq

/-- High or critical severity. -/
def isSevere : Severity → Bool
  | .low => false
  | .medium => false
  | .high => true
  | .critical => true

/-- Outcome when both signals are present (same in both tables). -/
def bothOutcome (s : Severity) : Decision :=
  if isSevere s then .quarantined else .defensiveLockdown

/-- Superseded baseline of Paper 003 Appendix A.1: Signal 2 alone at high or critical
severity gives a lockdown. Arguments: Signal 1 present, Signal 2. -/
def gateBaseline : Bool → Option Severity → Decision
  | false, none => .tolerated
  | true, none => .diagnosticOnly
  | false, some s => if isSevere s then .defensiveLockdown else .diagnosticOnly
  | true, some s => bothOutcome s

/-- Current gate (wiki page and `danger_gate.py`): Signal 2 alone is diagnostic at every
severity. -/
def gateCurrent : Bool → Option Severity → Decision
  | false, none => .tolerated
  | true, none => .diagnosticOnly
  | false, some _ => .diagnosticOnly
  | true, some s => bothOutcome s

theorem tables_differ_iff (a : Bool) (o : Option Severity) :
    gateBaseline a o ≠ gateCurrent a o ↔
      (a = false ∧ ∃ s, o = some s ∧ isSevere s = true) := by
  cases a with
  | false =>
    cases o with
    | none => exact ⟨fun h => absurd rfl h, fun ⟨_, s, h, _⟩ => nomatch h⟩
    | some s =>
      cases s with
      | low => exact ⟨fun h => absurd rfl h, fun ⟨_, t, h, hs⟩ => by
          cases h; exact Bool.noConfusion hs⟩
      | medium => exact ⟨fun h => absurd rfl h, fun ⟨_, t, h, hs⟩ => by
          cases h; exact Bool.noConfusion hs⟩
      | high => exact ⟨fun _ => ⟨rfl, _, rfl, rfl⟩, fun _ => fun h => Decision.noConfusion h⟩
      | critical => exact ⟨fun _ => ⟨rfl, _, rfl, rfl⟩, fun _ => fun h => Decision.noConfusion h⟩
  | true =>
    exact ⟨fun h => by
        cases o with
        | none => exact absurd rfl h
        | some s => exact absurd rfl h,
      fun ⟨h, _⟩ => Bool.noConfusion h⟩

theorem tables_agree_off_cell (a : Bool) (o : Option Severity)
    (h : ¬ (a = false ∧ ∃ s, o = some s ∧ isSevere s = true)) :
    gateBaseline a o = gateCurrent a o :=
  Decidable.byContradiction fun hne => h ((tables_differ_iff a o).mp hne)

theorem tables_differ_example :
    gateBaseline false (some .critical) = .defensiveLockdown ∧
    gateCurrent false (some .critical) = .diagnosticOnly := by
  decide

/-! ## Lemma A: a derived Signal 2 -/

/-- Decision at match count `m` when Signal 2 is derived as `g m`. -/
def derived (tbl : Bool → Option Severity → Decision) (g : Nat → Option Severity)
    (m : Nat) : Decision :=
  tbl (decide (0 < m)) (g m)

theorem derived_decision_zero (tbl : Bool → Option Severity → Decision)
    (g : Nat → Option Severity) : derived tbl g 0 = tbl false (g 0) := rfl

theorem derived_decision_pos (tbl : Bool → Option Severity → Decision)
    (g : Nat → Option Severity) (m : Nat) (h : 0 < m) :
    derived tbl g m = tbl true (g m) := by
  unfold derived
  rw [decide_eq_true h]

theorem lemma_a_reach_baseline (g : Nat → Option Severity) :
    (∃ m, derived gateBaseline g m = .diagnosticOnly) ↔
      ((∃ m, 0 < m ∧ g m = none) ∨
        (∃ s, g 0 = some s ∧ isSevere s = false)) := by
  constructor
  · intro ⟨m, h⟩
    cases m with
    | zero =>
      rw [derived_decision_zero] at h
      cases hg : g 0 with
      | none => rw [hg] at h; exact Decision.noConfusion h
      | some s =>
        rw [hg] at h
        refine Or.inr ⟨s, rfl, ?_⟩
        cases s <;> first | rfl | exact Decision.noConfusion h
    | succ k =>
      rw [derived_decision_pos _ _ _ (Nat.succ_pos k)] at h
      cases hg : g (k+1) with
      | none => exact Or.inl ⟨k+1, Nat.succ_pos k, hg⟩
      | some s =>
        rw [hg] at h
        cases s <;> exact Decision.noConfusion h
  · intro h
    rcases h with ⟨m, hm, hg⟩ | ⟨s, hg, hs⟩
    · refine ⟨m, ?_⟩
      rw [derived_decision_pos _ _ _ hm, hg]; rfl
    · refine ⟨0, ?_⟩
      rw [derived_decision_zero, hg]
      cases s <;> first | rfl | exact Bool.noConfusion hs

theorem lemma_a_reach_current (g : Nat → Option Severity) :
    (∃ m, derived gateCurrent g m = .diagnosticOnly) ↔
      ((∃ m, 0 < m ∧ g m = none) ∨ (∃ s, g 0 = some s)) := by
  constructor
  · intro ⟨m, h⟩
    cases m with
    | zero =>
      rw [derived_decision_zero] at h
      cases hg : g 0 with
      | none => rw [hg] at h; exact Decision.noConfusion h
      | some s => exact Or.inr ⟨s, rfl⟩
    | succ k =>
      rw [derived_decision_pos _ _ _ (Nat.succ_pos k)] at h
      cases hg : g (k+1) with
      | none => exact Or.inl ⟨k+1, Nat.succ_pos k, hg⟩
      | some s =>
        rw [hg] at h
        cases s <;> exact Decision.noConfusion h
  · intro h
    rcases h with ⟨m, hm, hg⟩ | ⟨s, hg⟩
    · refine ⟨m, ?_⟩
      rw [derived_decision_pos _ _ _ hm, hg]; rfl
    · refine ⟨0, ?_⟩
      rw [derived_decision_zero, hg]; rfl

/-- Signal 2 present iff Signal 1 is, at one fixed severity. -/
def sameSeverity (σ : Severity) (m : Nat) : Option Severity :=
  if 0 < m then some σ else none

theorem lemma_a_two_outcomes_current (σ : Severity) :
    (∀ m, derived gateCurrent (sameSeverity σ) m = .tolerated ∨
          derived gateCurrent (sameSeverity σ) m = bothOutcome σ) ∧
    derived gateCurrent (sameSeverity σ) 0 = .tolerated ∧
    derived gateCurrent (sameSeverity σ) 1 = bothOutcome σ ∧
    bothOutcome σ ≠ .tolerated ∧ bothOutcome σ ≠ .diagnosticOnly := by
  refine ⟨fun m => ?_, rfl, rfl, ?_, ?_⟩
  · cases m with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr rfl
  · cases σ <;> decide
  · cases σ <;> decide

theorem lemma_a_two_outcomes_baseline (σ : Severity) :
    (∀ m, derived gateBaseline (sameSeverity σ) m = .tolerated ∨
          derived gateBaseline (sameSeverity σ) m = bothOutcome σ) ∧
    derived gateBaseline (sameSeverity σ) 0 = .tolerated ∧
    derived gateBaseline (sameSeverity σ) 1 = bothOutcome σ ∧
    bothOutcome σ ≠ .tolerated := by
  refine ⟨fun m => ?_, rfl, rfl, ?_⟩
  · cases m with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr rfl
  · cases σ <;> decide

/-! ## Lemma B: Hill gate in cleared denominators -/

/-- Hill gate at threshold `p / q`: `S^n / (K^n + S^n) >= p / q`, cleared of denominators. -/
def hillFires (p q K n S : Nat) : Prop := p * (K ^ n + S ^ n) ≤ q * S ^ n

theorem hill_iff_difference (p q K n S : Nat) (hpq : p ≤ q) :
    hillFires p q K n S ↔ p * K ^ n ≤ (q - p) * S ^ n := by
  unfold hillFires
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hpq
  have e : p + r - p = r := by omega
  rw [e, Nat.mul_add, Nat.add_mul]
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem hill_half_iff (K n S : Nat) (hn : 1 ≤ n) : hillFires 1 2 K n S ↔ K ≤ S := by
  rw [hill_iff_difference 1 2 K n S (by omega)]
  have e : (2 - 1) = 1 := rfl
  rw [e, Nat.one_mul, Nat.one_mul]
  exact Nat.pow_le_pow_iff_left (by omega)

theorem hill_zero_threshold (q K n S : Nat) : hillFires 0 q K n S := by
  unfold hillFires
  rw [Nat.zero_mul]
  exact Nat.zero_le _

theorem hill_one_threshold_never (q K n S : Nat) (hq : 0 < q) (hK : 0 < K) :
    ¬ hillFires q q K n S := by
  unfold hillFires
  intro h
  have hp : 0 < K ^ n := Nat.pow_pos hK
  rw [Nat.mul_add] at h
  have : 0 < q * K ^ n := Nat.mul_pos hq hp
  omega

theorem mem_le_sum (x : Nat) (xs : List Nat) (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => exact (nomatch hx)
  | cons a t ih =>
    rw [List.sum_cons]
    cases List.mem_cons.mp hx with
    | inl e => rw [e]; omega
    | inr m => have := ih m; omega

theorem hill_monotone (p q K n S S' : Nat) (hpq : p ≤ q) (hS : S ≤ S')
    (h : hillFires p q K n S) : hillFires p q K n S' := by
  rw [hill_iff_difference p q K n S hpq] at h
  rw [hill_iff_difference p q K n S' hpq]
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS n))

theorem hill_one_sensor_every_threshold (p q K n x : Nat) (xs : List Nat) (hpq : p ≤ q)
    (hx : x ∈ xs) (h : hillFires p q K n x) : hillFires p q K n xs.sum :=
  hill_monotone p q K n x xs.sum hpq (mem_le_sum x xs hx) h

theorem hill_one_sensor_suffices (K n : Nat) (xs : List Nat) (x : Nat)
    (hx : x ∈ xs) (hK : K ≤ x) : hillFires 1 2 K n xs.sum := by
  cases n with
  | zero => unfold hillFires; rw [Nat.pow_zero, Nat.pow_zero]; decide
  | succ k =>
    rw [hill_half_iff K (k+1) _ (Nat.succ_pos k)]
    exact Nat.le_trans hK (mem_le_sum x xs hx)

/-- Number of positive entries of a signal list. -/
def posCount (xs : List Nat) : Nat := (xs.filter (fun x => decide (0 < x))).length

theorem sum_le_posCount_mul (xs : List Nat) (u : Nat) (hu : ∀ x, x ∈ xs → x ≤ u) :
    xs.sum ≤ posCount xs * u := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    have h1 := hu a (List.mem_cons_self ..)
    have h2 := ih (fun y hy => hu y (List.mem_cons_of_mem a hy))
    unfold posCount at *
    rw [List.sum_cons]
    cases Nat.eq_zero_or_pos a with
    | inl a0 =>
      rw [List.filter_cons_of_neg (by rw [a0]; decide)]
      omega
    | inr a0 =>
      rw [List.filter_cons_of_pos (by rw [decide_eq_true a0]), List.length_cons,
        Nat.succ_mul]
      omega

/-- Lower bound (cleared form of legacy Lemma B part 3, second half).
TASK: make the summed signals reach `T`. COMPARISON CLASS: all lists of natural numbers
whose entries are each at most `u`. COST MEASURE: the number of positive entries
(zero entries are not counted). Statement: if the sum reaches `T` then
`T <= posCount xs * u`, so at least `ceil(T/u)` positive entries are needed (`u > 0`). -/
theorem sum_bounded_count (xs : List Nat) (u T : Nat) (hu : ∀ x, x ∈ xs → x ≤ u)
    (hT : T ≤ xs.sum) : T ≤ posCount xs * u :=
  Nat.le_trans hT (sum_le_posCount_mul xs u hu)

/-- The same lower bound for the Hill gate at `t = 1/2`, `n >= 1`: a firing gate on a
list with entries at most `u` has `K <= posCount xs * u` (task: fire the gate; class:
lists with entries at most `u`; cost: positive entries). -/
theorem hill_half_bounded_count (K n : Nat) (hn : 1 ≤ n) (xs : List Nat) (u : Nat)
    (hu : ∀ x, x ∈ xs → x ≤ u) (h : hillFires 1 2 K n xs.sum) : K ≤ posCount xs * u :=
  sum_bounded_count xs u K hu ((hill_half_iff K n _ hn).mp h)

/-- Ceiling form of the lower bound: at `t = 1/2`, `n >= 1`, a firing gate on a list with
entries at most `u` has at least `ceil(K/u) = (K + u - 1) / u` positive entries. -/
theorem hill_half_count_minimum (K n : Nat) (hn : 1 ≤ n) (xs : List Nat) (u : Nat)
    (hu : ∀ x, x ∈ xs → x ≤ u) (h : hillFires 1 2 K n xs.sum) :
    (K + u - 1) / u ≤ posCount xs := by
  have hb := hill_half_bounded_count K n hn xs u hu h
  cases Nat.eq_zero_or_pos u with
  | inl u0 => rw [u0, Nat.div_zero]; exact Nat.zero_le _
  | inr upos =>
    have h2 : (K + u - 1) / u < posCount xs + 1 :=
      (Nat.div_lt_iff_lt_mul upos).mpr (by rw [Nat.succ_mul]; omega)
    omega

theorem replicate_sum (k u : Nat) : (List.replicate k u).sum = k * u := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]; omega

theorem replicate_posCount (k u : Nat) (hu : 0 < u) : posCount (List.replicate k u) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold posCount at *
    rw [List.replicate_succ, List.filter_cons_of_pos (by rw [decide_eq_true hu]),
      List.length_cons, ih]

/-- Attainment: for `u > 0`, `ceil(K/u)` copies of `u` fire the gate at
`t = 1/2` (for `n = 0` the gate always fires), every entry is at most `u`, and the positive
count is exactly `ceil(K/u)`.
With `hill_half_bounded_count` and `hill_half_count_minimum` this makes `ceil(K/u)` the least positive count over
lists with entries at most `u` (`ceil(K/u) = (K + u - 1) / u`). -/
theorem hill_half_count_attained (K n u : Nat) (hu : 0 < u) :
    hillFires 1 2 K n (List.replicate ((K + u - 1) / u) u).sum ∧
    (∀ x, x ∈ List.replicate ((K + u - 1) / u) u → x ≤ u) ∧
    posCount (List.replicate ((K + u - 1) / u) u) = (K + u - 1) / u := by
  refine ⟨?_, ?_, replicate_posCount _ _ hu⟩
  · cases n with
    | zero => unfold hillFires; rw [Nat.pow_zero, Nat.pow_zero]; decide
    | succ k =>
      rw [hill_half_iff K (k+1) _ (Nat.succ_pos k), replicate_sum]
      have h1 := Nat.div_add_mod (K + u - 1) u
      have h2 := Nat.mod_lt (K + u - 1) hu
      have : ((K + u - 1) / u) * u = u * ((K + u - 1) / u) := Nat.mul_comm _ _
      omega
  · intro x hx
    rw [List.eq_of_mem_replicate hx]; exact Nat.le_refl _

/-! ## Negative fixtures for Lemma B -/

theorem hill_iff_needs_p_le_q :
    ¬ (hillFires 2 1 0 1 1 ↔ 2 * 0 ^ 1 ≤ (1 - 2) * 1 ^ 1) := by
  unfold hillFires
  decide

theorem hill_half_needs_positive_exponent :
    hillFires 1 2 1 0 0 ∧ ¬ (1 ≤ 0) := by
  unfold hillFires
  exact ⟨by decide, by decide⟩

theorem bounded_count_needs_cap :
    5 ≤ [10].sum ∧ ¬ (5 ≤ posCount [10] * 3) := by
  decide

/-- Gate fixture: `K = 5`, `u = 3`, `n = 1`: no single signal of size at most 3 fires. -/
theorem bounded_count_one_fewer_fails :
    ∀ x, x ≤ 3 → ¬ hillFires 1 2 5 1 [x].sum := by
  intro x hx h
  have h2 : x + 0 = [x].sum := rfl
  have := (hill_half_iff 5 1 [x].sum (Nat.le_refl 1)).mp h
  omega

theorem bounded_count_two_reach :
    hillFires 1 2 5 1 [3, 2].sum ∧ posCount [3, 2] * 3 = 6 := by
  unfold hillFires
  decide

/-- Zero padding separates the two counts: the list length is 4, the positive count 2. -/
theorem zero_padding_separates_counts :
    [3, 2, 0, 0].length = 4 ∧ posCount [3, 2, 0, 0] = 2 ∧ hillFires 1 2 5 1 [3, 2, 0, 0].sum := by
  unfold posCount hillFires
  decide

theorem hill_one_needs_positive_K : hillFires 1 1 0 1 0 := by
  unfold hillFires
  decide

end WitnessedDifference.DetectorAdmissionLemmas
