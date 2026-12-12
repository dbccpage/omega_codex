import WitnessedDifference.FunctionalClassification

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/SignatureCensus.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Retention and functional signature census: 64 cases to 19, 32 cases to 20

Source: TFQM at revision `127b1519ded2786543d727ecb666dcdf079c1795`, path
`code/rust/src/category_theory/finite_functional_classification.rs`
(`RetentionSignature::is_realizable`, `realize_retention`, `FunctionalSignature::is_realizable`,
`realize_functional`, `retention_implication_countermodel`,
`functional_implication_countermodel`), and its test in PFP at revision
`8050c66900899771766f33e8f5fdd200b7dd9120`, path
`code/rust/tests/core_category_theory/finite_functional_classification.rs`. This module is a
Lean 4.33 core-only reconstruction from the statements, not a copy. The legacy side checks
the census by constructing a witness per accepted signature and by enumerating machines with
at most three states, one input and binary labels. It extends
`WitnessedDifference.FunctionalClassification`, which carries the necessity lemmas only.

Layer: formal distinction (a finite census of which predicate combinations occur), with a
structural obstruction for each excluded combination. It is not an operational specification
and not a performed witnessing.

Retention class. A retention system is a type of states `X` with decidable equality, an input
type `I`, a raw report `raw : X → O`, a recognition map `recog : O → P` (so the recognized
report `recog ∘ raw` factors through raw report equality), and a total action `act : I → X → X`.
The six predicates are: `Nontrivial` (two distinct states), `Reversible` (every input acts
injectively; on a finite carrier this is a permutation column), `Observable` (raw report
injective), `Tolerance` (two different raw reports with the same recognition), `Minimal`
(behavioral equivalence of `BehavioralQuotient.BehavioralEq` for the recognized report is
equality) and `Active` (some input moves some state). `RMatches raw recog act b` says the
Bool tuple `b = (N, V, O, T, K, A)` records these six truth values.

Criterion `rcrit`: if `N = false`, only `(V, O, T, K, A) = (1, 1, 0, 1, 0)`; if `N = true`,
`O ∧ ¬T → K`, and `¬A → V ∧ (K ↔ O ∧ ¬T)`. `retention_necessary` states that every system
in the class (any carrier, any inputs, any label types) satisfies `rcrit`.
`retention_witness_matches` gives, for each accepted tuple, a witness on `Fin n` with
`n ≤ 4`, one input (`Unit`), `Nat` labels, and a successor that is the identity, the cycle
`x + 1 mod n`, the saturating `min (x + 1) (n - 1)` or the constant `0`.
`retention_census` combines both: a tuple is accepted iff some system realises it.
`retention_count` states that 19 of the 64 tuples are accepted (1 with `N = false`, 4 with
`N = true, A = false`, 14 with `N = true, A = true`).

Functional class. A functional system is a type `X` with decidable equality, a presentation
`q : X → Q`, a report `s : X → R`, a context map `t : X → X` and a target `b : X → R`. The five
predicates are `Linked q s`, `Stable q t`, `Stable s t`, calibration `∀ x, s x = b x`, and
`BlindSpot q`, all from `FunctionalClassification`. Criterion `fcrit`:
`(B ∨ F) ∧ ¬(F ∧ P ∧ ¬S)`. `functional_necessary` (from `no_blind_spot_linked` and
`linked_stability`), `functional_witness_matches` (witnesses on `Fin n`, `n ≤ 3`, `Nat`
labels), `functional_census` and `functional_count` (20 of 32: 8 excluded by `¬B ∧ ¬F`,
4 by `F ∧ P ∧ ¬S`).

Admissions: `S0_lean_core_host`; the chosen carrier and predicate readings above;
`DecidableEq X` on the state type (used to turn the absence of a distinct pair into equality
without classical logic); witnesses over `Fin n` with `Nat` labels and one input, read from
lists with `List.getD` and the successor reduced mod `n`.

Minimality certificates: for an accepted tuple with `K = true` the witness check asks, for
each pair of distinct states, for a word of length below `n` whose recognized readouts differ
(`minimal_of_distinguishing`); with `K = false` it asks for a constant recognized report on a
carrier with two states, so all states are behaviorally equal (`not_minimal_of_const`, via
`BehavioralQuotient.greatest_invariant_relation`).

Not a minimum or bound: the witness sizes (at most 4 and at most 3 states) are what the chosen
constructions use; no claim is made that fewer states fail.

Restated: (1) the legacy necessity side is a hand argument plus enumeration of machines with
at most three states and one input; here it is a theorem over every carrier, input type and
label type. (2) Reversible is read as injective action per input; on finite carriers it is
the legacy permutation-column test, on infinite carriers it is weaker than bijectivity.
(3) The empty carrier is allowed and realises the same tuple as a singleton.
(4) Recognition is a map on raw report values, which is the legacy requirement that the
recognized report factor through raw report equality.

Not carried: the legacy implication-countermodel functions are not restated as Lean
functions; an implication between signature literals fails exactly when an accepted tuple
satisfies its premises and refutes its conclusion, which the census supplies. Report
equivalences that are not induced by a map on raw reports are outside the class.
-/

namespace WitnessedDifference.SignatureCensus

open WitnessedDifference.BehavioralQuotient
open WitnessedDifference.FunctionalClassification

universe u v w z

/-! ## Retention predicates -/

section Retention
variable {X : Type u} {I : Type v} {O : Type w} {P : Type z}

def Nontrivial (X : Type u) : Prop := ∃ x y : X, x ≠ y

def Reversible (act : I → X → X) : Prop := ∀ i x y, act i x = act i y → x = y

def Observable (raw : X → O) : Prop := ∀ x y, raw x = raw y → x = y

def Tolerance (raw : X → O) (recog : O → P) : Prop :=
  ∃ x y, raw x ≠ raw y ∧ recog (raw x) = recog (raw y)

def Minimal (raw : X → O) (recog : O → P) (act : I → X → X) : Prop :=
  ∀ x y, BehavioralEq act (fun x => recog (raw x)) x y → x = y

def Active (act : I → X → X) : Prop := ∃ i x, act i x ≠ x

end Retention

/-- A retention signature `(N, V, O, T, K, A)`. -/
structure RSig where
  N : Bool
  V : Bool
  O : Bool
  T : Bool
  K : Bool
  A : Bool
deriving DecidableEq, Repr

/-- The Bool tuple records the six predicates of the system. -/
def RMatches {X : Type u} {I : Type v} {O : Type w} {P : Type z}
    (raw : X → O) (recog : O → P) (act : I → X → X) (b : RSig) : Prop :=
  (b.N = true ↔ Nontrivial X) ∧ (b.V = true ↔ Reversible act) ∧
  (b.O = true ↔ Observable raw) ∧ (b.T = true ↔ Tolerance raw recog) ∧
  (b.K = true ↔ Minimal raw recog act) ∧ (b.A = true ↔ Active act)

/-- The realisability criterion for retention signatures. -/
def rcrit (b : RSig) : Bool :=
  if b.N then
    !(b.O && !b.T && !b.K) && (b.A || (b.V && (b.K == (b.O && !b.T))))
  else
    b.V && b.O && !b.T && b.K && !b.A

/-! ## Retention witnesses on `Fin n` -/

/-- A list-presented retention witness with one input. -/
structure RWit where
  n : Nat
  raw : List Nat
  rmap : List Nat
  succ : List Nat

def RWit.rawF (m : RWit) : Fin m.n → Nat := fun x => m.raw.getD x.val 0

def RWit.recog (m : RWit) : Nat → Nat := fun r => m.rmap.getD r 0

def RWit.act (m : RWit) : Unit → Fin m.n → Fin m.n :=
  fun _ x => ⟨m.succ.getD x.val 0 % m.n, Nat.mod_lt _ x.pos⟩

def RWit.obs (m : RWit) : Fin m.n → Nat := fun x => m.recog (m.rawF x)

/-- Decidable form of the six predicates on a witness, with a minimality certificate. -/
def rcheck (b : RSig) (m : RWit) : Bool :=
  (b.N == decide (∃ x y : Fin m.n, x ≠ y)) &&
  (b.V == decide (∀ x y : Fin m.n, m.act () x = m.act () y → x = y)) &&
  (b.O == decide (∀ x y : Fin m.n, m.rawF x = m.rawF y → x = y)) &&
  (b.T == decide (∃ x y : Fin m.n, m.rawF x ≠ m.rawF y ∧ m.obs x = m.obs y)) &&
  (if b.K then
    decide (∀ x y : Fin m.n, x ≠ y → ∃ k : Fin m.n,
      m.obs (run m.act (List.replicate k.val ()) x) ≠ m.obs (run m.act (List.replicate k.val ()) y))
  else
    decide ((∃ x y : Fin m.n, x ≠ y) ∧ ∀ x y : Fin m.n, m.obs x = m.obs y)) &&
  (b.A == decide (∃ x : Fin m.n, m.act () x ≠ x))

/-- Reports of the witness: `(raw, recognition map)` by `(O, T, K)`. -/
def rreports (O T K : Bool) : List Nat × List Nat :=
  match K, O, T with
  | true, true, false => ([0, 1], [0, 1])
  | true, false, false => ([0, 0, 1], [0, 1])
  | true, true, true => ([0, 1, 2], [0, 0, 1])
  | true, false, true => ([0, 0, 1, 2], [0, 0, 1])
  | false, true, true => ([0, 1], [0, 0])
  | false, false, false => ([0, 0], [0])
  | false, false, true => ([0, 0, 1], [0, 0])
  | false, true, false => ([0, 1], [0, 1])

/-- Successor table on `n` states: identity, cycle, saturating step or constant zero. -/
def rsucc (V K A : Bool) (n : Nat) : List Nat :=
  (List.range n).map fun x =>
    if !A then x else if V then (x + 1) % n else if K then min (x + 1) (n - 1) else 0

def rwit (b : RSig) : RWit :=
  if b.N then
    let p := rreports b.O b.T b.K
    ⟨p.1.length, p.1, p.2, rsucc b.V b.K b.A p.1.length⟩
  else ⟨1, [0], [0], [0]⟩

/-- Sufficiency: each accepted tuple has a witness with at most four states. -/
theorem retention_witness_check : ∀ N V O T K A : Bool,
    rcrit ⟨N, V, O, T, K, A⟩ = true →
      rcheck ⟨N, V, O, T, K, A⟩ (rwit ⟨N, V, O, T, K, A⟩) = true ∧
      (rwit ⟨N, V, O, T, K, A⟩).n ≤ 4 := by
  intro N V O T K A
  cases N <;> cases V <;> cases O <;> cases T <;> cases K <;> cases A <;> decide

/-- The criterion as a statement about six Booleans and the four constraint families. -/
theorem rcrit_of_constraints : ∀ N V O T K A : Bool,
    (N = false → V = true ∧ O = true ∧ T = false ∧ K = true ∧ A = false) →
    (O = true → T = false → K = true) →
    (A = false → V = true) →
    (A = false → (K = true ↔ (O = true ∧ T = false))) →
    rcrit ⟨N, V, O, T, K, A⟩ = true := by
  intro N V O T K A
  cases N <;> cases V <;> cases O <;> cases T <;> cases K <;> cases A <;> decide

def allBools : List Bool := [false, true]

def allRSigs : List RSig :=
  allBools.flatMap fun N => allBools.flatMap fun V => allBools.flatMap fun O =>
  allBools.flatMap fun T => allBools.flatMap fun K => allBools.map fun A => ⟨N, V, O, T, K, A⟩

theorem retention_count :
    allRSigs.length = 64 ∧ (allRSigs.filter rcrit).length = 19 ∧
    (allRSigs.filter fun b => !b.N && rcrit b).length = 1 ∧
    (allRSigs.filter fun b => b.N && !b.A && rcrit b).length = 4 ∧
    (allRSigs.filter fun b => b.N && b.A && rcrit b).length = 14 := by
  decide

/-- The singleton-shaped tuple is the only accepted one without two distinct states. -/
theorem retention_trivial_unique :
    (allRSigs.filter fun b => !b.N && rcrit b) = [⟨false, true, true, false, true, false⟩] := by
  decide

/-! ## Retention necessity and certificate bridges -/

theorem false_of_iff {b : Bool} {p : Prop} (h : b = true ↔ p) (hb : b = false) : ¬ p := by
  intro hp
  have := h.mpr hp
  rw [hb] at this
  exact Bool.noConfusion this

theorem eq_false_of_iff {b : Bool} {p : Prop} (h : b = true ↔ p) (hp : ¬ p) : b = false := by
  cases b with
  | false => rfl
  | true => exact False.elim (hp (h.mp rfl))

section RetentionNecessity
variable {X : Type u} {I : Type v} {O : Type w} {P : Type z} [DecidableEq X]

theorem all_eq_of_trivial (h : ¬ Nontrivial X) : ∀ x y : X, x = y := by
  intro x y
  if hxy : x = y then exact hxy else exact False.elim (h ⟨x, y, hxy⟩)

theorem identity_of_inactive (act : I → X → X) (h : ¬ Active act) : ∀ i x, act i x = x := by
  intro i x
  if hx : act i x = x then exact hx else exact False.elim (h ⟨i, x, hx⟩)

/-- An injective raw report without tolerance makes the recognized report injective. -/
theorem recognized_injective (raw : X → O) (recog : O → P)
    (hobs : Observable raw) (htol : ¬ Tolerance raw recog) :
    ∀ x y, recog (raw x) = recog (raw y) → x = y := by
  intro x y hrec
  if hxy : x = y then exact hxy
  else
    have hraw : raw x ≠ raw y := fun h => hxy (hobs x y h)
    exact False.elim (htol ⟨x, y, hraw, hrec⟩)

omit [DecidableEq X] in
/-- An injective recognized report forces an injective raw report and no tolerance. -/
theorem observable_of_recognized (raw : X → O) (recog : O → P)
    (hinj : ∀ x y, recog (raw x) = recog (raw y) → x = y) :
    Observable raw ∧ ¬ Tolerance raw recog := by
  constructor
  · intro x y h
    exact hinj x y (congrArg recog h)
  · intro ⟨x, y, hraw, hrec⟩
    exact hraw (congrArg raw (hinj x y hrec))

/-- Observable without tolerance forces minimality. -/
theorem minimal_of_observable (raw : X → O) (recog : O → P) (act : I → X → X)
    (hobs : Observable raw) (htol : ¬ Tolerance raw recog) : Minimal raw recog act :=
  injective_report_behavioral_minimal act (fun x => recog (raw x))
    (recognized_injective raw recog hobs htol)

/-- Without activity, minimality is exactly observability without tolerance. -/
theorem inactive_minimal_iff (raw : X → O) (recog : O → P) (act : I → X → X)
    (h : ¬ Active act) :
    Minimal raw recog act ↔ Observable raw ∧ ¬ Tolerance raw recog := by
  have hid := identity_of_inactive act h
  constructor
  · intro hmin
    apply observable_of_recognized
    intro x y hrec
    exact hmin x y ((inactive_behavior_iff_report act _ hid x y).mpr hrec)
  · intro ⟨hobs, htol⟩
    exact minimal_of_observable raw recog act hobs htol

/-- Without activity every input is injective. -/
theorem reversible_of_inactive (act : I → X → X) (h : ¬ Active act) : Reversible act := by
  have hid := identity_of_inactive act h
  intro i x y hxy
  rw [hid i x, hid i y] at hxy
  exact hxy

/-- A carrier without two distinct states realises only `(0, 1, 1, 0, 1, 0)`. -/
theorem trivial_signature (raw : X → O) (recog : O → P) (act : I → X → X)
    (h : ¬ Nontrivial X) :
    Reversible act ∧ Observable raw ∧ ¬ Tolerance raw recog ∧ Minimal raw recog act ∧
      ¬ Active act := by
  have hall := all_eq_of_trivial h
  have : Subsingleton X := ⟨hall⟩
  have hid := singleton_identity act
  have hinact : ¬ Active act := fun ⟨i, x, hx⟩ => hx (hid i x)
  have hobs : Observable raw := fun x y _ => hall x y
  have htol : ¬ Tolerance raw recog := fun ⟨x, y, hraw, _⟩ => hraw (congrArg raw (hall x y))
  exact ⟨reversible_of_inactive act hinact, hobs, htol,
    minimal_of_observable raw recog act hobs htol, hinact⟩

/-- Necessity: every retention system satisfies the criterion. -/
theorem retention_necessary (raw : X → O) (recog : O → P) (act : I → X → X) (b : RSig)
    (hm : RMatches raw recog act b) : rcrit b = true := by
  obtain ⟨hN, hV, hO, hT, hK, hA⟩ := hm
  cases b with
  | mk N V Ob T K A =>
  apply rcrit_of_constraints
  · intro hn
    obtain ⟨r1, r2, r3, r4, r5⟩ := trivial_signature raw recog act (false_of_iff hN hn)
    exact ⟨hV.mpr r1, hO.mpr r2, eq_false_of_iff hT r3, hK.mpr r4, eq_false_of_iff hA r5⟩
  · intro ho ht
    exact hK.mpr (minimal_of_observable raw recog act (hO.mp ho) (false_of_iff hT ht))
  · intro ha
    exact hV.mpr (reversible_of_inactive act (false_of_iff hA ha))
  · intro ha
    have hiff := inactive_minimal_iff raw recog act (false_of_iff hA ha)
    constructor
    · intro hk
      obtain ⟨ho, ht⟩ := hiff.mp (hK.mp hk)
      exact ⟨hO.mpr ho, eq_false_of_iff hT ht⟩
    · intro ⟨ho, ht⟩
      exact hK.mpr (hiff.mpr ⟨hO.mp ho, false_of_iff hT ht⟩)

end RetentionNecessity

theorem minimal_of_distinguishing (m : RWit)
    (h : ∀ x y : Fin m.n, x ≠ y → ∃ k : Fin m.n,
      m.obs (run m.act (List.replicate k.val ()) x) ≠ m.obs (run m.act (List.replicate k.val ()) y)) :
    Minimal m.rawF m.recog m.act := by
  intro x y hbeh
  if hxy : x = y then exact hxy
  else
    obtain ⟨k, hk⟩ := h x y hxy
    exact False.elim (hk (hbeh (List.replicate k.val ())))

theorem not_minimal_of_const (m : RWit) (hn : ∃ x y : Fin m.n, x ≠ y)
    (hc : ∀ x y : Fin m.n, m.obs x = m.obs y) : ¬ Minimal m.rawF m.recog m.act := by
  intro hmin
  obtain ⟨x, y, hxy⟩ := hn
  apply hxy
  apply hmin
  exact greatest_invariant_relation m.act m.obs (fun _ _ => True)
    (fun a b _ => hc a b) (fun _ _ _ _ => True.intro) x y True.intro

theorem bool_iff_of_beq {b : Bool} {p : Prop} {inst : Decidable p} (h : (b == decide p) = true) :
    b = true ↔ p := by
  cases b <;> cases hp : decide p <;> simp_all

/-- A passing check certifies the six predicates of the witness. -/
theorem rmatches_of_rcheck (b : RSig) (m : RWit) (h : rcheck b m = true) :
    RMatches m.rawF m.recog m.act b := by
  simp only [rcheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hN, hV⟩, hO⟩, hT⟩, hK⟩, hA⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bool_iff_of_beq hN
  · have h := bool_iff_of_beq hV
    constructor
    · intro hb i x y hxy
      cases i
      exact h.mp hb x y hxy
    · intro hr
      exact h.mpr (hr ())
  · exact bool_iff_of_beq hO
  · exact bool_iff_of_beq hT
  · cases hb : b.K with
    | true =>
      rw [hb] at hK
      exact ⟨fun _ => minimal_of_distinguishing m (of_decide_eq_true hK), fun _ => rfl⟩
    | false =>
      rw [hb] at hK
      have ⟨hn, hc⟩ := of_decide_eq_true hK
      exact ⟨fun hf => Bool.noConfusion hf, fun hmin => absurd hmin (not_minimal_of_const m hn hc)⟩
  · have h := bool_iff_of_beq hA
    constructor
    · intro hb
      obtain ⟨x, hx⟩ := h.mp hb
      exact ⟨(), x, hx⟩
    · intro ⟨i, x, hx⟩
      cases i
      exact h.mpr ⟨x, hx⟩

theorem retention_witness_matches (b : RSig) (h : rcrit b = true) :
    RMatches (rwit b).rawF (rwit b).recog (rwit b).act b ∧ (rwit b).n ≤ 4 := by
  cases b with
  | mk N V O T K A =>
    have hc := retention_witness_check N V O T K A h
    exact ⟨rmatches_of_rcheck _ _ hc.1, hc.2⟩

/-- Realisable by a system on `Fin n` with one input and `Nat` labels. -/
def RRealisable (b : RSig) : Prop :=
  ∃ n : Nat, ∃ raw : Fin n → Nat, ∃ recog : Nat → Nat, ∃ act : Unit → Fin n → Fin n,
    RMatches raw recog act b

/-- The retention census: a tuple passes the criterion iff some system realises it. -/
theorem retention_census (b : RSig) : rcrit b = true ↔ RRealisable b := by
  constructor
  · intro h
    exact ⟨(rwit b).n, (rwit b).rawF, (rwit b).recog, (rwit b).act,
      (retention_witness_matches b h).1⟩
  · intro ⟨_, raw, recog, act, hm⟩
    exact retention_necessary raw recog act b hm

/-! ## Functional census -/

/-- A functional signature `(F, P, S, C, B)`. -/
structure FSig where
  F : Bool
  P : Bool
  S : Bool
  C : Bool
  B : Bool
deriving DecidableEq, Repr

def Calibrated {X : Type u} {R : Type w} (s b : X → R) : Prop := ∀ x, s x = b x

def FMatches {X : Type u} {Q : Type v} {R : Type w}
    (q : X → Q) (s : X → R) (t : X → X) (target : X → R) (b : FSig) : Prop :=
  (b.F = true ↔ Linked q s) ∧ (b.P = true ↔ Stable q t) ∧ (b.S = true ↔ Stable s t) ∧
  (b.C = true ↔ Calibrated s target) ∧ (b.B = true ↔ BlindSpot q)

def fcrit (b : FSig) : Bool := (b.B || b.F) && !(b.F && b.P && !b.S)

/-- A list-presented functional witness. -/
structure FWit where
  n : Nat
  q : List Nat
  s : List Nat
  t : List Nat
  target : List Nat

def FWit.qF (m : FWit) : Fin m.n → Nat := fun x => m.q.getD x.val 0
def FWit.sF (m : FWit) : Fin m.n → Nat := fun x => m.s.getD x.val 0
def FWit.bF (m : FWit) : Fin m.n → Nat := fun x => m.target.getD x.val 0
def FWit.tF (m : FWit) : Fin m.n → Fin m.n :=
  fun x => ⟨m.t.getD x.val 0 % m.n, Nat.mod_lt _ x.pos⟩

def fcheck (b : FSig) (m : FWit) : Bool :=
  (b.F == decide (∀ x y : Fin m.n, m.qF x = m.qF y → m.sF x = m.sF y)) &&
  (b.P == decide (∀ x : Fin m.n, m.qF x = m.qF (m.tF x))) &&
  (b.S == decide (∀ x : Fin m.n, m.sF x = m.sF (m.tF x))) &&
  (b.C == decide (∀ x : Fin m.n, m.sF x = m.bF x)) &&
  (b.B == decide (∃ x y : Fin m.n, x ≠ y ∧ m.qF x = m.qF y))

/-- Report and context tables by `(F, P, S, B)`. -/
def fdata (F P S B : Bool) : List Nat × List Nat :=
  match B, F, P, S with
  | false, _, true, _ => ([0, 1], [0, 1])
  | false, _, false, true => ([0, 0], [1, 0])
  | false, _, false, false => ([0, 1], [1, 0])
  | true, true, true, _ => ([0, 0, 1], [0, 1, 2])
  | true, true, false, true => ([0, 0, 0], [2, 2, 2])
  | true, true, false, false => ([0, 0, 1], [2, 2, 2])
  | true, false, true, true => ([0, 1, 2], [0, 1, 2])
  | true, false, true, false => ([0, 1, 2], [1, 0, 2])
  | true, false, false, true => ([0, 1, 0], [2, 1, 0])
  | true, false, false, false => ([0, 1, 0], [2, 2, 2])

def fwit (b : FSig) : FWit :=
  let q := if b.B then [0, 0, 1] else [0, 1]
  let d := fdata b.F b.P b.S b.B
  let target := match d.1 with
    | [] => []
    | r :: rs => (if b.C then r else r + 1) :: rs
  ⟨q.length, q, d.1, d.2, target⟩

theorem functional_witness_check : ∀ F P S C B : Bool,
    fcrit ⟨F, P, S, C, B⟩ = true →
      fcheck ⟨F, P, S, C, B⟩ (fwit ⟨F, P, S, C, B⟩) = true ∧ (fwit ⟨F, P, S, C, B⟩).n ≤ 3 := by
  intro F P S C B
  cases F <;> cases P <;> cases S <;> cases C <;> cases B <;> decide

theorem fcrit_of_constraints : ∀ F P S C B : Bool,
    (B = false → F = true) → (F = true → P = true → S = true) →
    fcrit ⟨F, P, S, C, B⟩ = true := by
  intro F P S C B
  cases F <;> cases P <;> cases S <;> cases C <;> cases B <;> decide

def allFSigs : List FSig :=
  allBools.flatMap fun F => allBools.flatMap fun P => allBools.flatMap fun S =>
  allBools.flatMap fun C => allBools.map fun B => ⟨F, P, S, C, B⟩

theorem functional_count :
    allFSigs.length = 32 ∧ (allFSigs.filter fcrit).length = 20 ∧
    (allFSigs.filter fun b => !b.B && !b.F).length = 8 ∧
    (allFSigs.filter fun b => b.F && b.P && !b.S).length = 4 := by
  decide

/-- The two exclusion families are disjoint, so 32 - 8 - 4 = 20. -/
theorem functional_exclusions_disjoint :
    (allFSigs.filter fun b => (!b.B && !b.F) && (b.F && b.P && !b.S)).length = 0 := by
  decide

/-! ## Functional necessity and certificate bridges -/

/-- Necessity: every functional system satisfies the criterion. -/
theorem functional_necessary {X : Type u} {Q : Type v} {R : Type w} [DecidableEq X]
    (q : X → Q) (s : X → R) (t : X → X) (target : X → R) (b : FSig)
    (hm : FMatches q s t target b) : fcrit b = true := by
  obtain ⟨hF, hP, hS, _, hB⟩ := hm
  cases b with
  | mk F P S C B =>
  apply fcrit_of_constraints
  · intro hb
    exact hF.mpr (no_blind_spot_linked q s (false_of_iff hB hb))
  · intro hf hp
    exact hS.mpr (linked_stability q s t (hF.mp hf) (hP.mp hp))

theorem fmatches_of_fcheck (b : FSig) (m : FWit) (h : fcheck b m = true) :
    FMatches m.qF m.sF m.tF m.bF b := by
  simp only [fcheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hF, hP⟩, hS⟩, hC⟩, hB⟩ := h
  exact ⟨bool_iff_of_beq hF, bool_iff_of_beq hP, bool_iff_of_beq hS, bool_iff_of_beq hC,
    bool_iff_of_beq hB⟩

theorem functional_witness_matches (b : FSig) (h : fcrit b = true) :
    FMatches (fwit b).qF (fwit b).sF (fwit b).tF (fwit b).bF b ∧ (fwit b).n ≤ 3 := by
  cases b with
  | mk F P S C B =>
    have hc := functional_witness_check F P S C B h
    exact ⟨fmatches_of_fcheck _ _ hc.1, hc.2⟩

def FRealisable (b : FSig) : Prop :=
  ∃ n : Nat, ∃ q : Fin n → Nat, ∃ s : Fin n → Nat, ∃ t : Fin n → Fin n, ∃ target : Fin n → Nat,
    FMatches q s t target b

/-- The functional census: a tuple passes the criterion iff some system realises it. -/
theorem functional_census (b : FSig) : fcrit b = true ↔ FRealisable b := by
  constructor
  · intro h
    exact ⟨(fwit b).n, (fwit b).qF, (fwit b).sF, (fwit b).tF, (fwit b).bF,
      (functional_witness_matches b h).1⟩
  · intro ⟨_, q, s, t, target, hm⟩
    exact functional_necessary q s t target b hm

end WitnessedDifference.SignatureCensus
