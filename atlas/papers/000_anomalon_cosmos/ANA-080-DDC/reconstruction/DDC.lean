/-
DDC from zero (Slice B core reconstruction).

DDC here is a stipulative reconstruction -- Distinction Deformation
Calculus -- built from finite primitives only:

  Stage 0  Presentation / Obstruction / Witness.
  Stage 1  Four deformation effects, classified exhaustively by the
           zero/non-zero pattern of (nullity before, nullity after).
  Stage 2  Lift/Forget: return fidelity and (report-)distinction
           preservation are separate properties, with a countermodel
           in each direction.
  Repair vs. Erasure: two finite deformations with the identical
           nullity pair (1, 0), one a genuine repair and one an
           erasure.  No classifier depending only on the nullity pair
           distinguishes them (proved formally).  One additional bit --
           a protected-demand receipt -- does distinguish them, and
           any separator whatsoever must separate the two examples.
  Phi1/Gamma2: for a finite integer triangle, Phi1 = x+y+z and
           Gamma2 = x*y+y*z+z*x, with exact rational normalisations
           Phi1/3 and Gamma2/3.  The sign alphabet {-1, 0, 1} is not
           primitive: it is the derived range of `signLabel`, and the
           trichotomy is proved, not assumed.  The discriminant
           Phi1^2 - 3*Gamma2 is a sum of squares (halved), hence
           never negative, and zero exactly on the diagonal x=y=z.

Core Lean 4 only: no imports at all (the prelude is implicit).
No floating point anywhere; integers and exact rationals only.
-/

namespace DDC

/-! ## Stage 0: Presentation, Obstruction, Witness -/

/-- A finite presentation: a report and a demand, entry by entry. -/
structure Presentation where
  report : List Nat
  demand : List Nat
  len_eq : report.length = demand.length

/-- Nullity of a report/demand pair of lists: the number of positions
(at most the shorter length) where report and demand disagree. -/
def nullityLists : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | r :: rs, d :: ds => (if r = d then 0 else 1) + nullityLists rs ds

def Presentation.nullity (p : Presentation) : Nat :=
  nullityLists p.report p.demand

/-- A presentation is obstructed when its nullity is positive. -/
def Obstruction (p : Presentation) : Prop :=
  0 < p.nullity

/-- A witness is a concrete position where report and demand disagree.
It is data (a path to the offending position), not just a truth value. -/
inductive Witness : List Nat → List Nat → Prop where
  | head {r d : Nat} {rs ds : List Nat} (h : r ≠ d) :
      Witness (r :: rs) (d :: ds)
  | tail {r d : Nat} {rs ds : List Nat} (h : Witness rs ds) :
      Witness (r :: rs) (d :: ds)

def PresentationWitness (p : Presentation) : Prop :=
  Witness p.report p.demand

/-- Positive nullity is exactly the existence of a witness position. -/
theorem nullityLists_pos_iff_witness :
    ∀ (rs ds : List Nat), 0 < nullityLists rs ds ↔ Witness rs ds := by
  intro rs
  induction rs with
  | nil =>
      intro ds
      constructor
      · intro h
        simp [nullityLists] at h
      · intro h
        cases h
  | cons r rs ih =>
      intro ds
      cases ds with
      | nil =>
          constructor
          · intro h
            simp [nullityLists] at h
          · intro h
            cases h
      | cons d ds =>
          by_cases hrd : r = d
          · have hnull : nullityLists (r :: rs) (d :: ds) = nullityLists rs ds := by
              simp [nullityLists, hrd]
            rw [hnull, ih ds]
            constructor
            · exact Witness.tail
            · intro h
              cases h with
              | head hne => exact absurd hrd hne
              | tail htail => exact htail
          · have hnull : 0 < nullityLists (r :: rs) (d :: ds) := by
              have e : nullityLists (r :: rs) (d :: ds) =
                  1 + nullityLists rs ds := by simp [nullityLists, hrd]
              omega
            constructor
            · intro _
              exact Witness.head hrd
            · intro _
              exact hnull

theorem nullityLists_zero_iff_no_witness (rs ds : List Nat) :
    nullityLists rs ds = 0 ↔ ¬ Witness rs ds := by
  constructor
  · intro h hw
    have hpos : 0 < nullityLists rs ds :=
      (nullityLists_pos_iff_witness rs ds).mpr hw
    omega
  · intro h
    by_cases hpos : 0 < nullityLists rs ds
    · exact absurd ((nullityLists_pos_iff_witness rs ds).mp hpos) h
    · omega

/-- Equal lists have nullity zero. -/
theorem nullityLists_self : ∀ (rs : List Nat), nullityLists rs rs = 0 := by
  intro rs
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [nullityLists, ih]

/-- Conversely, at equal length, nullity zero forces report = demand.
(The length hypothesis matters: `nullityLists [0] [] = 0`.) -/
theorem eq_of_nullityLists_zero :
    ∀ (rs ds : List Nat), rs.length = ds.length →
      nullityLists rs ds = 0 → rs = ds := by
  intro rs
  induction rs with
  | nil =>
      intro ds hlen _
      cases ds with
      | nil => rfl
      | cons d ds => simp at hlen
  | cons r rs ih =>
      intro ds hlen hnull
      cases ds with
      | nil => simp at hlen
      | cons d ds =>
          by_cases hrd : r = d
          · have htail : nullityLists rs ds = 0 := by
              have : nullityLists (r :: rs) (d :: ds) = nullityLists rs ds := by
                simp [nullityLists, hrd]
              omega
            have hlen' : rs.length = ds.length := by
              simp at hlen
              omega
            rw [hrd, ih ds hlen' htail]
          · have hpos : 0 < nullityLists (r :: rs) (d :: ds) := by
              have e : nullityLists (r :: rs) (d :: ds) =
                  1 + nullityLists rs ds := by simp [nullityLists, hrd]
              omega
            omega

theorem Presentation.nullity_zero_iff (p : Presentation) :
    p.nullity = 0 ↔ p.report = p.demand := by
  constructor
  · intro h
    exact eq_of_nullityLists_zero p.report p.demand p.len_eq h
  · intro h
    unfold Presentation.nullity
    rw [h]
    exact nullityLists_self p.demand

theorem obstruction_iff_witness (p : Presentation) :
    Obstruction p ↔ PresentationWitness p :=
  nullityLists_pos_iff_witness p.report p.demand

theorem obstruction_iff_report_ne_demand (p : Presentation) :
    Obstruction p ↔ p.report ≠ p.demand := by
  constructor
  · intro h heq
    have : p.nullity = 0 := (p.nullity_zero_iff).mpr heq
    unfold Obstruction at h
    omega
  · intro h
    unfold Obstruction
    by_cases hpos : 0 < p.nullity
    · exact hpos
    · have hzero : p.nullity = 0 := by omega
      exact absurd ((p.nullity_zero_iff).mp hzero) h

/-! ## Stage 1: the four effects, exhaustively

A deformation is seen, coarsely, through the zero/non-zero pattern of
its nullity before and after.  That pattern has exactly four cells. -/

inductive Effect where
  | preserveClean   -- 0 -> 0
  | resolve         -- >0 -> 0
  | introduce       -- 0 -> >0
  | persist         -- >0 -> >0
deriving DecidableEq, Repr

def classify (before after : Nat) : Effect :=
  if before = 0 then
    if after = 0 then Effect.preserveClean else Effect.introduce
  else
    if after = 0 then Effect.resolve else Effect.persist

/-- Exhaustiveness: every nullity pair lands in one of the four cells. -/
theorem classify_exhaustive (before after : Nat) :
    classify before after = Effect.preserveClean ∨
    classify before after = Effect.resolve ∨
    classify before after = Effect.introduce ∨
    classify before after = Effect.persist := by
  unfold classify
  by_cases hb : before = 0 <;> by_cases ha : after = 0 <;>
    simp [hb, ha]

theorem classify_eq_preserveClean_iff (before after : Nat) :
    classify before after = Effect.preserveClean ↔ before = 0 ∧ after = 0 := by
  unfold classify
  by_cases hb : before = 0 <;> by_cases ha : after = 0 <;>
    simp [hb, ha]

theorem classify_eq_resolve_iff (before after : Nat) :
    classify before after = Effect.resolve ↔ before ≠ 0 ∧ after = 0 := by
  unfold classify
  by_cases hb : before = 0 <;> by_cases ha : after = 0 <;>
    simp [hb, ha]

theorem classify_eq_introduce_iff (before after : Nat) :
    classify before after = Effect.introduce ↔ before = 0 ∧ after ≠ 0 := by
  unfold classify
  by_cases hb : before = 0 <;> by_cases ha : after = 0 <;>
    simp [hb, ha]

theorem classify_eq_persist_iff (before after : Nat) :
    classify before after = Effect.persist ↔ before ≠ 0 ∧ after ≠ 0 := by
  unfold classify
  by_cases hb : before = 0 <;> by_cases ha : after = 0 <;>
    simp [hb, ha]

/-- The classification determines the zero pattern, and conversely:
the four cells are mutually exclusive and jointly exhaustive. -/
theorem classify_determines_pattern (b₁ a₁ b₂ a₂ : Nat)
    (h : classify b₁ a₁ = classify b₂ a₂) :
    (b₁ = 0 ↔ b₂ = 0) ∧ (a₁ = 0 ↔ a₂ = 0) := by
  by_cases hb₁ : b₁ = 0 <;> by_cases ha₁ : a₁ = 0 <;>
    by_cases hb₂ : b₂ = 0 <;> by_cases ha₂ : a₂ = 0 <;>
    simp [classify, hb₁, ha₁, hb₂, ha₂] at h ⊢

/-- Every effect is realised by some nullity pair. -/
theorem effect_realised : ∀ e : Effect, ∃ before after : Nat,
    classify before after = e := by
  intro e
  cases e with
  | preserveClean => exact ⟨0, 0, rfl⟩
  | resolve => exact ⟨1, 0, rfl⟩
  | introduce => exact ⟨0, 1, rfl⟩
  | persist => exact ⟨1, 1, rfl⟩

/-! ## Stage 2: Lift/Forget -- return fidelity vs. distinction preservation

Return fidelity is a property of states: `forget (lift x) = x`.
Distinction preservation is a property of reports: distinctions visible
in the source report remain visible in the lifted report.  Neither
implies the other.  (Return fidelity does imply the lift is injective
on states -- proved below -- so the separation is specifically about
report-level distinction, and the countermodels exploit exactly that.) -/

structure LiftForget (X Y : Type) where
  lift : X → Y
  forget : Y → X
  reportX : X → Nat
  reportY : Y → Nat

def ReturnFidelity {X Y : Type} (s : LiftForget X Y) : Prop :=
  ∀ x : X, s.forget (s.lift x) = x

def DistinctionPreservation {X Y : Type} (s : LiftForget X Y) : Prop :=
  ∀ x y : X, s.reportX x ≠ s.reportX y →
    s.reportY (s.lift x) ≠ s.reportY (s.lift y)

/-- Return fidelity does give state-level injectivity of the lift. -/
theorem lift_injective_of_returnFidelity {X Y : Type}
    (s : LiftForget X Y) (h : ReturnFidelity s) :
    ∀ x y : X, s.lift x = s.lift y → x = y := by
  intro x y hxy
  have h1 : s.forget (s.lift x) = s.forget (s.lift y) := congrArg s.forget hxy
  rw [h x, h y] at h1
  exact h1

/-- Countermodel A: perfect return, collapsed report.
The lift stores `x` in the first component (so forget recovers it),
but the lifted report reads only the second component, which is
constantly `false`.  Every source distinction is erased at report
level while the round trip is exact. -/
def counterA : LiftForget Bool (Bool × Bool) where
  lift x := (x, false)
  forget p := p.1
  reportX x := if x then 1 else 0
  reportY p := if p.2 then 1 else 0

theorem counterA_return : ReturnFidelity counterA := by
  intro x
  rfl

theorem counterA_not_distinction : ¬ DistinctionPreservation counterA := by
  intro h
  have hdist := h true false (by decide)
  exact hdist rfl

/-- Countermodel B: perfect report distinction, broken return.
The lifted report reads the first component, which is `x` itself,
but forget ignores everything and returns `false`. -/
def counterB : LiftForget Bool (Bool × Bool) where
  lift x := (x, true)
  forget _ := false
  reportX x := if x then 1 else 0
  reportY p := if p.1 then 1 else 0

theorem counterB_distinction : DistinctionPreservation counterB := by
  intro x y h
  cases x <;> cases y <;> simp_all [counterB]

theorem counterB_not_return : ¬ ReturnFidelity counterB := by
  intro h
  have htrue := h true
  exact Bool.false_ne_true htrue

/-- Separation, both directions: neither property implies the other. -/
theorem return_not_implies_distinction :
    ∃ (X Y : Type) (s : LiftForget X Y),
      ReturnFidelity s ∧ ¬ DistinctionPreservation s :=
  ⟨Bool, Bool × Bool, counterA, counterA_return, counterA_not_distinction⟩

theorem distinction_not_implies_return :
    ∃ (X Y : Type) (s : LiftForget X Y),
      DistinctionPreservation s ∧ ¬ ReturnFidelity s :=
  ⟨Bool, Bool × Bool, counterB, counterB_distinction, counterB_not_return⟩

/-! ## Repair vs. erasure: indistinguishability from nullity alone -/

structure Deformation where
  before : Presentation
  after : Presentation

def Deformation.nullityPair (d : Deformation) : Nat × Nat :=
  (d.before.nullity, d.after.nullity)

def Deformation.effect (d : Deformation) : Effect :=
  classify d.before.nullity d.after.nullity

/-- Genuine repair: the after-report meets the *original* demand, the
demand itself is unchanged, and there was an obstruction to repair. -/
def GenuineRepair (d : Deformation) : Prop :=
  d.after.report = d.before.demand ∧
  d.after.demand = d.before.demand ∧
  0 < d.before.nullity

/-- Erasure: the report is untouched and the demand is lowered to meet
it.  The obstruction disappears because the demand was deleted, not
because it was met. -/
def Erasure (d : Deformation) : Prop :=
  d.after.report = d.before.report ∧
  d.after.demand = d.before.report ∧
  d.before.report ≠ d.before.demand

/-- The two deformations share the same `before`: report `[0]`,
demand `[1]`, nullity `1`. -/
def obstructedStart : Presentation where
  report := [0]
  demand := [1]
  len_eq := rfl

/-- Repair: report moves `[0] -> [1]`; demand `[1]` stands. -/
def repairDeformation : Deformation where
  before := obstructedStart
  after := { report := [1], demand := [1], len_eq := rfl }

/-- Erasure: report `[0]` stands; demand is lowered `[1] -> [0]`. -/
def erasureDeformation : Deformation where
  before := obstructedStart
  after := { report := [0], demand := [0], len_eq := rfl }

theorem repair_is_genuine : GenuineRepair repairDeformation :=
  ⟨rfl, rfl, by decide⟩

theorem erasure_is_erasure : Erasure erasureDeformation :=
  ⟨rfl, rfl, by decide⟩

theorem repair_nullityPair : repairDeformation.nullityPair = (1, 0) := rfl

theorem erasure_nullityPair : erasureDeformation.nullityPair = (1, 0) := rfl

/-- The crux: identical nullity pairs, identical Stage-1 effect. -/
theorem same_nullityPair :
    repairDeformation.nullityPair = erasureDeformation.nullityPair := rfl

theorem same_effect :
    repairDeformation.effect = erasureDeformation.effect ∧
    repairDeformation.effect = Effect.resolve :=
  ⟨rfl, rfl⟩

/-- No deformation is both a genuine repair and an erasure. -/
theorem genuine_and_erasure_disjoint (d : Deformation) :
    ¬ (GenuineRepair d ∧ Erasure d) := by
  rintro ⟨⟨hrep, _, _⟩, ⟨herase, _, hne⟩⟩
  exact hne (herase.symm.trans hrep)

/-- **No classifier from the nullity pair alone distinguishes repair
from erasure.**  Any purported classifier that labels every genuine
repair `true` and every erasure `false`, while seeing only
`(nullity before, nullity after)`, yields `true = false`. -/
theorem no_classifier_from_nullity_alone
    (f : Nat → Nat → Bool)
    (hR : ∀ d : Deformation, GenuineRepair d →
      f d.before.nullity d.after.nullity = true)
    (hE : ∀ d : Deformation, Erasure d →
      f d.before.nullity d.after.nullity = false) :
    False := by
  have h1 := hR repairDeformation repair_is_genuine
  have h2 := hE erasureDeformation erasure_is_erasure
  -- Both nullity pairs are (1, 0), so h1 and h2 speak about f 1 0.
  have e1 : repairDeformation.before.nullity = 1 := rfl
  have e2 : repairDeformation.after.nullity = 0 := rfl
  have e3 : erasureDeformation.before.nullity = 1 := rfl
  have e4 : erasureDeformation.after.nullity = 0 := rfl
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  rw [h1] at h2
  cases h2

/-- The same statement packaged as non-existence of a correct
nullity-only classifier. -/
theorem no_nullity_classifier_exists :
    ¬ ∃ f : Nat → Nat → Bool,
      (∀ d : Deformation, GenuineRepair d →
        f d.before.nullity d.after.nullity = true) ∧
      (∀ d : Deformation, Erasure d →
        f d.before.nullity d.after.nullity = false) := by
  rintro ⟨f, hR, hE⟩
  exact no_classifier_from_nullity_alone f hR hE

/-! ### Minimum additional structure: the protected-demand receipt

Retain the original demand as *protected* and check, after the
deformation, that the report meets it and the demand still stands.
That is one bit.  It separates genuine repair from erasure in
general, not just on the two examples; and the necessity theorem
below shows any separator at all must take different values on the
two examples, while the nullity pair does not.  So: zero additional
bits (nullity pair alone) provably do not suffice, and one bit (the
receipt) does.  That is the precise sense of "minimum" claimed here. -/

/-- The protected demand is the before-demand, retained across the
deformation rather than read off the after-state. -/
def Deformation.protectedDemand (d : Deformation) : List Nat :=
  d.before.demand

/-- The receipt: one bit recording that the after-report meets the
protected demand and the after-demand still equals it. -/
def Deformation.receipt (d : Deformation) : Bool :=
  decide (d.after.report = d.protectedDemand ∧
          d.after.demand = d.protectedDemand)

theorem receipt_iff (d : Deformation) :
    d.receipt = true ↔
      d.after.report = d.protectedDemand ∧
      d.after.demand = d.protectedDemand := by
  simp [Deformation.receipt]

theorem receipt_of_genuine (d : Deformation) (h : GenuineRepair d) :
    d.receipt = true :=
  (receipt_iff d).mpr ⟨h.1, h.2.1⟩

theorem receipt_of_erasure (d : Deformation) (h : Erasure d) :
    d.receipt = false := by
  by_cases hr : d.receipt = true
  · exfalso
    have hrec := (receipt_iff d).mp hr
    -- after.report = before.report (erasure) and
    -- after.report = before.demand (receipt), so report = demand,
    -- contradicting the erasure's mismatch hypothesis.
    exact h.2.2 (h.1 ▸ hrec.1)
  · cases hrb : d.receipt with
    | false => rfl
    | true => exact absurd hrb hr

/-- **Distinguishing theorem.**  The receipt separates the two classes
in general, and in particular the two examples with identical
nullity pairs. -/
theorem receipt_distinguishes :
    (∀ d : Deformation, GenuineRepair d → d.receipt = true) ∧
    (∀ d : Deformation, Erasure d → d.receipt = false) ∧
    repairDeformation.receipt = true ∧
    erasureDeformation.receipt = false :=
  ⟨receipt_of_genuine, receipt_of_erasure, rfl, rfl⟩

/-- Necessity: any extra datum `g`, together with any decision rule
`f` applied to it, that labels the repair example `true` and the
erasure example `false` must already separate the two examples at
the level of `g`.  The nullity pair fails this test
(`same_nullityPair`); the receipt passes it. -/
theorem any_separator_must_separate_examples
    {α : Type} (g : Deformation → α) (f : α → Bool)
    (hR : f (g repairDeformation) = true)
    (hE : f (g erasureDeformation) = false) :
    g repairDeformation ≠ g erasureDeformation := by
  intro hg
  rw [hg, hE] at hR
  cases hR

theorem nullityPair_does_not_separate :
    ¬ ∃ f : Nat × Nat → Bool,
      f repairDeformation.nullityPair = true ∧
      f erasureDeformation.nullityPair = false := by
  rintro ⟨f, hR, hE⟩
  exact any_separator_must_separate_examples
    Deformation.nullityPair f hR hE same_nullityPair

theorem receipt_separates_examples :
    repairDeformation.receipt ≠ erasureDeformation.receipt := by
  decide

/-! ## Phi1 / Gamma2: finite triangle trichotomy

A triangle is three signed integer edge residuals.  Phi1 is the
first elementary symmetric sum, Gamma2 the second.  The sign
alphabet is derived: `signLabel` is defined by the order on `Int`,
its range is proved to be exactly `{-1, 0, 1}`, and each label is
proved equivalent to the corresponding sign condition.  No label
is primitive and no classification is assumed. -/

structure Triangle where
  x : Int
  y : Int
  z : Int

def phi1 (t : Triangle) : Int :=
  t.x + t.y + t.z

def gamma2 (t : Triangle) : Int :=
  t.x * t.y + t.y * t.z + t.z * t.x

/-- Exact rational normalisations (means over the three edges). -/
def phi1Rat (t : Triangle) : Rat :=
  Rat.divInt (phi1 t) 3

def gamma2Rat (t : Triangle) : Rat :=
  Rat.divInt (gamma2 t) 3

/-- The derived sign label.  The alphabet `{-1, 0, 1}` is the range
of this function, proved below -- it is not a primitive type. -/
def signLabel (a : Int) : Int :=
  if a < 0 then -1 else if a = 0 then 0 else 1

theorem int_trichotomy (a : Int) : a < 0 ∨ a = 0 ∨ 0 < a := by
  omega

theorem int_trichotomy_exclusive (a : Int) :
    ¬ (a < 0 ∧ a = 0) ∧ ¬ (a < 0 ∧ 0 < a) ∧ ¬ (a = 0 ∧ 0 < a) := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem signLabel_mem (a : Int) :
    signLabel a = -1 ∨ signLabel a = 0 ∨ signLabel a = 1 := by
  unfold signLabel
  by_cases h1 : a < 0 <;> by_cases h2 : a = 0 <;>
    simp [h1, h2] <;> omega

theorem signLabel_eq_neg_one_iff (a : Int) :
    signLabel a = -1 ↔ a < 0 := by
  unfold signLabel
  by_cases h1 : a < 0 <;> by_cases h2 : a = 0 <;>
    simp [h1, h2] <;> omega

theorem signLabel_eq_zero_iff (a : Int) :
    signLabel a = 0 ↔ a = 0 := by
  unfold signLabel
  by_cases h1 : a < 0 <;> by_cases h2 : a = 0 <;>
    simp [h1, h2] <;> omega

theorem signLabel_eq_one_iff (a : Int) :
    signLabel a = 1 ↔ 0 < a := by
  unfold signLabel
  by_cases h1 : a < 0 <;> by_cases h2 : a = 0 <;>
    simp [h1, h2] <;> omega

/-- The alphabet is exactly the derived range of `signLabel`:
every value taken is in `{-1, 0, 1}`, and each of the three is taken. -/
theorem signLabel_range (v : Int) :
    (∃ a : Int, signLabel a = v) ↔ v = -1 ∨ v = 0 ∨ v = 1 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact signLabel_mem a
  · rintro (rfl | rfl | rfl)
    · exact ⟨-2, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩

/-- Triangle trichotomy, Phi1 side and Gamma2 side: each of Phi1 and
Gamma2 is negative, zero, or positive, exclusively, and the derived
label pair lies in the nine-cell product of the derived alphabet. -/
theorem triangle_trichotomy (t : Triangle) :
    (phi1 t < 0 ∨ phi1 t = 0 ∨ 0 < phi1 t) ∧
    (gamma2 t < 0 ∨ gamma2 t = 0 ∨ 0 < gamma2 t) :=
  ⟨int_trichotomy _, int_trichotomy _⟩

theorem triangle_label_pair_mem (t : Triangle) :
    (signLabel (phi1 t) = -1 ∨ signLabel (phi1 t) = 0 ∨
      signLabel (phi1 t) = 1) ∧
    (signLabel (gamma2 t) = -1 ∨ signLabel (gamma2 t) = 0 ∨
      signLabel (gamma2 t) = 1) :=
  ⟨signLabel_mem _, signLabel_mem _⟩

/-- Sign of the exact rational normalisation `a /. 3` is the sign of
the integer `a`: scaling by the positive denominator `3` changes
nothing.  Proved from core `Rat` lemmas, no floating point. -/
theorem divInt_three_nonneg_iff (a : Int) :
    0 ≤ Rat.divInt a 3 ↔ 0 ≤ a :=
  Rat.divInt_nonneg_iff_of_pos_right (by decide)

theorem divInt_three_eq_zero_iff (a : Int) :
    Rat.divInt a 3 = 0 ↔ a = 0 := by
  have h0 : (0 : Rat) = Rat.divInt 0 3 := (Rat.zero_divInt 3).symm
  rw [h0, Rat.divInt_eq_divInt_iff (by decide) (by decide)]
  constructor <;> intro h <;> omega

theorem divInt_three_pos_iff (a : Int) :
    0 < Rat.divInt a 3 ↔ 0 < a := by
  rw [Rat.lt_iff_le_and_ne]
  constructor
  · rintro ⟨hge, hne⟩
    have hge' : 0 ≤ a := (divInt_three_nonneg_iff a).mp hge
    have hne' : a ≠ 0 := by
      intro ha
      exact hne ((divInt_three_eq_zero_iff a).mpr ha).symm
    omega
  · intro hpos
    constructor
    · exact (divInt_three_nonneg_iff a).mpr (by omega)
    · intro heq
      have : a = 0 := (divInt_three_eq_zero_iff a).mp heq.symm
      omega

theorem phi1Rat_sign (t : Triangle) :
    (0 < phi1Rat t ↔ 0 < phi1 t) ∧
    (phi1Rat t = 0 ↔ phi1 t = 0) ∧
    (phi1Rat t < 0 ↔ phi1 t < 0) := by
  refine ⟨divInt_three_pos_iff _, divInt_three_eq_zero_iff _, ?_⟩
  constructor
  · intro h
    by_cases hphi : phi1 t < 0
    · exact hphi
    · exfalso
      have hge : 0 ≤ phi1Rat t :=
        (divInt_three_nonneg_iff _).mpr (by omega)
      have : ¬ phi1Rat t < 0 := Rat.not_lt.mpr hge
      exact this h
  · intro h
    by_cases hrat : phi1Rat t < 0
    · exact hrat
    · exfalso
      have hge : 0 ≤ phi1Rat t := Rat.not_lt.mp hrat
      have hge' : 0 ≤ phi1 t := (divInt_three_nonneg_iff _).mp hge
      omega

theorem gamma2Rat_sign (t : Triangle) :
    (0 < gamma2Rat t ↔ 0 < gamma2 t) ∧
    (gamma2Rat t = 0 ↔ gamma2 t = 0) ∧
    (gamma2Rat t < 0 ↔ gamma2 t < 0) := by
  refine ⟨divInt_three_pos_iff _, divInt_three_eq_zero_iff _, ?_⟩
  constructor
  · intro h
    by_cases hg : gamma2 t < 0
    · exact hg
    · exfalso
      have hge : 0 ≤ gamma2Rat t :=
        (divInt_three_nonneg_iff _).mpr (by omega)
      exact Rat.not_lt.mpr hge h
  · intro h
    by_cases hrat : gamma2Rat t < 0
    · exact hrat
    · exfalso
      have hge : 0 ≤ gamma2Rat t := Rat.not_lt.mp hrat
      have hge' : 0 ≤ gamma2 t := (divInt_three_nonneg_iff _).mp hge
      omega

/-! ### The discriminant: one trichotomy branch is empty

`disc = Phi1^2 - 3*Gamma2`.  Twice the discriminant is the sum of
the three squared edge differences, so `disc < 0` never occurs,
`disc = 0` exactly on the diagonal, and `disc > 0` otherwise.
The label of `disc` therefore takes only the derived values
`{0, 1}` -- a constraint on the alphabet, derived from the
definitions, not imposed on them. -/

def disc (t : Triangle) : Int :=
  phi1 t * phi1 t - 3 * gamma2 t

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have e : a * a = (-a) * (-a) := (Int.neg_mul_neg a a).symm
    rw [e]
    exact Int.mul_nonneg (by omega) (by omega)

theorem two_disc_eq_sum_sq (t : Triangle) :
    2 * disc t =
      (t.x - t.y) * (t.x - t.y) +
      (t.y - t.z) * (t.y - t.z) +
      (t.z - t.x) * (t.z - t.x) := by
  unfold disc phi1 gamma2
  have c1 : t.x * t.y = t.y * t.x := Int.mul_comm _ _
  have c2 : t.y * t.z = t.z * t.y := Int.mul_comm _ _
  have c3 : t.z * t.x = t.x * t.z := Int.mul_comm _ _
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add,
    Int.neg_mul, Int.mul_neg]
  omega

theorem disc_nonneg (t : Triangle) : 0 ≤ disc t := by
  have h := two_disc_eq_sum_sq t
  have h1 := sq_nonneg (t.x - t.y)
  have h2 := sq_nonneg (t.y - t.z)
  have h3 := sq_nonneg (t.z - t.x)
  omega

theorem disc_eq_zero_iff (t : Triangle) :
    disc t = 0 ↔ t.x = t.y ∧ t.y = t.z := by
  constructor
  · intro hdisc
    have h := two_disc_eq_sum_sq t
    have h1 := sq_nonneg (t.x - t.y)
    have h2 := sq_nonneg (t.y - t.z)
    have h3 := sq_nonneg (t.z - t.x)
    have e1 : (t.x - t.y) * (t.x - t.y) = 0 := by omega
    have e2 : (t.y - t.z) * (t.y - t.z) = 0 := by omega
    have d1 : t.x - t.y = 0 := by
      rcases Int.mul_eq_zero.mp e1 with h' | h' <;> exact h'
    have d2 : t.y - t.z = 0 := by
      rcases Int.mul_eq_zero.mp e2 with h' | h' <;> exact h'
    constructor <;> omega
  · rintro ⟨hxy, hyz⟩
    unfold disc phi1 gamma2
    rw [hxy, hyz]
    simp only [Int.add_mul, Int.mul_add]
    omega

/-- The discriminant trichotomy with its empty branch made explicit. -/
theorem disc_trichotomy (t : Triangle) :
    (disc t = 0 ∧ t.x = t.y ∧ t.y = t.z) ∨
    (0 < disc t ∧ ¬ (t.x = t.y ∧ t.y = t.z)) := by
  have hnn := disc_nonneg t
  by_cases hzero : disc t = 0
  · exact Or.inl ⟨hzero, (disc_eq_zero_iff t).mp hzero⟩
  · refine Or.inr ⟨by omega, ?_⟩
    intro hdiag
    exact hzero ((disc_eq_zero_iff t).mpr hdiag)

theorem signLabel_disc_mem (t : Triangle) :
    signLabel (disc t) = 0 ∨ signLabel (disc t) = 1 := by
  rcases disc_trichotomy t with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl ((signLabel_eq_zero_iff _).mpr h)
  · exact Or.inr ((signLabel_eq_one_iff _).mpr h)

/-- Scaled exact inequality `3 * Gamma2 ≤ Phi1^2`, i.e.
`Gamma2/3 ≤ (Phi1/3)^2` with denominators cleared -- integers only. -/
theorem three_gamma2_le_phi1_sq (t : Triangle) :
    3 * gamma2 t ≤ phi1 t * phi1 t := by
  have h := disc_nonneg t
  unfold disc at h
  omega

/-- If Phi1 vanishes then Gamma2 is non-positive: the label pair
`(0, 1)` is unrealisable.  Another derived constraint on the
nine-cell alphabet product. -/
theorem gamma2_nonpos_of_phi1_zero (t : Triangle) (h : phi1 t = 0) :
    gamma2 t ≤ 0 := by
  have hle := three_gamma2_le_phi1_sq t
  rw [h] at hle
  simp at hle
  omega

theorem label_pair_zero_one_unrealisable (t : Triangle) :
    ¬ (signLabel (phi1 t) = 0 ∧ signLabel (gamma2 t) = 1) := by
  rintro ⟨hphi, hgamma⟩
  have hphi0 : phi1 t = 0 := (signLabel_eq_zero_iff _).mp hphi
  have hgpos : 0 < gamma2 t := (signLabel_eq_one_iff _).mp hgamma
  have hgnonpos := gamma2_nonpos_of_phi1_zero t hphi0
  omega

/-- Phi1 = Gamma2 = 0 forces the zero triangle. -/
theorem eq_zero_of_phi1_gamma2_zero (t : Triangle)
    (hphi : phi1 t = 0) (hgamma : gamma2 t = 0) :
    t.x = 0 ∧ t.y = 0 ∧ t.z = 0 := by
  have hdisc : disc t = 0 := by
    unfold disc
    rw [hphi, hgamma]
    decide
  have hdiag := (disc_eq_zero_iff t).mp hdisc
  unfold phi1 at hphi
  constructor
  · omega
  · constructor <;> omega

/-! ### Concrete triangles (exact values, checked by computation) -/

def triEquilateral : Triangle := ⟨1, 1, 1⟩
def triNegEquilateral : Triangle := ⟨-1, -1, -1⟩
def triAxis : Triangle := ⟨1, 0, 0⟩
def triBalanced : Triangle := ⟨1, -1, 0⟩
def triZero : Triangle := ⟨0, 0, 0⟩

theorem triEquilateral_values :
    phi1 triEquilateral = 3 ∧ gamma2 triEquilateral = 3 ∧
    disc triEquilateral = 0 ∧
    signLabel (phi1 triEquilateral) = 1 ∧
    signLabel (gamma2 triEquilateral) = 1 := by
  decide

theorem triNegEquilateral_values :
    phi1 triNegEquilateral = -3 ∧ gamma2 triNegEquilateral = 3 ∧
    disc triNegEquilateral = 0 ∧
    signLabel (phi1 triNegEquilateral) = -1 ∧
    signLabel (gamma2 triNegEquilateral) = 1 := by
  decide

theorem triAxis_values :
    phi1 triAxis = 1 ∧ gamma2 triAxis = 0 ∧ disc triAxis = 1 ∧
    signLabel (phi1 triAxis) = 1 ∧ signLabel (gamma2 triAxis) = 0 := by
  decide

theorem triBalanced_values :
    phi1 triBalanced = 0 ∧ gamma2 triBalanced = -1 ∧
    disc triBalanced = 3 ∧
    signLabel (phi1 triBalanced) = 0 ∧
    signLabel (gamma2 triBalanced) = -1 := by
  decide

theorem triZero_values :
    phi1 triZero = 0 ∧ gamma2 triZero = 0 ∧ disc triZero = 0 := by
  decide

theorem triEquilateral_rat :
    phi1Rat triEquilateral = 1 ∧ gamma2Rat triEquilateral = 1 := by
  constructor
  · unfold phi1Rat
    rw [show phi1 triEquilateral = 3 from by decide]
    exact Rat.divInt_self' (by decide)
  · unfold gamma2Rat
    rw [show gamma2 triEquilateral = 3 from by decide]
    exact Rat.divInt_self' (by decide)

theorem triBalanced_rat :
    phi1Rat triBalanced = 0 ∧ gamma2Rat triBalanced = Rat.divInt (-1) 3 := by
  constructor
  · unfold phi1Rat
    rw [show phi1 triBalanced = 0 from by decide]
    exact Rat.zero_divInt 3
  · unfold gamma2Rat
    rw [show gamma2 triBalanced = -1 from by decide]

/-- Sharpness: the other eight label pairs are all realised, so
`(0, 1)` is the *only* unrealisable cell of the derived nine-cell
alphabet product. -/
theorem eight_label_pairs_realised :
    (∃ t : Triangle, signLabel (phi1 t) = -1 ∧ signLabel (gamma2 t) = -1) ∧
    (∃ t : Triangle, signLabel (phi1 t) = -1 ∧ signLabel (gamma2 t) = 0) ∧
    (∃ t : Triangle, signLabel (phi1 t) = -1 ∧ signLabel (gamma2 t) = 1) ∧
    (∃ t : Triangle, signLabel (phi1 t) = 0 ∧ signLabel (gamma2 t) = -1) ∧
    (∃ t : Triangle, signLabel (phi1 t) = 0 ∧ signLabel (gamma2 t) = 0) ∧
    (∃ t : Triangle, signLabel (phi1 t) = 1 ∧ signLabel (gamma2 t) = -1) ∧
    (∃ t : Triangle, signLabel (phi1 t) = 1 ∧ signLabel (gamma2 t) = 0) ∧
    (∃ t : Triangle, signLabel (phi1 t) = 1 ∧ signLabel (gamma2 t) = 1) :=
  ⟨⟨⟨-2, 1, 0⟩, by decide, by decide⟩,
   ⟨⟨-1, 0, 0⟩, by decide, by decide⟩,
   ⟨⟨-1, -1, -1⟩, by decide, by decide⟩,
   ⟨⟨1, -1, 0⟩, by decide, by decide⟩,
   ⟨⟨0, 0, 0⟩, by decide, by decide⟩,
   ⟨⟨2, -1, 0⟩, by decide, by decide⟩,
   ⟨⟨1, 0, 0⟩, by decide, by decide⟩,
   ⟨⟨1, 1, 1⟩, by decide, by decide⟩⟩

end DDC

-- Axiom audit for the headline results.  Expected: no `sorryAx`;
-- only standard Lean axioms (if any) may appear.
#print axioms DDC.obstruction_iff_witness
#print axioms DDC.classify_exhaustive
#print axioms DDC.return_not_implies_distinction
#print axioms DDC.distinction_not_implies_return
#print axioms DDC.no_classifier_from_nullity_alone
#print axioms DDC.receipt_distinguishes
#print axioms DDC.any_separator_must_separate_examples
#print axioms DDC.triangle_trichotomy
#print axioms DDC.disc_trichotomy
#print axioms DDC.label_pair_zero_one_unrealisable
#print axioms DDC.eight_label_pairs_realised
