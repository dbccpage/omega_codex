/-!
# LGGR II · Boolean verdicts and joint carriers

For one observation the signed defect is the global bit minus the local AND.
Its sign records disagreement with a declared evaluator. Neither verdict is
validated against an external outcome here. A representation can recover a
verdict without that verdict being the AND. Agreement alone tells us nothing
about how the verdicts were obtained.

The quotient uses equality of joint reports. The local evaluators see only
their reports. The global evaluator may depend on the whole trace.
-/

universe u v

structure PrimitiveDifference (α : Type u) (β : Type v) where
  δ : α → α → β
  Zero : β → Prop
  zero_refl : ∀ x, Zero (δ x x)
  zero_symm : ∀ x y, Zero (δ x y) → Zero (δ y x)
  zero_trans : ∀ x y z, Zero (δ x y) → Zero (δ y z) → Zero (δ x z)

namespace PrimitiveDifference

variable {α : Type u} {β : Type v}

def ZeroRel (P : PrimitiveDifference α β) (x y : α) : Prop :=
  P.Zero (P.δ x y)

theorem zeroRel_equivalence (P : PrimitiveDifference α β) :
    Equivalence P.ZeroRel where
  refl := P.zero_refl
  symm := P.zero_symm _ _
  trans := P.zero_trans _ _ _

def zeroSetoid (P : PrimitiveDifference α β) : Setoid α where
  r := P.ZeroRel
  iseqv := P.zeroRel_equivalence

def ResidualQuotient (P : PrimitiveDifference α β) : Type u :=
  Quotient P.zeroSetoid

def classOf (P : PrimitiveDifference α β) (x : α) : P.ResidualQuotient :=
  Quotient.mk P.zeroSetoid x

theorem classOf_eq_of_zero
    (P : PrimitiveDifference α β) {x y : α} (h : P.ZeroRel x y) :
    P.classOf x = P.classOf y :=
  Quotient.sound h

end PrimitiveDifference

namespace LGGR

/- D1. The flags are supplied inputs. No owner, clock or repair is constructed. -/
structure BoundaryClosureConditions where
  gRep : Bool
  gAuth : Bool
  gTime : Bool
  deriving DecidableEq, Repr

def governancePrerequisitesSatisfied (c : BoundaryClosureConditions) : Bool :=
  c.gRep && c.gAuth && c.gTime

/-- Legacy spelling for the conjunction of flags. This gives no feasibility guarantee. -/
abbrev certifiedClosurePossible := governancePrerequisitesSatisfied

theorem certified_closure_requires_auth (c : BoundaryClosureConditions)
    (h : certifiedClosurePossible c = true) : c.gAuth = true := by
  unfold certifiedClosurePossible governancePrerequisitesSatisfied at h
  revert h
  cases c.gRep <;> cases c.gAuth <;> cases c.gTime <;> decide

theorem boundary_owner_not_sufficient :
    ∃ c : BoundaryClosureConditions, c.gAuth = true ∧ certifiedClosurePossible c = false := by
  refine ⟨⟨false, true, true⟩, by decide, by decide⟩

theorem owner_not_sufficient_without_rep :
    ∃ c : BoundaryClosureConditions, c.gAuth = true ∧ c.gRep = false ∧ certifiedClosurePossible c = false := by
  refine ⟨⟨false, true, true⟩, by decide, by decide, by decide⟩

theorem owner_not_sufficient_without_time :
    ∃ c : BoundaryClosureConditions, c.gAuth = true ∧ c.gTime = false ∧ certifiedClosurePossible c = false := by
  refine ⟨⟨true, true, false⟩, by decide, by decide, by decide⟩

theorem conjunction_requires_all_three (c : BoundaryClosureConditions) :
    certifiedClosurePossible c = true ↔ (c.gRep = true ∧ c.gAuth = true ∧ c.gTime = true) := by
  unfold certifiedClosurePossible governancePrerequisitesSatisfied
  cases c.gRep <;> cases c.gAuth <;> cases c.gTime <;> decide

theorem any_missing_blocks_closure (c : BoundaryClosureConditions)
    (h : c.gRep = false ∨ c.gAuth = false ∨ c.gTime = false) :
    certifiedClosurePossible c = false := by
  unfold certifiedClosurePossible governancePrerequisitesSatisfied
  rcases h with h1 | h2 | h3
  · rw [h1]; rfl
  · rw [h2]; cases c.gRep <;> rfl
  · rw [h3]; cases c.gRep <;> cases c.gAuth <;> rfl

theorem governance_prerequisites_require_auth (c : BoundaryClosureConditions)
    (h : governancePrerequisitesSatisfied c = true) : c.gAuth = true :=
  certified_closure_requires_auth c h

structure BooleanBoundary where
  e1 : Bool
  e2 : Bool
  eG : Bool
  rep : Bool × Bool × Bool
  gAuth : Bool
  gTime : Bool
  deriving DecidableEq, Repr

/-- M3. Pointwise recovery reads only the third reported bit. The first two
bits are unconstrained. No uniform decoder over a population is inferred. -/
def weakBoundarySufficiency (b : BooleanBoundary) : Prop :=
  b.rep.2.2 = b.eG

/-- Equality to this specific AND on one record. Arbitrary quotient
factorization is a different question, addressed in M8 below. -/
def evaluatorFactorization (b : BooleanBoundary) : Prop :=
  b.eG = (b.e1 && b.e2)

theorem weak_boundary_sufficiency_does_not_force_factorization :
    ∃ b : BooleanBoundary,
      weakBoundarySufficiency b ∧
      b.gAuth = true ∧
      b.gTime = true ∧
      ¬ evaluatorFactorization b := by
  refine ⟨⟨true, true, false, (true, true, false), true, true⟩, ?_⟩
  dsimp [weakBoundarySufficiency, evaluatorFactorization]
  decide

def productSufficiency (b : BooleanBoundary) : Prop :=
  b.rep.2.2 = (b.e1 && b.e2)

theorem product_sufficiency_iff_evaluator_factorization (b : BooleanBoundary)
    (h_rec : weakBoundarySufficiency b) :
    productSufficiency b ↔ evaluatorFactorization b := by
  dsimp [weakBoundarySufficiency] at h_rec
  dsimp [productSufficiency, evaluatorFactorization]
  rw [h_rec]

/-- If weak recovery holds on every record, the third projection
itself is a uniform decoder on the whole report type. -/
theorem uniform_recovery_gives_decoder {X : Type u} (b : X → BooleanBoundary)
    (h : ∀ x, weakBoundarySufficiency (b x)) :
    ∃ d : Bool × Bool × Bool → Bool, ∀ x, d (b x).rep = (b x).eG :=
  ⟨fun r => r.2.2, h⟩

/-- A different decoder may work even when the third projection fails. -/
theorem decoder_without_third_bit_recovery :
    ∃ b : Bool → BooleanBoundary,
      (∃ d : Bool × Bool × Bool → Bool, ∀ x, d (b x).rep = (b x).eG) ∧
      ∀ x, ¬ weakBoundarySufficiency (b x) := by
  refine ⟨fun x => ⟨x, true, x, (x, true, !x), true, true⟩,
    ⟨Prod.fst, fun _ => rfl⟩, ?_⟩
  intro x
  unfold weakBoundarySufficiency
  cases x <;> decide

/-- M4 needs recovery. A stored product can disagree with the global bit. -/
theorem product_without_recovery :
    ∃ b : BooleanBoundary, productSufficiency b ∧ ¬ weakBoundarySufficiency b ∧
      ¬ evaluatorFactorization b := by
  refine ⟨⟨true, true, false, (true, true, true), true, true⟩, ?_⟩
  dsimp [productSufficiency, weakBoundarySufficiency, evaluatorFactorization]
  decide

/-- The difference of two bits has three possible integer values. -/
def BinaryDefect (x : Int) : Prop :=
  x = -1 ∨ x = 0 ∨ x = 1

/-- M5. Arbitrary triples need not sum to a single bit difference.
This does not rule out addition along compatible chains. -/
theorem three_binary_defects_sum_can_leave_binary_range :
    ∃ d1 d2 d3 : Int, BinaryDefect d1 ∧ BinaryDefect d2 ∧ BinaryDefect d3 ∧ ¬ BinaryDefect (d1 + d2 + d3) := by
  refine ⟨-1, -1, -1, ?_, ?_, ?_, ?_⟩
  · left; rfl
  · left; rfl
  · left; rfl
  · intro h
    rcases h with h | h | h <;> revert h <;> decide

def orgDelta (eG : Bool) (eLocalProd : Bool) : Int :=
  (if eG then 1 else 0) - (if eLocalProd then 1 else 0)

theorem orgDelta_range (eG : Bool) (eLocalProd : Bool) :
    BinaryDefect (orgDelta eG eLocalProd) := by
  unfold orgDelta BinaryDefect
  cases eG <;> cases eLocalProd <;> decide

/-- In a chain the two intermediate bits cancel. -/
theorem orgDelta_telescope (a b c d : Bool) :
    orgDelta a b + orgDelta b c + orgDelta c d = orgDelta a d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem orgDelta_zero_iff (g l : Bool) : orgDelta g l = 0 ↔ g = l := by
  cases g <;> cases l <;> decide

theorem orgDelta_positive_one_iff (g l : Bool) :
    orgDelta g l = 1 ↔ g = true ∧ l = false := by
  cases g <;> cases l <;> decide

theorem organizational_lggr_instance :
    orgDelta false true = -1 := by
  rfl

theorem organizational_all_pass_instance :
    orgDelta true true = 0 := by
  rfl

/-- Both aggregate bits fail. A false AND requires at least one failed
local check and leaves the other local checks undetermined. -/
theorem organizational_all_fail_instance :
    orgDelta false false = 0 := by
  rfl

/-- Historical name for global pass with local product false. No judgment of merit follows. -/
theorem organizational_unearned_success_instance :
    orgDelta true false = 1 := by
  rfl

theorem orgDelta_is_negative_one_iff (eG : Bool) (eLocalProd : Bool) :
    orgDelta eG eLocalProd = -1 ↔ (eG = false ∧ eLocalProd = true) := by
  unfold orgDelta
  cases eG <;> cases eLocalProd <;> decide

universe w z

structure ComposedTrace (α : Type u) (β : Type v) where
  left : α
  right : β

def jointCarrier {α : Type u} {β : Type v} {P : Type w} {Q : Type z}
    (π1 : α → P) (π2 : β → Q) (c : ComposedTrace α β) : P × Q :=
  (π1 c.left, π2 c.right)

def jointCarrierPD {α : Type u} {β : Type v} {P : Type w} {Q : Type z}
    (π1 : α → P) (π2 : β → Q) :
    PrimitiveDifference (ComposedTrace α β) Prop where
  δ := fun a b => jointCarrier π1 π2 a = jointCarrier π1 π2 b
  Zero := fun h => h
  zero_refl := fun _ => rfl
  zero_symm := fun _ _ h => h.symm
  zero_trans := fun _ _ _ hxy hyz => hxy.trans hyz

def orgDeltaComposed {α : Type u} {β : Type v} {P : Type w} {Q : Type z}
    (π1 : α → P) (π2 : β → Q)
    (e1 : P → Bool) (e2 : Q → Bool) (Eg : ComposedTrace α β → Bool)
    (c : ComposedTrace α β) : Int :=
  orgDelta (Eg c) (e1 (π1 c.left) && e2 (π2 c.right))

def LocallyGreen {α : Type u} {β : Type v} {P : Type w} {Q : Type z}
    (π1 : α → P) (π2 : β → Q) (e1 : P → Bool) (e2 : Q → Bool)
    (c : ComposedTrace α β) : Prop :=
  e1 (π1 c.left) = true ∧ e2 (π2 c.right) = true

theorem locally_green_transport {α : Type u} {β : Type v} {P : Type w} {Q : Type z}
    (π1 : α → P) (π2 : β → Q) (e1 : P → Bool) (e2 : Q → Bool)
    {c c' : ComposedTrace α β}
    (hclass : jointCarrier π1 π2 c = jointCarrier π1 π2 c')
    (hgreen : LocallyGreen π1 π2 e1 e2 c) :
    LocallyGreen π1 π2 e1 e2 c' := by
  obtain ⟨hg1, hg2⟩ := hgreen
  have h1 : π1 c.left = π1 c'.left := congrArg Prod.fst hclass
  have h2 : π2 c.right = π2 c'.right := congrArg Prod.snd hclass
  refine ⟨?_, ?_⟩
  · rw [← h1]; exact hg1
  · rw [← h2]; exact hg2

/-- M9 needs a locally green class. On a mixed class with a constant
false local bit, the only possible defects are zero and positive one. -/
theorem mixing_without_local_green :
    let π : Bool → Unit := fun _ => ()
    let e : Unit → Bool := fun _ => false
    let g : ComposedTrace Bool Bool → Bool := fun c => c.left
    jointCarrier π π ⟨true, false⟩ = jointCarrier π π ⟨false, false⟩ ∧
      g ⟨true, false⟩ ≠ g ⟨false, false⟩ ∧
      ∀ c, orgDeltaComposed π π e e g c ≠ -1 := by
  refine ⟨rfl, by decide, ?_⟩
  rintro ⟨x, y⟩
  cases x <;> cases y <;> decide

theorem boundary_carrier_mixing_forces_lggr
    {α : Type u} {β : Type v} {P : Type w} {Q : Type z}
    (π1 : α → P) (π2 : β → Q) (e1 : P → Bool) (e2 : Q → Bool)
    (Eg : ComposedTrace α β → Bool) {c c' : ComposedTrace α β}
    (hclass : jointCarrier π1 π2 c = jointCarrier π1 π2 c')
    (hgreen : LocallyGreen π1 π2 e1 e2 c)
    (hmix : Eg c ≠ Eg c') :
    ∃ d : ComposedTrace α β,
      (d = c ∨ d = c') ∧
      jointCarrier π1 π2 d = jointCarrier π1 π2 c ∧
      orgDeltaComposed π1 π2 e1 e2 Eg d = -1 := by
  obtain ⟨hg1, hg2⟩ := hgreen
  obtain ⟨hg1', hg2'⟩ := locally_green_transport π1 π2 e1 e2 hclass ⟨hg1, hg2⟩
  cases hEc : Eg c with
  | false =>
    refine ⟨c, Or.inl rfl, rfl, ?_⟩
    unfold orgDeltaComposed orgDelta
    rw [hEc, hg1, hg2]
    rfl
  | true =>
    have hEc' : Eg c' = false := by
      cases hEc' : Eg c' with
      | false => rfl
      | true =>
        rw [hEc, hEc'] at hmix
        exact absurd rfl hmix
    refine ⟨c', Or.inr rfl, hclass.symm, ?_⟩
    unfold orgDeltaComposed orgDelta
    rw [hEc', hg1', hg2']
    rfl

theorem boundary_carrier_mixing_blocks_quotient_factorization
    {α : Type u} {β : Type v} {P : Type w} {Q : Type z}
    (π1 : α → P) (π2 : β → Q)
    (Eg : ComposedTrace α β → Bool) {c c' : ComposedTrace α β}
    (hclass : jointCarrier π1 π2 c = jointCarrier π1 π2 c')
    (hmix : Eg c ≠ Eg c') :
    ¬ (∃ F : (jointCarrierPD π1 π2).ResidualQuotient → Bool,
        ∀ x : ComposedTrace α β,
          F ((jointCarrierPD π1 π2).classOf x) = Eg x) := by
  intro ⟨F, hF⟩
  have hz : (jointCarrierPD π1 π2).ZeroRel c c' := hclass
  have h_eq : (jointCarrierPD π1 π2).classOf c = (jointCarrierPD π1 π2).classOf c' :=
    (jointCarrierPD π1 π2).classOf_eq_of_zero hz
  have hFc := hF c
  have hFc' := hF c'
  rw [← hFc, ← hFc', h_eq] at hmix
  exact hmix rfl

/-- M8. A decoder exists exactly when the global bit is constant
on each joint report. It need not be the local product. -/
theorem quotient_factorization_iff
    {α : Type u} {β : Type v} {P : Type w} {Q : Type z}
    (π1 : α → P) (π2 : β → Q) (Eg : ComposedTrace α β → Bool) :
    (∃ F : (jointCarrierPD π1 π2).ResidualQuotient → Bool,
      ∀ x, F ((jointCarrierPD π1 π2).classOf x) = Eg x) ↔
    ∀ x y, jointCarrier π1 π2 x = jointCarrier π1 π2 y → Eg x = Eg y := by
  constructor
  · rintro ⟨F, hF⟩ x y h
    rw [← hF x, ← hF y, (jointCarrierPD π1 π2).classOf_eq_of_zero h]
  · intro h
    exact ⟨Quotient.lift Eg h, fun _ => rfl⟩

/-- M7. One copied bit suffices for equality when the global bit is false
or all peers pass. The equalities say nothing about detector provenance. -/
theorem copied_bit_zero_iff (g peers : Bool) :
    orgDelta g (g && peers) = 0 ↔ g = false ∨ peers = true := by
  cases g <;> cases peers <;> decide

theorem copied_bit_failing_peer : orgDelta true (true && false) = 1 := rfl

/-- The legacy collapse names below express pointwise identities only. -/
theorem aligned_validator_collapsing_detector (eG : Bool) :
    orgDelta eG eG = 0 := by
  cases eG <;> rfl

theorem aligned_validator_proxy_collapsing_detector (eG : Bool) (other_passes : Bool)
    (h_other : other_passes = true) :
    orgDelta eG (eG && other_passes) = 0 := by
  rw [h_other]
  cases eG <;> rfl

theorem red_verdict_sound_detection (eG : Bool) (eLocalProd : Bool)
    (h : orgDelta eG eLocalProd = -1) :
    eLocalProd = true ∧ eG = false := by
  cases eG <;> cases eLocalProd <;> revert h <;> decide

theorem green_verdict_unsound_as_certificate :
    ∃ eG eLocalProd : Bool, orgDelta eG eLocalProd = 0 ∧ ¬ (eG = true ∧ eLocalProd = true) := by
  refine ⟨false, false, by rfl, by decide⟩
-- Defect-focused aliases; earlier names remain available for compatibility.
theorem zero_defect_does_not_imply_all_pass :
    ∃ eG eLocalProd : Bool, orgDelta eG eLocalProd = 0 ∧ ¬ (eG = true ∧ eLocalProd = true) :=
  green_verdict_unsound_as_certificate

theorem aligned_local_product_forces_zero_defect (eG : Bool) :
    orgDelta eG eG = 0 :=
  aligned_validator_collapsing_detector eG

theorem aligned_validator_forces_zero_defect (eG : Bool) :
    orgDelta eG eG = 0 :=
  aligned_local_product_forces_zero_defect eG

theorem governance_prerequisites_require_boundary_owner
    (c : BoundaryClosureConditions)
    (h : governancePrerequisitesSatisfied c = true) :
    c.gAuth = true :=
  governance_prerequisites_require_auth c h

-- Compatibility alias retained for earlier clients.
theorem certified_closure_requires_boundary_owner
    (c : BoundaryClosureConditions)
    (h : certifiedClosurePossible c = true) :
    c.gAuth = true :=
  governance_prerequisites_require_boundary_owner c h

theorem boundary_owner_alone_is_insufficient :
    ∃ c : BoundaryClosureConditions,
      c.gAuth = true ∧ certifiedClosurePossible c = false :=
  boundary_owner_not_sufficient

theorem non_additivity_range_obstruction :
    ∃ d1 d2 d3 : Int,
      BinaryDefect d1 ∧ BinaryDefect d2 ∧ BinaryDefect d3 ∧ ¬ BinaryDefect (d1 + d2 + d3) :=
  three_binary_defects_sum_can_leave_binary_range

theorem weak_sufficiency_counterexample :
    ∃ b : BooleanBoundary,
      weakBoundarySufficiency b ∧
      b.gAuth = true ∧
      b.gTime = true ∧
      ¬ evaluatorFactorization b :=
  weak_boundary_sufficiency_does_not_force_factorization

theorem worked_instance_lggr :
    orgDelta false true = -1 :=
  organizational_lggr_instance

theorem aligned_detector_collapses (eG : Bool) :
    orgDelta eG eG = 0 :=
  aligned_validator_collapsing_detector eG

theorem red_is_sound_detection (eG : Bool) (eLocalProd : Bool)
    (h : orgDelta eG eLocalProd = -1) :
    eLocalProd = true ∧ eG = false :=
  red_verdict_sound_detection eG eLocalProd h

end LGGR

namespace OrganizationalExample

def governance (rep auth time : Bool) : Bool :=
  LGGR.governancePrerequisitesSatisfied ⟨rep, auth, time⟩

def agreement (localPass global_ : Bool) : Bool :=
  localPass == global_

def checkedAgreement
    (localPass global_ rep auth time : Bool) : Bool :=
  agreement localPass global_ &&
    governance rep auth time

def passingAgreement
    (localPass global_ rep auth time : Bool) : Bool :=
  checkedAgreement localPass global_ rep auth time &&
    global_

/-- D2. Agreement admits joint failure even with all three flags set. -/
theorem checkedAgreement_iff (l g r a t : Bool) :
    checkedAgreement l g r a t = true ↔
      LGGR.orgDelta g l = 0 ∧ governance r a t = true := by
  cases l <;> cases g <;> cases r <;> cases a <;> cases t <;> decide

theorem passingAgreement_iff (l g r a t : Bool) :
    passingAgreement l g r a t = true ↔
      l = true ∧ g = true ∧ governance r a t = true := by
  cases l <;> cases g <;> cases r <;> cases a <;> cases t <;> decide

example :
    checkedAgreement false false true true true = true :=
  rfl

example :
    passingAgreement false false true true true = false :=
  rfl

example :
    passingAgreement true true true true true = true :=
  rfl

end OrganizationalExample

namespace JointRepairExample

inductive Action where
  | a
  | b
  | c
  deriving DecidableEq

/-- `{a,b}`, `{b,c}`, and `{c,a}`, indexed by the numeric value of a `Fin 3`. -/
def allowedNat (n : Nat) (act : Action) : Bool :=
  match act with
  | .a => n == 0 || n == 2
  | .b => n == 0 || n == 1
  | .c => n == 1 || n == 2

def allowed (i : Fin 3) (act : Action) : Bool :=
  allowedNat i.val act

def i0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
def i1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
def i2 : Fin 3 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩

theorem val3 (n : Nat) (h : n < 3) : n = 0 ∨ n = 1 ∨ n = 2 :=
  match n, h with
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr (Or.inl rfl)
  | 2, _ => Or.inr (Or.inr rfl)
  | n + 3, h => False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 n) h)

theorem transport (act : Action) {n m : Nat} (h : n = m) (hm : allowedNat m act = true) :
    allowedNat n act = true :=
  (congrArg (fun k => allowedNat k act) h).trans hm

theorem eachUnitNonempty (i : Fin 3) : ∃ act : Action, allowed i act = true :=
  Or.elim (val3 i.val i.isLt)
    (fun h => ⟨.a, transport .a h rfl⟩)
    (fun rest =>
      Or.elim rest
        (fun h => ⟨.b, transport .b h rfl⟩)
        (fun h => ⟨.a, transport .a h rfl⟩))

theorem eachPairIntersects (i j : Fin 3) :
    ∃ act : Action, allowed i act = true ∧ allowed j act = true :=
  Or.elim (val3 i.val i.isLt)
    (fun hi =>
      Or.elim (val3 j.val j.isLt)
        (fun hj => ⟨.a, transport .a hi rfl, transport .a hj rfl⟩)
        (fun rest =>
          Or.elim rest
            (fun hj => ⟨.b, transport .b hi rfl, transport .b hj rfl⟩)
            (fun hj => ⟨.a, transport .a hi rfl, transport .a hj rfl⟩)))
    (fun irest =>
      Or.elim irest
        (fun hi =>
          Or.elim (val3 j.val j.isLt)
            (fun hj => ⟨.b, transport .b hi rfl, transport .b hj rfl⟩)
            (fun rest =>
              Or.elim rest
                (fun hj => ⟨.b, transport .b hi rfl, transport .b hj rfl⟩)
                (fun hj => ⟨.c, transport .c hi rfl, transport .c hj rfl⟩)))
        (fun hi =>
          Or.elim (val3 j.val j.isLt)
            (fun hj => ⟨.a, transport .a hi rfl, transport .a hj rfl⟩)
            (fun rest =>
              Or.elim rest
                (fun hj => ⟨.c, transport .c hi rfl, transport .c hj rfl⟩)
                (fun hj => ⟨.a, transport .a hi rfl, transport .a hj rfl⟩))))

theorem tripleIntersectionEmpty :
    ¬ ∃ act : Action, ∀ i : Fin 3, allowed i act = true :=
  fun ⟨act, hall⟩ =>
    match act with
    | .a => Bool.noConfusion (hall i1)
    | .b => Bool.noConfusion (hall i2)
    | .c => Bool.noConfusion (hall i0)

end JointRepairExample
