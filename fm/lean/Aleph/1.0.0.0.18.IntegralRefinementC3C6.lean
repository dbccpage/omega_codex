import Std

/-!
Absorbed from `fm/lean/Tfqm/IntegralRefinementC3C6.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


namespace PontryaginResidualDualProgramme.IntegralRefinementC3C6

structure Z3 where
  c0 : Int
  c1 : Int
  c2 : Int
deriving DecidableEq, Repr

structure Z6 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
deriving DecidableEq, Repr

def d0C3 (a : Z3) : Z3 :=
  { c0 := a.c1 - a.c0
    c1 := a.c2 - a.c1
    c2 := a.c0 - a.c2 }

def d0C6 (a : Z6) : Z6 :=
  { c0 := a.c1 - a.c0
    c1 := a.c2 - a.c1
    c2 := a.c3 - a.c2
    c3 := a.c4 - a.c3
    c4 := a.c5 - a.c4
    c5 := a.c0 - a.c5 }

def charge3 (v : Z3) : Int :=
  v.c0 + v.c1 + v.c2

def charge6 (v : Z6) : Int :=
  v.c0 + v.c1 + v.c2 + v.c3 + v.c4 + v.c5

def add3 (x y : Z3) : Z3 :=
  { c0 := x.c0 + y.c0
    c1 := x.c1 + y.c1
    c2 := x.c2 + y.c2 }

def sub3 (x y : Z3) : Z3 :=
  { c0 := x.c0 - y.c0
    c1 := x.c1 - y.c1
    c2 := x.c2 - y.c2 }

def add6 (x y : Z6) : Z6 :=
  { c0 := x.c0 + y.c0
    c1 := x.c1 + y.c1
    c2 := x.c2 + y.c2
    c3 := x.c3 + y.c3
    c4 := x.c4 + y.c4
    c5 := x.c5 + y.c5 }

def scale3 (n : Int) (v : Z3) : Z3 :=
  { c0 := n * v.c0
    c1 := n * v.c1
    c2 := n * v.c2 }

theorem d0C3_charge_zero (a : Z3) : charge3 (d0C3 a) = 0 := by
  grind [charge3, d0C3]

theorem d0C6_charge_zero (a : Z6) : charge6 (d0C6 a) = 0 := by
  grind [charge6, d0C6]

theorem charge3_invariant_under_repair (v a : Z3) :
    charge3 (add3 v (d0C3 a)) = charge3 v := by
  grind [charge3, add3, d0C3]

theorem charge6_invariant_under_repair (v a : Z6) :
    charge6 (add6 v (d0C6 a)) = charge6 v := by
  grind [charge6, add6, d0C6]

def beta3 : Z3 :=
  { c0 := 1, c1 := 1, c2 := 1 }

def primitiveRepresentative : Z3 :=
  { c0 := 1, c1 := 0, c2 := 0 }

def reductionPotential : Z3 :=
  { c0 := 0, c1 := -2, c2 := -1 }

def classReductionPotential (v : Z3) : Z3 :=
  { c0 := 0
    c1 := -v.c1 - v.c2
    c2 := -v.c2 }

def InD0C3Image (v : Z3) : Prop :=
  ∃ a : Z3, d0C3 a = v

theorem primitive_representative_has_charge_one :
    charge3 primitiveRepresentative = 1 := by
  decide

theorem beta3_reduces_to_three_times_primitive :
    beta3 = add3 (d0C3 reductionPotential) (scale3 3 primitiveRepresentative) := by
  decide

theorem beta3_charge_is_three : charge3 beta3 = 3 := by
  decide

theorem integral_class_reduction (v : Z3) :
    v = add3 (d0C3 (classReductionPotential v))
      (scale3 (charge3 v) primitiveRepresentative) := by
  rcases v with ⟨v0, v1, v2⟩
  simp [add3, d0C3, classReductionPotential, scale3, charge3,
    primitiveRepresentative]
  omega

theorem same_charge_iff_difference_in_d0_image (v w : Z3) :
    charge3 v = charge3 w ↔ InD0C3Image (sub3 v w) := by
  constructor
  · intro hCharge
    refine ⟨classReductionPotential (sub3 v w), ?_⟩
    grind [d0C3, classReductionPotential, sub3, charge3]
  · rintro ⟨a, ha⟩
    have hZero := d0C3_charge_zero a
    rw [ha] at hZero
    grind [charge3, sub3]

def blockConstantPotential (a : Z3) : Z6 :=
  { c0 := a.c0, c1 := a.c0
    c2 := a.c1, c3 := a.c1
    c4 := a.c2, c5 := a.c2 }

def blockLastRefine (v : Z3) : Z6 :=
  { c0 := 0, c1 := v.c0
    c2 := 0, c3 := v.c1
    c4 := 0, c5 := v.c2 }

theorem block_last_refinement_commutes_with_d0 (a : Z3) :
    d0C6 (blockConstantPotential a) = blockLastRefine (d0C3 a) := by
  grind [d0C6, blockConstantPotential, blockLastRefine, d0C3]

theorem block_last_refinement_preserves_charge (v : Z3) :
    charge6 (blockLastRefine v) = charge3 v := by
  grind [charge6, blockLastRefine, charge3]

theorem refined_beta3_charge_is_three :
    charge6 (blockLastRefine beta3) = 3 := by
  rw [block_last_refinement_preserves_charge, beta3_charge_is_three]

/-- Kimi-triage K401-E3: the block refinement is injective.  Its image is
exactly the even-coordinate-zero subclass of `Z6` (next theorem); it is not
surjective onto `Z6`.  This is a statement about `blockLastRefine` only and
does not give a full `C6` charge classification. -/
theorem block_last_refinement_injective :
    Function.Injective blockLastRefine := by
  intro v w h
  have h1 : v.c0 = w.c0 := congrArg Z6.c1 h
  have h3 : v.c1 = w.c1 := congrArg Z6.c3 h
  have h5 : v.c2 = w.c2 := congrArg Z6.c5 h
  cases v; cases w; simp_all

theorem block_last_refinement_image (u : Z6) :
    (∃ v : Z3, blockLastRefine v = u) ↔
      u.c0 = 0 ∧ u.c2 = 0 ∧ u.c4 = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h2, h4⟩
    refine ⟨⟨u.c1, u.c3, u.c5⟩, ?_⟩
    cases u
    simp_all [blockLastRefine]

theorem block_last_refinement_not_surjective :
    ¬ Function.Surjective blockLastRefine := by
  intro hsurj
  obtain ⟨v, hv⟩ := hsurj ⟨1, 0, 0, 0, 0, 0⟩
  have : (0 : Int) = 1 := congrArg Z6.c0 hv
  exact absurd this (by decide)

def naiveDuplicate (v : Z3) : Z6 :=
  { c0 := v.c0, c1 := v.c0
    c2 := v.c1, c3 := v.c1
    c4 := v.c2, c5 := v.c2 }

theorem naive_duplication_doubles_charge (v : Z3) :
    charge6 (naiveDuplicate v) = 2 * charge3 v := by
  grind [charge6, naiveDuplicate, charge3]

theorem naively_duplicated_beta3_charge_is_six :
    charge6 (naiveDuplicate beta3) = 6 := by
  rw [naive_duplication_doubles_charge, beta3_charge_is_three]
  decide

inductive EvidenceStage where
  | c3ChargeInvariant
  | c3PrimitiveReduction
  | c3IntegralClassReduction
  | c3ToC6IntegralRefinement
  | naiveDuplicationDiagnostic
  | orderThreeQuotient
  | pontryaginCharacter
  | freeZExtension
  | continuumPersistence
  | physicalIdentification
  | alphaHostRelation
deriving DecidableEq, Repr

inductive StageEvidence : EvidenceStage -> Type where
  | c3Charge
      (zero : ∀ a : Z3, charge3 (d0C3 a) = 0)
      (invariant : ∀ v a : Z3, charge3 (add3 v (d0C3 a)) = charge3 v) :
      StageEvidence .c3ChargeInvariant
  | c3Reduction
      (primitive : charge3 primitiveRepresentative = 1)
      (reduction :
        beta3 = add3 (d0C3 reductionPotential) (scale3 3 primitiveRepresentative)) :
      StageEvidence .c3PrimitiveReduction
  | integralClassReduction
      (normalForm : ∀ v : Z3,
        v = add3 (d0C3 (classReductionPotential v))
          (scale3 (charge3 v) primitiveRepresentative))
      (classifies : ∀ v w : Z3,
        charge3 v = charge3 w ↔ InD0C3Image (sub3 v w)) :
      StageEvidence .c3IntegralClassReduction
  | integralRefinement
      (commutes : ∀ a : Z3,
        d0C6 (blockConstantPotential a) = blockLastRefine (d0C3 a))
      (preserves : ∀ v : Z3, charge6 (blockLastRefine v) = charge3 v) :
      StageEvidence .c3ToC6IntegralRefinement
  | duplicationDiagnostic
      (doubles : ∀ v : Z3, charge6 (naiveDuplicate v) = 2 * charge3 v) :
      StageEvidence .naiveDuplicationDiagnostic

def registeredEvidence : (stage : EvidenceStage) -> Option (StageEvidence stage)
  | .c3ChargeInvariant =>
      some (.c3Charge d0C3_charge_zero charge3_invariant_under_repair)
  | .c3PrimitiveReduction =>
      some (.c3Reduction primitive_representative_has_charge_one
        beta3_reduces_to_three_times_primitive)
  | .c3IntegralClassReduction =>
      some (.integralClassReduction integral_class_reduction
        same_charge_iff_difference_in_d0_image)
  | .c3ToC6IntegralRefinement =>
      some (.integralRefinement block_last_refinement_commutes_with_d0
        block_last_refinement_preserves_charge)
  | .naiveDuplicationDiagnostic =>
      some (.duplicationDiagnostic naive_duplication_doubles_charge)
  | .orderThreeQuotient => none
  | .pontryaginCharacter => none
  | .freeZExtension => none
  | .continuumPersistence => none
  | .physicalIdentification => none
  | .alphaHostRelation => none

def evidenceRecorded (stage : EvidenceStage) : Bool :=
  (registeredEvidence stage).isSome

inductive AuthorityEffect where
  | none
  | proposed
  | promoted
deriving DecidableEq, Repr

structure ScopeBoundary where
  c3ChargeInvariantRecorded : Bool
  c3PrimitiveReductionRecorded : Bool
  c3IntegralClassReductionRecorded : Bool
  c3ToC6IntegralRefinementRecorded : Bool
  naiveDuplicationDiagnosticRecorded : Bool
  orderThreeQuotientRecorded : Bool
  pontryaginCharacterRecorded : Bool
  freeZExtensionRecorded : Bool
  continuumPersistenceRecorded : Bool
  physicalIdentificationRecorded : Bool
  alphaHostRelationRecorded : Bool
  leanRealArithmeticWouldViolateAuthority : Bool
  authorityEffect : AuthorityEffect
deriving DecidableEq, Repr

def scopeBoundary : ScopeBoundary :=
  { c3ChargeInvariantRecorded := evidenceRecorded .c3ChargeInvariant
    c3PrimitiveReductionRecorded := evidenceRecorded .c3PrimitiveReduction
    c3IntegralClassReductionRecorded := evidenceRecorded .c3IntegralClassReduction
    c3ToC6IntegralRefinementRecorded := evidenceRecorded .c3ToC6IntegralRefinement
    naiveDuplicationDiagnosticRecorded := evidenceRecorded .naiveDuplicationDiagnostic
    orderThreeQuotientRecorded := evidenceRecorded .orderThreeQuotient
    pontryaginCharacterRecorded := evidenceRecorded .pontryaginCharacter
    freeZExtensionRecorded := evidenceRecorded .freeZExtension
    continuumPersistenceRecorded := evidenceRecorded .continuumPersistence
    physicalIdentificationRecorded := evidenceRecorded .physicalIdentification
    alphaHostRelationRecorded := evidenceRecorded .alphaHostRelation
    leanRealArithmeticWouldViolateAuthority := false
    authorityEffect := .none }

theorem scope_boundary_summarizes_registry :
    scopeBoundary.c3ChargeInvariantRecorded = true ∧
      scopeBoundary.c3PrimitiveReductionRecorded = true ∧
      scopeBoundary.c3IntegralClassReductionRecorded = true ∧
      scopeBoundary.c3ToC6IntegralRefinementRecorded = true ∧
      scopeBoundary.naiveDuplicationDiagnosticRecorded = true ∧
      scopeBoundary.orderThreeQuotientRecorded = false ∧
      scopeBoundary.pontryaginCharacterRecorded = false ∧
      scopeBoundary.freeZExtensionRecorded = false ∧
      scopeBoundary.continuumPersistenceRecorded = false ∧
      scopeBoundary.physicalIdentificationRecorded = false ∧
      scopeBoundary.alphaHostRelationRecorded = false ∧
      scopeBoundary.leanRealArithmeticWouldViolateAuthority = false ∧
      scopeBoundary.authorityEffect = .none := by
  decide

#print axioms d0C3_charge_zero
#print axioms d0C6_charge_zero
#print axioms charge3_invariant_under_repair
#print axioms charge6_invariant_under_repair
#print axioms primitive_representative_has_charge_one
#print axioms beta3_reduces_to_three_times_primitive
#print axioms beta3_charge_is_three
#print axioms integral_class_reduction
#print axioms same_charge_iff_difference_in_d0_image
#print axioms block_last_refinement_commutes_with_d0
#print axioms block_last_refinement_preserves_charge
#print axioms refined_beta3_charge_is_three
#print axioms naive_duplication_doubles_charge
#print axioms naively_duplicated_beta3_charge_is_six
#print axioms scope_boundary_summarizes_registry

end PontryaginResidualDualProgramme.IntegralRefinementC3C6

private def l5aProvenance : String :=
  "Origin: lean4/IntegralRefinementC3C6.lean Claim: d0C3_charge_zero AuthorityEffect: None Scope Fence: this file does not claim unproved continuum physics and does not inherit authority beyond its proved statements Level: L5"
