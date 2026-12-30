import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
open NumberField IsDedekindDomain
open scoped Pointwise

theorem fr_stab {A B : Type*} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Algebra A B]
    [Module.Finite A B] [Module.Flat A B] {Γ : Type*} [Group Γ] [Finite Γ]
    [MulSemiringAction Γ B] [IsGaloisGroup Γ A B] (p : Ideal A) [p.IsPrime] (P : Ideal B)
    [P.IsPrime] [P.LiesOver p] [PerfectField p.ResidueField] (he : P.ramificationIdx A = 1) :
    Nat.card (MulAction.stabilizer Γ P) = P.inertiaDeg A := by
  rw [Ideal.card_stabilizer_eq_card_inertia_mul_finrank p P,
    Ideal.card_inertia_eq_ramificationIdxIn p P, Ideal.ramificationIdxIn_eq_ramificationIdx p P Γ,
    he, one_mul]

theorem fr_card_sub {Γ : Type*} [Group Γ] [Finite Γ] (D H : Subgroup Γ) :
    Nat.card (D.subgroupOf H) = Nat.card D ↔ D ≤ H := by
  have h1 : Nat.card (D.subgroupOf H) = Nat.card (D ⊓ H : Subgroup Γ) := by
    rw [← Subgroup.subgroupOf_map_subtype, Subgroup.card_map_of_injective H.subtype_injective]
  rw [h1]
  constructor
  · intro h
    have := Subgroup.eq_of_le_of_card_ge (inf_le_left : D ⊓ H ≤ D) h.ge
    exact inf_eq_left.mp this
  · intro h
    rw [inf_eq_left.mpr h]

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
  [IsGalois L L']

instance fr_galG : IsGaloisGroup (L' ≃ₐ[L] L') (𝓞 L) (𝓞 L') :=
  IsGaloisGroup.of_isFractionRing (L' ≃ₐ[L] L') (𝓞 L) (𝓞 L') L L'

instance fr_galH (H : Subgroup (L' ≃ₐ[L] L')) :
    IsGaloisGroup H (𝓞 (FixedPoints.intermediateField H : IntermediateField L L')) (𝓞 L') :=
  IsGaloisGroup.of_isFractionRing H _ (𝓞 L')
    (FixedPoints.intermediateField H : IntermediateField L L') L'

theorem stabilizer_ideal_subgroup_eq_subgroupOf (H : Subgroup (L' ≃ₐ[L] L')) (Q : Ideal (𝓞 L')) :
    MulAction.stabilizer H Q = (MulAction.stabilizer (L' ≃ₐ[L] L') Q).subgroupOf H := by
  ext h
  simp [Subgroup.mem_subgroupOf]
  rfl

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
