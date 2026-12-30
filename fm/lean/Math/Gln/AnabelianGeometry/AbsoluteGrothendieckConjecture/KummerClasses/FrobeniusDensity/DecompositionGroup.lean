import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.FrobeniusDensity.GaloisStabilizers
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
open NumberField IsDedekindDomain
open scoped Pointwise

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
  [IsGalois L L']

theorem fr_core (H : Subgroup (L' ≃ₐ[L] L')) (q : Ideal (𝓞 L)) [q.IsPrime] (Q : Ideal (𝓞 L'))
    [Q.IsPrime] [Q.LiesOver q] (he : Q.ramificationIdx (𝓞 L) = 1) :
    (Q.under (𝓞 (FixedPoints.intermediateField H : IntermediateField L L'))).ramificationIdx
      (𝓞 L) = 1 ∧
    ((Q.under (𝓞 (FixedPoints.intermediateField H : IntermediateField L L'))).inertiaDeg
      (𝓞 L) = 1 ↔ MulAction.stabilizer (L' ≃ₐ[L] L') Q ≤ H) ∧
    Nat.card (MulAction.stabilizer (L' ≃ₐ[L] L') Q) = Q.inertiaDeg (𝓞 L) := by
  set F := (FixedPoints.intermediateField H : IntermediateField L L')
  have hQw : Q.LiesOver (Q.under (𝓞 F)) := ⟨rfl⟩
  have ht := Ideal.ramificationIdx_tower (R := 𝓞 L) (Q.under (𝓞 F)) Q
  rw [he] at ht
  have e1 : (Q.under (𝓞 F)).ramificationIdx (𝓞 L) = 1 := Nat.eq_one_of_mul_eq_one_right ht.symm
  have e2 : Q.ramificationIdx (𝓞 F) = 1 := Nat.eq_one_of_mul_eq_one_left ht.symm
  have sG := fr_stab (Γ := L' ≃ₐ[L] L') q Q he
  have sH := fr_stab (Γ := H) (Q.under (𝓞 F)) Q e2
  replace sH : Nat.card ((MulAction.stabilizer (L' ≃ₐ[L] L') Q).subgroupOf H) =
      Q.inertiaDeg (𝓞 F) := by
    exact (congrArg (fun K : Subgroup H => Nat.card K) (stabilizer_ideal_subgroup_eq_subgroupOf H Q)).symm.trans sH
  have ti := Ideal.inertiaDeg_tower (R := 𝓞 L) (Q.under (𝓞 F)) Q
  refine ⟨e1, ?_, sG⟩
  rw [← fr_card_sub, sH, sG, ti]
  have hpos : 0 < Q.inertiaDeg (𝓞 F) := by rw [← sH]; exact Nat.card_pos
  constructor
  · intro h
    rw [h, one_mul]
  · intro h
    exact Nat.eq_of_mul_eq_mul_right hpos (by rw [one_mul]; exact h.symm)

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
