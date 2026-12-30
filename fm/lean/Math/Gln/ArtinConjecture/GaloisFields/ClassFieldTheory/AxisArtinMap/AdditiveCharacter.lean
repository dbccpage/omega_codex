import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.PrimesInTowers
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.LocalArtinImage
open DworkFamily.St (Qb Zb AbsGaloisRat Gal Fld DecompositionGroupAt Ind Ql)
open ArtinGalois.Fam
open ArtinGalois.Data (LieOverSamePlace)

theorem smul_coe (τ : AbsGaloisRat) (z : Zb) : ((τ • z : Zb) : Qb) = τ (z : Qb) := rfl

theorem mem_smul_iff (τ : AbsGaloisRat) (P : Ideal Zb) (z : Zb) : z ∈ τ • P ↔ τ⁻¹ • z ∈ P :=
  Ideal.mem_pointwise_smul_iff_inv_smul_mem

theorem natCast_mem_under (k : Fld) (P : Ideal Zb) (n : ℕ) : (n : 𝓞 k) ∈ P.under (𝓞 k) ↔ (n : Zb) ∈ P := by
  show algebraMap (𝓞 k) Zb (n : 𝓞 k) ∈ P ↔ _
  rw [map_natCast]

theorem gal_iff (k : Fld) (g : AbsGaloisRat) : g ∈ Gal k ↔ ∀ x ∈ k, g x = x := by
  show g ∈ k.fixingSubgroup ↔ _
  rw [IntermediateField.mem_fixingSubgroup_iff]

section F0facts
variable {B : Base} {D : Datum B} (A : F0 D)

theorem field_le_largerField₂ : A.M ≤ A.Mt := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup A.M, ← InfiniteGalois.fixedField_fixingSubgroup A.Mt]
  apply IntermediateField.fixedField_le
  intro g hg
  have := (A.hMt g).1 hg
  exact (A.hM g).2 ⟨this.1, this.2.1⟩

theorem kF_le_K : D.kF ≤ D.K := sup_le D.hEK D.hFK

theorem F_le_kF : D.F ≤ D.kF := le_sup_right

theorem E_le_kF : B.E ≤ D.kF := le_sup_left

theorem gal_le_H : Gal (D.K ⊔ A.Mt) ≤ Gal (D.kF ⊔ A.M) :=
  IntermediateField.fixingSubgroup_antitone (sup_le_sup kF_le_K (field_le_largerField₂ A))

theorem spl_H (P : Ideal Zb) (hP : ArtinGalois.Data.Over B.p P) : DecompositionGroupAt P ⊓ Gal D.F ≤ Gal (D.kF ⊔ A.M) :=
  (A.spl P hP).trans (gal_le_H A)

theorem H_le_F : Gal (D.kF ⊔ A.M) ≤ Gal D.F :=
  IntermediateField.fixingSubgroup_antitone (F_le_kF.trans le_sup_left)

instance fd_kF : FiniteDimensional ℚ D.kF := by
  unfold Datum.kF; infer_instance

instance fd_Mt : FiniteDimensional ℚ A.Mt := A.finiteDimensional_Mt

theorem finiteDimensional_kF_sup : FiniteDimensional ℚ (↥(D.kF ⊔ A.M : Fld)) := by
  have : FiniteDimensional ℚ A.M := FiniteDimensional.of_injective
    (IntermediateField.inclusion (field_le_largerField₂ A)).toLinearMap (RingHom.injective _)
  infer_instance

theorem a_mul {x y : AbsGaloisRat} (hx : x ∈ Gal (D.kF ⊔ A.M)) (hy : y ∈ Gal (D.kF ⊔ A.M)) :
    A.a (x * y) = A.a x + A.a y := A.isW.hom x hx y hy

theorem a_one : A.a 1 = 0 := by
  have := a_mul A (one_mem _) (one_mem _)
  simpa using this

theorem a_inv {x : AbsGaloisRat} (hx : x ∈ Gal (D.kF ⊔ A.M)) : A.a x⁻¹ = -A.a x := by
  have := a_mul A (inv_mem hx) hx
  rw [inv_mul_cancel, a_one] at this
  exact eq_neg_of_add_eq_zero_left this.symm

end F0facts
end ArtinGaloisProofs.LocalArtinImage
