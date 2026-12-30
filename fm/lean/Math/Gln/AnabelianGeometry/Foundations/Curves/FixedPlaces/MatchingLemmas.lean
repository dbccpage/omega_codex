import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.HurwitzStatements
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension

noncomputable section

namespace PadicSections
namespace G

open IntermediateField

theorem mem_zpowers_of_fixes_fixedField {F E : Type} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (σ τ : E ≃ₐ[F] E)
    (h : ∀ x ∈ fixedField (Subgroup.zpowers σ), τ x = x) : τ ∈ Subgroup.zpowers σ := by
  rw [← fixingSubgroup_fixedField (Subgroup.zpowers σ)]
  exact (mem_fixingSubgroup_iff _ _).2 h

theorem algEquiv_fixedField_zpowers_comm {F E : Type} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (σ : E ≃ₐ[F] E)
    (a b : E ≃ₐ[fixedField (Subgroup.zpowers σ)] E) : a * b = b * a := by
  have key : ∀ c : fixingSubgroup (fixedField (Subgroup.zpowers σ)), ∃ k : ℤ, σ ^ k = (c : E ≃ₐ[F] E) :=
    fun c => Subgroup.mem_zpowers_iff.1
      (mem_zpowers_of_fixes_fixedField σ c (fun x hx => (mem_fixingSubgroup_iff _ _).1 c.2 x hx))
  obtain ⟨i, hi⟩ := key ((fixingSubgroupEquiv (fixedField (Subgroup.zpowers σ))).symm a)
  obtain ⟨j, hj⟩ := key ((fixingSubgroupEquiv (fixedField (Subgroup.zpowers σ))).symm b)
  have hc : (fixingSubgroupEquiv (fixedField (Subgroup.zpowers σ))).symm a * (fixingSubgroupEquiv (fixedField (Subgroup.zpowers σ))).symm b =
      (fixingSubgroupEquiv (fixedField (Subgroup.zpowers σ))).symm b * (fixingSubgroupEquiv (fixedField (Subgroup.zpowers σ))).symm a := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, ← hi, ← hj, ← zpow_add, add_comm]
  have := congrArg (fixingSubgroupEquiv (fixedField (Subgroup.zpowers σ))) hc
  simpa using this

theorem isGalois_fixedField_zpowers_pow {F E : Type} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (σ : E ≃ₐ[F] E) (l : ℕ) :
    letI : Algebra (fixedField (Subgroup.zpowers σ)) (fixedField (Subgroup.zpowers (σ ^ l))) :=
      (IntermediateField.inclusion (fixedField_zpowers_le_fixedField_zpowers_pow σ l)).toRingHom.toAlgebra
    IsGalois (fixedField (Subgroup.zpowers σ)) (fixedField (Subgroup.zpowers (σ ^ l))) := by
  set M := fixedField (Subgroup.zpowers σ)
  set M' := fixedField (Subgroup.zpowers (σ ^ l))
  have hle : M ≤ M' := fixedField_zpowers_le_fixedField_zpowers_pow σ l
  have : IsGalois M E := IsGalois.tower_top_of_isGalois F M E
  set N : IntermediateField M E := extendScalars hle
  have hn : (fixingSubgroup N).Normal :=
    ⟨fun n hn g => by rw [algEquiv_fixedField_zpowers_comm σ g n, mul_inv_cancel_right]; exact hn⟩
  have h1 : IsGalois M (fixedField (fixingSubgroup N)) := IsGalois.of_fixedField_normal_subgroup _
  have h2 : IsGalois M N := by rwa [IsGalois.fixedField_fixingSubgroup] at h1
  let _ : Algebra M M' := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let e : N ≃ₐ[M] M' :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact IsGalois.of_algEquiv e

theorem isFunField_fixedField {K F E : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [Field E] [Algebra F E] [FiniteDimensional F E] (H : Subgroup (E ≃ₐ[F] E)) (hF : B.IsFunField K F) :
    letI : Algebra K (fixedField H) := ((algebraMap F (fixedField H)).comp (algebraMap K F)).toAlgebra
    B.IsFunField K (fixedField H) := by
  let _ : Algebra K (fixedField H) := ((algebraMap F (fixedField H)).comp (algebraMap K F)).toAlgebra
  have : IsScalarTower K F (fixedField H) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact isFunField_of_finiteDimensional₅ hF

end G
end PadicSections
