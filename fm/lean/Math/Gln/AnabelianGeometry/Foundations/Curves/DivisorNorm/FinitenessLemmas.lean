import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.IntermediateStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.FiniteFieldClosure
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.FiniteOverRationalField

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem VNormA_pull_smul {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F]
    [Algebra k K₁] {z : F →ₐ[k] K₁} {D : HDiv k F} {D' : HDiv k K₁} (h : IsDivisorPullback z D D')
    (q : ℤ) : IsDivisorPullback z (q • D) (q • D') := by
  intro P T hT
  obtain ⟨h1, h2⟩ := h P T hT
  refine ⟨fun V t hV ht => ?_, fun hn => ?_⟩
  · simp only [Finsupp.smul_apply, smul_eq_mul]
    rw [mul_comm, zpow_mul, h1 V t hV ht, ← zpow_mul, mul_comm]
  · simp [h2 hn]

theorem VNormA_finrank_pos {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F]
    [Algebra k K₁] (hF : IsFunField k F) (hK : IsFunField k K₁) (y : F →ₐ[k] K₁) :
    0 < Module.finrank y.fieldRange K₁ := by
  obtain ⟨-, ⟨t, ht, -⟩, -⟩ := hF
  have hyt : Transcendental k (y t) := fun h =>
    ht ((isAlgebraic_algHom_iff y y.toRingHom.injective).1 h)
  have := PadicSections.Y.Fin_fd hK hyt
  have hle : IntermediateField.adjoin k ({y t} : Set K₁) ≤ y.fieldRange :=
    IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 (AlgHom.mem_fieldRange.2 ⟨t, rfl⟩))
  let _ := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (IntermediateField.adjoin k ({y t} : Set K₁)) y.fieldRange K₁ :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional y.fieldRange K₁ :=
    FiniteDimensional.right (IntermediateField.adjoin k ({y t} : Set K₁)) y.fieldRange K₁
  exact Module.finrank_pos


end G
end PadicSections

end
