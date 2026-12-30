import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.LinearDisjointness
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.ModelIsomorphism

noncomputable section

namespace PadicSections
namespace G
namespace ModelTensorInjectivity

open scoped TensorProduct

theorem isLinearlyDisjointModel_of_model {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
    [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
    [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F] (hM : UltralimitFunctionField.IsModel k1 KK F1 F) :
    IsLinearlyDisjointModel k1 KK F1 F := by
  classical
  let b := Module.Basis.ofVectorSpace k1 KK
  let B := Algebra.TensorProduct.basis F1 b
  have hli := linearIndependent_algebraMap_constants hM _ b b.linearIndependent
  have hlin : ∀ (a : F1) (x : F1 ⊗[k1] KK),
      modelTensorMap k1 KK F1 F (a • x) = algebraMap F1 F a * modelTensorMap k1 KK F1 F x := by
    intro a x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a' c =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, modelTensorMap_tmul, modelTensorMap_tmul, map_mul, mul_assoc]
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, mul_add]
  let g : F1 ⊗[k1] KK →ₗ[F1] F :=
    { toFun := modelTensorMap k1 KK F1 F
      map_add' := map_add _
      map_smul' := fun a x => by rw [hlin, Algebra.smul_def]; rfl }
  refine (injective_iff_map_eq_zero (modelTensorMap k1 KK F1 F)).2 fun x h => ?_
  have hx : Finsupp.linearCombination F1 (fun j => algebraMap KK F (b j)) (B.repr x) = 0 := by
    have h' : g x = 0 := h
    rw [← B.linearCombination_repr x, Finsupp.apply_linearCombination] at h'
    convert h' using 2
    congr 1
    funext j
    simp [g, B, Algebra.TensorProduct.basis_apply, modelTensorMap_tmul]
  have h0 := linearIndependent_iff.1 hli _ hx
  rw [← B.linearCombination_repr x, h0, map_zero]

end ModelTensorInjectivity
end G
end PadicSections
