import Mathlib

noncomputable section

namespace PadicSections
namespace G

open TensorProduct

section
variable {k Om L F : Type} [Field k] [Field Om] [Algebra k Om] [Field L] [Algebra k L] [Field F]
  [Algebra Om F] [Algebra L F] [Algebra k F] [IsScalarTower k Om F] [IsScalarTower k L F]

def TensorMulMap (R : Subalgebra k Om) : R ⊗[k] L →ₐ[k] F :=
  Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom k Om F).comp R.val)
    (IsScalarTower.toAlgHom k L F)

def TensorSpecialisation {R : Subalgebra k Om} (φ : R →ₐ[k] k) : R ⊗[k] L →ₐ[k] L :=
  (Algebra.TensorProduct.lid k L).toAlgHom.comp (Algebra.TensorProduct.map φ (AlgHom.id k L))

theorem tensorMulMap_tmul (R : Subalgebra k Om) (r : R) (a : L) :
    TensorMulMap (F := F) R (r ⊗ₜ a) = algebraMap Om F r * algebraMap L F a := by
  simp [TensorMulMap]

theorem tensorSpecialisation_tmul {R : Subalgebra k Om} (φ : R →ₐ[k] k) (r : R) (a : L) :
    TensorSpecialisation φ (r ⊗ₜ a) = φ r • a := by
  simp [TensorSpecialisation]

abbrev TensorBaseChangeBasis (R : Subalgebra k Om) :
    Module.Basis (Module.Basis.ofVectorSpaceIndex k L) R (R ⊗[k] L) :=
  Algebra.TensorProduct.basis R (Module.Basis.ofVectorSpace k L)

theorem eq_sum_tensorBaseChangeBasis_repr_tmul (R : Subalgebra k Om) (t : R ⊗[k] L) :
    t = ∑ i ∈ ((TensorBaseChangeBasis R).repr t).support,
      ((TensorBaseChangeBasis R).repr t i) ⊗ₜ (Module.Basis.ofVectorSpace k L i) := by
  conv_lhs => rw [← (TensorBaseChangeBasis R).linearCombination_repr t]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem tensorMulMap_expand (R : Subalgebra k Om) (t : R ⊗[k] L) :
    TensorMulMap (F := F) R t = ∑ i ∈ ((TensorBaseChangeBasis R).repr t).support,
      ((TensorBaseChangeBasis R).repr t i : Om) • algebraMap L F (Module.Basis.ofVectorSpace k L i) := by
  conv_lhs => rw [eq_sum_tensorBaseChangeBasis_repr_tmul R t]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tensorMulMap_tmul, Algebra.smul_def]

theorem tensorSpecialisation_expand {R : Subalgebra k Om} (φ : R →ₐ[k] k) (t : R ⊗[k] L) :
    TensorSpecialisation φ t = ∑ i ∈ ((TensorBaseChangeBasis R).repr t).support,
      φ ((TensorBaseChangeBasis R).repr t i) • (Module.Basis.ofVectorSpace k L i) := by
  conv_lhs => rw [eq_sum_tensorBaseChangeBasis_repr_tmul R t]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tensorSpecialisation_tmul]

theorem tensorMulMap_injective (R : Subalgebra k Om)
    (hli : ∀ (ι : Type) (b : ι → L), LinearIndependent k b →
      LinearIndependent Om (fun i => algebraMap L F (b i))) :
    Function.Injective (TensorMulMap (L := L) (F := F) R) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro t ht
  rw [tensorMulMap_expand] at ht
  have hv := hli _ _ (Module.Basis.ofVectorSpace k L).linearIndependent
  have h0 := (linearIndependent_iff'.1 hv) _ (fun i => ((TensorBaseChangeBasis R).repr t i : Om)) ht
  have hr : (TensorBaseChangeBasis R).repr t = 0 := by
    refine Finsupp.ext fun i => ?_
    by_cases hi : i ∈ ((TensorBaseChangeBasis R).repr t).support
    · have := h0 i hi
      rw [Finsupp.coe_zero, Pi.zero_apply]
      exact Subtype.ext this
    · exact Finsupp.notMem_support_iff.1 hi
  exact (TensorBaseChangeBasis R).repr.map_eq_zero_iff.1 hr

end

end G
end PadicSections
