import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace DualBaseChangeCongruence

open TensorProduct

variable {O : Type} [CommRing O] {R : Type} [AddCommGroup R] [Module O R]

theorem tmul_eq_zero_of_mem_span_smul_top (r : O) (a : O ⧸ Ideal.span {r}) {y : Module.Dual O R}
    (hy : y ∈ (Ideal.span {r}) • (⊤ : Submodule O (Module.Dual O R))) : a ⊗ₜ[O] y = 0 := by
  refine Submodule.smul_induction_on hy (fun i hi n _ => ?_) (fun x y hx hy => ?_)
  · rw [← TensorProduct.smul_tmul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      (Ideal.Quotient.eq_zero_iff_mem).mpr hi, zero_mul, TensorProduct.zero_tmul]
  · rw [TensorProduct.tmul_add, hx, hy, add_zero]

theorem dual_apply_mem_span_of_mem_smul_top (r : O) (f : Module.Dual O R) {v : R}
    (hv : v ∈ (Ideal.span {r}) • (⊤ : Submodule O R)) : f v ∈ Ideal.span {r} := by
  refine Submodule.smul_induction_on hv (fun i hi n _ => ?_) (fun x y hx hy => ?_)
  · rw [map_smul, smul_eq_mul]; exact Ideal.mul_mem_right _ _ hi
  · rw [map_add]; exact add_mem hx hy

theorem dualMap_baseChange_comm (K : Type) [CommRing K] [Algebra O K] (Φ : R ≃ₗ[O] R)
    (a b : R →ₗ[O] R) (h : ∀ v, Φ (a v) = b (Φ v)) :
    (Φ.symm : R →ₗ[O] R).dualMap.baseChange K * a.dualMap.baseChange K =
      b.dualMap.baseChange K * (Φ.symm : R →ₗ[O] R).dualMap.baseChange K := by
  have key : ∀ v, a (Φ.symm v) = Φ.symm (b v) := fun v => by
    conv_rhs => rw [← Φ.apply_symm_apply v, ← h, Φ.symm_apply_apply]
  have : (Φ.symm : R →ₗ[O] R).dualMap * a.dualMap = b.dualMap * (Φ.symm : R →ₗ[O] R).dualMap := by
    ext f v
    simp [key]
  rw [← LinearMap.baseChange_mul, this, LinearMap.baseChange_mul]

variable [Module.Free O R] [Module.Finite O R]

theorem dual_comp_mem_span_smul_top (r : O) (f : Module.Dual O R) (D : R →ₗ[O] R)
    (hD : ∀ v, D v ∈ (Ideal.span {r}) • (⊤ : Submodule O R)) :
    f ∘ₗ D ∈ (Ideal.span {r}) • (⊤ : Submodule O (Module.Dual O R)) := by
  classical
  let b := Module.Free.chooseBasis O R
  rw [← b.sum_dual_apply_smul_coord (f ∘ₗ D)]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem_smul (dual_apply_mem_span_of_mem_smul_top r f (hD (b i))) Submodule.mem_top

theorem dualMap_baseChange_eq_one (r : O) (φ : R →ₗ[O] R)
    (hφ : ∀ v, φ v - v ∈ (Ideal.span {r}) • (⊤ : Submodule O R)) :
    φ.dualMap.baseChange (O ⧸ Ideal.span {r}) = 1 := by
  have h0 : (φ.dualMap - 1).baseChange (O ⧸ Ideal.span {r}) = 0 := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a f =>
      rw [LinearMap.baseChange_tmul, LinearMap.zero_apply]
      apply tmul_eq_zero_of_mem_span_smul_top
      have : (φ.dualMap - 1) f = f ∘ₗ (φ - LinearMap.id) := by
        ext v; simp
      rw [this]
      exact dual_comp_mem_span_smul_top r f _ (fun v => by simpa using hφ v)
    | add x y hx hy => rw [map_add, hx, hy]; simp
  rw [LinearMap.baseChange_sub, sub_eq_zero, LinearMap.baseChange_one] at h0
  exact h0

theorem trace_baseChange_dual (K : Type) [CommRing K] [Algebra O K] (f : Module.Dual O R →ₗ[O] Module.Dual O R) :
    LinearMap.trace K _ (f.baseChange K) = algebraMap O K (LinearMap.trace O _ f) :=
  LinearMap.trace_baseChange f K

end DualBaseChangeCongruence
end G
end PadicSections
