import Mathlib

namespace PadicSections
namespace G
open TensorProduct

theorem eq_zero_of_sum_tmul_eq_zero {k N M : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup M]
    [Module k M] {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → M) (hv : LinearIndependent k v)
    (s : ι → N) (h : ∑ r, s r ⊗ₜ[k] v r = 0) (r : ι) : s r = 0 := by
  set b := Module.Basis.span hv
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (K := k) (V' := k) (b.coord r)
  have hv' : ∀ i, φ (v i) = if i = r then 1 else 0 := by
    intro i
    have h1 : φ (v i) = b.coord r (b i) := by
      rw [Module.Basis.span_apply]
      exact LinearMap.congr_fun hφ ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
    rw [h1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have h2 := congrArg (fun x => TensorProduct.rid k N (LinearMap.lTensor N φ x)) h
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero, hv'] at h2
  simpa using h2

end G
end PadicSections
