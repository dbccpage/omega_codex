import Mathlib

namespace PadicSections
namespace G

theorem finrank_ker_pow_succ_le {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (N : W →ₗ[k] W) (j : ℕ) :
    Module.finrank k (LinearMap.ker (N ^ (j + 1))) ≤
      Module.finrank k (LinearMap.ker (N ^ j)) + Module.finrank k (LinearMap.ker N) := by
  set φ := (N ^ j).domRestrict (LinearMap.ker (N ^ (j + 1))) with hφ
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 : LinearMap.range φ ≤ LinearMap.ker N := by
    rintro _ ⟨v, rfl⟩
    have hv : (N * N ^ j) (v : W) = 0 := by rw [← pow_succ']; exact v.2
    rw [LinearMap.mem_ker]
    simpa [hφ] using hv
  have h3 : (LinearMap.ker φ).map (LinearMap.ker (N ^ (j + 1))).subtype ≤ LinearMap.ker (N ^ j) := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' : φ v = 0 := hv
    rw [LinearMap.mem_ker]
    simpa [hφ] using hv'
  have h4 := Submodule.finrank_mono h2
  have h5 := Submodule.finrank_mono h3
  rw [Submodule.finrank_map_subtype_eq] at h5
  omega

theorem finrank_le_mul_finrank_ker_of_pow_eq_zero {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (N : W →ₗ[k] W) (r : ℕ) (hN : N ^ r = 0) :
    Module.finrank k W ≤ r * Module.finrank k (LinearMap.ker N) := by
  have key : ∀ j : ℕ, Module.finrank k (LinearMap.ker (N ^ j)) ≤
      j * Module.finrank k (LinearMap.ker N) := by
    intro j
    induction j with
    | zero =>
      have : LinearMap.ker (N ^ 0) = ⊥ := by rw [pow_zero]; exact LinearMap.ker_id
      rw [this, finrank_bot]; simp
    | succ j ih =>
      have := finrank_ker_pow_succ_le N j
      rw [Nat.succ_mul]; omega
  have := key r
  rw [hN, LinearMap.ker_zero, finrank_top] at this
  exact this

end G
end PadicSections
