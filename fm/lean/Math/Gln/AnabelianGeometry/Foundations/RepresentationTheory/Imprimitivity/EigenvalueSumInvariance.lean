import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Imprimitivity.EigenvalueSum

namespace PadicSections
namespace G

open Polynomial Module

variable {k : Type} [Field k] {M : Type} [AddCommGroup M] [Module k M]

theorem weightedEigenvalueCount_eq_zero_of_twisted_commute [FiniteDimensional k M] (N : ℕ) (hN : 0 < N) (t : k → ℂ)
    (ht : ∀ x y : k, x ^ N = 1 → y ^ N = 1 → t (x * y) = t x * t y)
    (f S : Module.End k M) (hS : Function.Injective S) (Y : Submodule k M)
    (hSY : ∀ v ∈ Y, S v ∈ Y) (ζ : k) (hζN : ζ ^ N = 1) (htζ : t ζ ≠ 1)
    (hc : ∀ v ∈ Y, S (f v) = ζ • f (S v)) :
    WeightedEigenvalueCount N t Y f = 0 := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne'] at hζN
    exact zero_ne_one hζN
  set d : k → ℕ := fun μ => finrank k ↥(f.eigenspace μ ⊓ Y) with hd
  have hle : ∀ μ, d μ ≤ d (ζ⁻¹ * μ) := by
    intro μ
    have hmap : (f.eigenspace μ ⊓ Y).map S ≤ f.eigenspace (ζ⁻¹ * μ) ⊓ Y := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨huE, huY⟩ := Submodule.mem_inf.mp hu
      have hfu := Module.End.mem_eigenspace_iff.mp huE
      refine Submodule.mem_inf.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, hSY u huY⟩
      have h1 := hc u huY
      rw [hfu, map_smul] at h1
      have h2 : f (S u) = ζ⁻¹ • (μ • S u) := by
        rw [h1, inv_smul_smul₀ hζ0]
      rw [h2, smul_smul]
    have heq := (Submodule.equivMapOfInjective S hS (f.eigenspace μ ⊓ Y)).finrank_eq
    simp only [hd]
    rw [heq]
    exact Submodule.finrank_mono hmap
  have hmemR : ∀ a : k, ∀ μ ∈ RootsOfUnityFinset N, a ^ N = 1 → a * μ ∈ RootsOfUnityFinset N := by
    intro a μ hμ ha
    rw [mem_rootsOfUnityFinset_iff hN] at hμ ⊢
    rw [mul_pow, ha, hμ, one_mul]
  have hζi : ζ⁻¹ ^ N = 1 := by rw [inv_pow, hζN, inv_one]
  have hsum : ∑ μ ∈ RootsOfUnityFinset N, d μ = ∑ μ ∈ RootsOfUnityFinset N, d (ζ⁻¹ * μ) := by
    apply Finset.sum_nbij' (fun μ => ζ * μ) (fun μ => ζ⁻¹ * μ)
    · intro μ hμ; exact hmemR ζ μ hμ hζN
    · intro μ hμ; exact hmemR ζ⁻¹ μ hμ hζi
    · intro μ _; simp [inv_mul_cancel_left₀ hζ0]
    · intro μ _; simp [mul_inv_cancel_left₀ hζ0]
    · intro μ _; simp [inv_mul_cancel_left₀ hζ0]
  have hpt : ∀ μ ∈ RootsOfUnityFinset N, d μ = d (ζ⁻¹ * μ) :=
    (Finset.sum_eq_sum_iff_of_le (fun μ _ => hle μ)).mp hsum
  have hP : WeightedEigenvalueCount N t Y f = t ζ * WeightedEigenvalueCount N t Y f := by
    unfold WeightedEigenvalueCount
    rw [Finset.mul_sum]
    apply Finset.sum_nbij' (fun μ => ζ⁻¹ * μ) (fun μ => ζ * μ)
    · intro μ hμ; exact hmemR ζ⁻¹ μ hμ hζi
    · intro μ hμ; exact hmemR ζ μ hμ hζN
    · intro μ _; simp [mul_inv_cancel_left₀ hζ0]
    · intro μ _; simp [inv_mul_cancel_left₀ hζ0]
    · intro μ hμ
      have hμ' := (mem_rootsOfUnityFinset_iff hN μ).mp hμ
      have hx : (ζ⁻¹ * μ) ^ N = 1 := by rw [mul_pow, hζi, hμ', one_mul]
      have htm : t μ = t ζ * t (ζ⁻¹ * μ) := by
        rw [← ht ζ (ζ⁻¹ * μ) hζN hx, mul_inv_cancel_left₀ hζ0]
      have := hpt μ hμ
      simp only [hd] at this
      rw [this, htm]
      ring
  have h1 : (1 - t ζ) * WeightedEigenvalueCount N t Y f = 0 := by
    rw [sub_mul, one_mul, ← hP, sub_self]
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd (sub_eq_zero.mp h).symm htζ
  · exact h

theorem weightedEigenvalueCount_map_equiv [FiniteDimensional k M] (N : ℕ) (t : k → ℂ) (e : M ≃ₗ[k] M)
    (f f' : Module.End k M) (he : ∀ v, f' (e v) = e (f v)) (Y : Submodule k M) :
    WeightedEigenvalueCount N t (Y.map (e : M →ₗ[k] M)) f' = WeightedEigenvalueCount N t Y f := by
  unfold WeightedEigenvalueCount
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  have hE : f'.eigenspace μ = (f.eigenspace μ).map (e : M →ₗ[k] M) := by
    ext x
    rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, Module.End.mem_eigenspace_iff,
      Module.End.mem_eigenspace_iff]
    have hx : f' x = e (f (e.symm x)) := by
      conv_lhs => rw [← e.apply_symm_apply x]
      exact he _
    rw [hx]
    constructor
    · intro h
      calc f (e.symm x) = e.symm (e (f (e.symm x))) := (e.symm_apply_apply _).symm
        _ = e.symm (μ • x) := by rw [h]
        _ = μ • e.symm x := map_smul _ _ _
    · intro h
      have h' : f (e.symm x) = μ • e.symm x := h
      rw [h', map_smul, e.apply_symm_apply]
  rw [hE, ← Submodule.map_inf _ e.injective, LinearEquiv.finrank_map_eq]

theorem weightedEigenvalueCount_top_restrict [FiniteDimensional k M] (N : ℕ) (t : k → ℂ) (f : Module.End k M)
    (W : Submodule k M) (h : ∀ x ∈ W, f x ∈ W) :
    WeightedEigenvalueCount N t ⊤ (f.restrict h) = WeightedEigenvalueCount N t W f := by
  unfold WeightedEigenvalueCount
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  congr 2
  rw [inf_top_eq]
  have hE : Module.End.eigenspace (f.restrict h) μ = Submodule.comap W.subtype (f.eigenspace μ) := by
    ext x
    rw [Submodule.mem_comap, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff,
      Subtype.ext_iff, LinearMap.restrict_apply]
    rfl
  rw [hE]
  have h1 := (Submodule.equivMapOfInjective W.subtype W.injective_subtype
    (Submodule.comap W.subtype (f.eigenspace μ))).finrank_eq
  rw [h1, Submodule.map_comap_subtype, inf_comm]

end G
end PadicSections
