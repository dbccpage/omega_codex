import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.SubfieldAction

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace EigenvectorSumNonzero

variable {K k : Type} [Field K] [Field k] [Algebra K k]

open RestrictedSubfieldAction

theorem exists_sum_ne {Z : Type} [Field Z] [Algebra k Z] (H : Subgroup (Z ≃ₐ[k] Z)) [Fintype H]
    (c : H → k) (hc : ∀ σ, c σ ≠ 0) : ∃ w : Z, ∑ σ : H, algebraMap k Z (c σ) * (σ : Z ≃ₐ[k] Z) w ≠ 0 := by
  have hli := (linearIndependent_toLinearMap k Z Z).comp (fun σ : H => ((σ : Z ≃ₐ[k] Z) : Z →ₐ[k] Z))
    (fun a b h => Subtype.ext (AlgEquiv.coe_toAlgHom_injective h))
  by_contra hall
  push Not at hall
  have h0 : ∑ σ : H, algebraMap k Z (c σ) • ((σ : Z ≃ₐ[k] Z) : Z →ₐ[k] Z).toLinearMap = 0 := by
    ext w
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul, LinearMap.zero_apply, AlgEquiv.coe_algHom]
    exact hall w
  have h1 := (Fintype.linearIndependent_iff.1 hli) (fun σ => algebraMap k Z (c σ)) h0
  obtain ⟨σ₀⟩ : Nonempty H := ⟨1⟩
  exact hc σ₀ ((map_eq_zero_iff _ (algebraMap k Z).injective).1 (h1 σ₀))

end EigenvectorSumNonzero

end PadicSections.G.Mv

