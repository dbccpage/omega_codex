import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions.HasseWeil

theorem exists_entire_prod {α : Type} {r : ℕ} {c : ℝ} (a : Fin r → α → ℂ → ℂ) (γ : Fin r → ℂ → ℂ)
    (h : ∀ i, ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ ∀ s : ℂ, c < s.re →
      ∃ z, HasProd (fun v => a i v s) z ∧ Λ s = γ i s * z) :
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ ∀ s : ℂ, c < s.re →
      ∃ z, HasProd (fun v => ∏ i, a i v s) z ∧ Λ s = (∏ i, γ i s) * z := by
  choose Λ hΛ h using h
  refine ⟨fun s => ∏ i, Λ i s, by fun_prop, fun s hs => ?_⟩
  choose z hz heq using fun i => h i s hs
  exact ⟨∏ i, z i, hasProd_prod fun i _ => hz i,
    (Finset.prod_congr rfl fun i _ => heq i).trans Finset.prod_mul_distrib⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions.HasseWeil
