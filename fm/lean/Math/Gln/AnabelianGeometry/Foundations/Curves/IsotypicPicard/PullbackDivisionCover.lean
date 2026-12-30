import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.CartierInjectiveEigenforms

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section A

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem und_eq_of_comap_eq {C₀ Cm : Cv k Ω} (j : C₀.F →ₐ[Ω] Cm.F) {W : Cm.CurvePlace₂} {V : C₀.CurvePlace₂}
    (hWV : W.1.comap j.toRingHom = V.1) : und j W = V := by
  have h : ∃ V' : C₀.CurvePlace₂, V'.1 = W.1.comap (j : C₀.F →+* Cm.F) := ⟨V, hWV.symm⟩
  unfold und
  rw [dif_pos h]
  apply Subtype.ext
  rw [Classical.choose_spec h]
  exact hWV

theorem pullback_of_isDivOf_cover {C₀ Cm : Cv k Ω} (j : C₀.F →ₐ[Ω] Cm.F) {G : Type} [Group G]
    (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F)) (hCov : Cov C₀ Cm j ρ) {g : C₀.F} (hg : g ≠ 0) {X : C₀.Dv}
    {Y : Cm.Dv} (hX : B.IsDivOf Ω C₀.F g X) (hY : B.IsDivOf Ω Cm.F (j g) Y) : ZarhinThetaJacobians.IsDivisorPullback₂ j X Y := by
  intro W V t u hWV ht hu
  have hjt : B.IsUnif W (j t) := hCov.2.1 W t (by rw [und_eq_of_comap_eq j hWV]; exact ht)
  have hvu : W.1.valuation (j t) = W.1.valuation u := valuation_eq_of_isUnif₁₁ hjt hu
  rw [← hY W u hu]
  have ht0 : t ≠ 0 := fun h => B.Voc_unif_ne_zero V ht (by rw [h, map_zero])
  set m := X V
  set x := g * (t ^ m)⁻¹ with hx
  have hvx : V.1.valuation x = 1 := by
    rw [hx, map_mul, map_inv₀, map_zpow₀, hX V t ht]
    exact mul_inv_cancel₀ (zpow_ne_zero _ (B.Voc_unif_ne_zero V ht))
  have hxV : x ∈ V.1 := (V.1.valuation_le_one_iff x).mp hvx.le
  have hxV' : x⁻¹ ∈ V.1 := (V.1.valuation_le_one_iff x⁻¹).mp (by rw [map_inv₀, hvx, inv_one])
  have hmem : ∀ y : C₀.F, y ∈ V.1 → j y ∈ W.1 := fun y hy => by
    rw [← hWV] at hy; exact hy
  have h1 : W.1.valuation (j x) ≤ 1 := (W.1.valuation_le_one_iff _).mpr (hmem x hxV)
  have h2 : W.1.valuation (j x⁻¹) ≤ 1 := (W.1.valuation_le_one_iff _).mpr (hmem _ hxV')
  have hx0 : x ≠ 0 := mul_ne_zero hg (inv_ne_zero (zpow_ne_zero _ ht0))
  have hjx0 : W.1.valuation (j x) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact (map_ne_zero j).mpr hx0
  have hjx : W.1.valuation (j x) = 1 := by
    rw [map_inv₀, map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr hjx0)).mp h2)
  have hg' : g = x * t ^ m := by rw [hx, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ ht0), mul_one]
  rw [hg', map_mul, map_zpow₀, map_mul, hjx, one_mul, map_zpow₀]

theorem pullback_of_nsmul_pullback_cover {C₀ Cm : Cv k Ω} (j : C₀.F →ₐ[Ω] Cm.F) {G : Type} [Group G]
    (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F)) (hCov : Cov C₀ Cm j ρ) (m : ℕ) (hm : m ≠ 0) {X : C₀.Dv}
    {Y : Cm.Dv} (h : ZarhinThetaJacobians.IsDivisorPullback₂ j (m • X) (m • Y)) : ZarhinThetaJacobians.IsDivisorPullback₂ j X Y := by
  intro W V t u hWV ht hu
  have := h W V t u hWV ht hu
  have hjt : B.IsUnif W (j t) := hCov.2.1 W t (by rw [und_eq_of_comap_eq j hWV]; exact ht)
  have hvu : W.1.valuation (j t) = W.1.valuation u := valuation_eq_of_isUnif₁₁ hjt hu
  rw [hvu] at this ⊢
  have hb0 : 0 < W.1.valuation u := zero_lt_iff.mpr (B.Voc_unif_ne_zero W hu)
  have hb1 : W.1.valuation u ≠ 1 := hu.1.ne
  have e := zpow_right_injective₀ hb0 hb1 this
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at e
  have e' : X V = Y W := mul_left_cancel₀ (by exact_mod_cast hm) e
  rw [e']

end A

end PadicSections.G.Mv
