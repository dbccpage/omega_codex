import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Constants

noncomputable section

open Classical

namespace PadicSections.G.DivisorPullbackPushforward

open PadicSections.B PadicSections.G.ZarhinThetaJacobians

variable {k F E F' : Type} [Field k] [Field F] [Field E] [Field F'] [Algebra k F] [Algebra k E]
  [Algebra k F']

theorem val_pos_of_unif {K L : Type} [Field K] [Field L] [Algebra K L] (W : HPlace K L) {u : L}
    (hu : IsUnif W u) : 0 < W.1.valuation u := by
  rw [zero_lt_iff]; exact B.Voc_unif_ne_zero W hu

theorem eq_of_Pu_of_Pu (a : F →ₐ[k] E) (hcomap : ∀ W : HPlace k E, ∃ V : HPlace k F, W.1.comap a.toRingHom = V.1)
    (hunF : ∀ V : HPlace k F, ∃ t, IsUnif V t) (hunE : ∀ W : HPlace k E, ∃ u, IsUnif W u)
    {D : HDiv k F} {D₁ D₂ : HDiv k E} (h₁ : IsDivisorPullback₂ a D D₁) (h₂ : IsDivisorPullback₂ a D D₂) : D₁ = D₂ := by
  ext W
  obtain ⟨V, hV⟩ := hcomap W
  obtain ⟨t, ht⟩ := hunF V
  obtain ⟨u, hu⟩ := hunE W
  have e1 := h₁ W V t u hV ht hu
  have e2 := h₂ W V t u hV ht hu
  rw [e1] at e2
  exact zpow_right_injective₀ (val_pos_of_unif W hu) (ne_of_lt hu.1) e2

theorem isDivisorPullback_zero (a : F →ₐ[k] E) : IsDivisorPullback₂ a 0 0 := by
  intro W V t u _ _ _
  simp

theorem isDivisorPullback_add (a : F →ₐ[k] E) {D₁ D₂ : HDiv k F} {D₁' D₂' : HDiv k E} (h₁ : IsDivisorPullback₂ a D₁ D₁')
    (h₂ : IsDivisorPullback₂ a D₂ D₂') : IsDivisorPullback₂ a (D₁ + D₂) (D₁' + D₂') := by
  intro W V t u hV ht hu
  have ht0 : t ≠ 0 := fun h => B.Voc_unif_ne_zero V ht (by rw [h, map_zero])
  have hat : W.1.valuation (a t) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero a).2 ht0)
  have hu0 : W.1.valuation u ≠ 0 := B.Voc_unif_ne_zero W hu
  rw [Finsupp.add_apply, Finsupp.add_apply, zpow_add₀ hat, zpow_add₀ hu0,
    h₁ W V t u hV ht hu, h₂ W V t u hV ht hu]

theorem eq_of_Ph_of_Ph (b : F' →ₐ[k] E) {D' : HDiv k E} {D₁ D₂ : HDiv k F'} (h₁ : IsDivisorPushforward b D' D₁)
    (h₂ : IsDivisorPushforward b D' D₂) : D₁ = D₂ := by
  ext V; rw [h₁ V, h₂ V]

theorem isDivisorPushforward_zero (b : F' →ₐ[k] E) : IsDivisorPushforward b 0 0 := by
  intro V; simp

theorem isDivisorPushforward_add (b : F' →ₐ[k] E) {D₁ D₂ : HDiv k E} {D₁' D₂' : HDiv k F'} (h₁ : IsDivisorPushforward b D₁ D₁')
    (h₂ : IsDivisorPushforward b D₂ D₂') : IsDivisorPushforward b (D₁ + D₂) (D₁' + D₂') := by
  intro V
  rw [Finsupp.add_apply, h₁ V, h₂ V, Finsupp.sum_add_index']
  · intro W; split_ifs <;> rfl
  · intro W m n; split_ifs <;> simp

end PadicSections.G.DivisorPullbackPushforward
