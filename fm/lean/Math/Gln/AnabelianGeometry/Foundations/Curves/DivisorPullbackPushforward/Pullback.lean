import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Existence02

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem valuation_uniformizer_zpow_injective₂ {k F : Type} [Field k] [Field F] [Algebra k F] (V : B.HPlace k F) {u : F}
    (hu : B.IsUnif V u) {m n : ℤ} (h : V.1.valuation u ^ m = V.1.valuation u ^ n) : m = n := by
  have ht0 : V.1.valuation u ≠ 0 := B.Voc_unif_ne_zero V hu
  by_contra hne
  have : V.1.valuation u ^ (m - n) = 1 := by
    rw [zpow_sub₀ ht0, h, div_self (zpow_ne_zero _ ht0)]
  have hd : m - n ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨r, hr | hr⟩ := Int.eq_nat_or_neg (m - n)
  · have hr0 : r ≠ 0 := by rintro rfl; exact hd (by simpa using hr)
    rw [hr, zpow_natCast] at this
    exact absurd this (ne_of_lt (pow_lt_one₀ zero_le' hu.1 hr0))
  · have hr0 : r ≠ 0 := by rintro rfl; exact hd (by simpa using hr)
    rw [hr, zpow_neg, zpow_natCast, inv_eq_one] at this
    exact absurd this (ne_of_lt (pow_lt_one₀ zero_le' hu.1 hr0))

theorem divisorPullbackUnique_holds : DivisorPullbackUnique := by
  intro k F E _ _ _ _ _ hk hF hE a D D₁ D₂ h1 h2
  haveI := hk
  ext W
  let V := PadicSections.G.VBelowMap.placeBelowAlongEmbedding hF hE a W
  have hV : W.1.comap a.toRingHom = V.1 := rfl
  obtain ⟨t, ht⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hF V
  obtain ⟨u, hu⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hE W
  exact valuation_uniformizer_zpow_injective₂ W hu ((h1 W V t u hV ht hu).symm.trans (h2 W V t u hV ht hu))

theorem divisorPullbackAdditive_holds : DivisorPullbackAdditive := by
  intro k F E _ _ _ _ _ hk hF hE a D₁ D₂ D₁' D₂' h1 h2
  intro W V t u hW ht hu
  have ht0 : t ≠ 0 := fun h0 => B.Voc_unif_ne_zero V ht (by rw [h0, map_zero])
  have hat : W.1.valuation (a t) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    intro h0
    exact ht0 (a.toRingHom.injective (by simpa using h0))
  rw [Finsupp.add_apply, Finsupp.add_apply, zpow_add₀ hat, zpow_add₀ (B.Voc_unif_ne_zero W hu),
    h1 W V t u hW ht hu, h2 W V t u hW ht hu]

theorem valuationPullback_of_divisorPullback {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    [IsAlgClosed k] (hF : B.IsFunField k F) (hE : B.IsFunField k E) (a : F →ₐ[k] E)
    (D : B.HDiv k F) (D' : B.HDiv k E) (h : ZarhinThetaJacobians.IsDivisorPullback₂ a D D') : PadicSections.G.IsDivisorPullback a D D' := by
  intro P T hT
  refine ⟨fun V t hV ht => ?_, fun hno => absurd rfl (hno (PadicSections.G.VBelowMap.placeBelowAlongEmbedding hF hE a P))⟩
  exact h P V t T hV.symm ht hT

theorem divisorPullbackOfPrincipal_holds : DivisorPullbackOfPrincipal := by
  intro k F E _ _ _ _ _ hk hF hE a g D D' _ hgD h
  haveI := hk
  exact PadicSections.G.PullbackExistsPrincipal.isDivOf_pullback_principal hF hE a g D D' hgD (valuationPullback_of_divisorPullback hF hE a D D' h)

end PadicSections.G.Mv
