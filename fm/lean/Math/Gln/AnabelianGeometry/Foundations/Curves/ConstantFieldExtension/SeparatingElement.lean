import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.SeparatingStatements
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Residues
import Gln.AnabelianGeometry.Foundations.FieldTheory.SeparatingUniformizer.Main
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.FiniteOverRationalField
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem transcendental_of_isUnif {κ F : Type} [Field κ] [Field F] [Algebra κ F] (hF : IsFunField κ F)
    (W : HPlace κ F) {t : F} (ht : IsUnif W t) : Transcendental κ t := by
  intro halg
  obtain ⟨c, rfl⟩ := hF.2.2 _ halg
  by_cases hc : c = 0
  · subst hc
    obtain ⟨x, hx⟩ : ∃ x : F, x ∉ W.1 := by
      by_contra h
      push Not at h
      exact W.2.2 (top_unique fun x _ => h x)
    have hx0 : x ≠ 0 := fun h => hx (h ▸ W.1.zero_mem)
    have h1 : 1 < W.1.valuation x := by
      rw [← not_le, ValuationSubring.valuation_le_one_iff]
      exact hx
    have h2 : W.1.valuation x⁻¹ < 1 := by
      rw [map_inv₀]
      exact (inv_lt_one₀ (zero_lt_one.trans h1)).2 h1
    have h3 := ht.2 _ h2
    rw [map_zero, map_zero, le_zero_iff, Valuation.zero_iff] at h3
    exact inv_ne_zero hx0 h3
  · have := ht.1
    rw [valuation_constant_eq_one₄ W hc] at this
    exact lt_irrefl _ this

theorem existsSeparatingTranscendental_holds : ExistsSeparatingTranscendental := by
  intro κ F _ _ _ hκ hF
  rcases CharP.char_is_prime_or_zero κ (ringChar κ) with hp | hp
  · obtain ⟨W⟩ := (PadicSections.V.CBaseT_base κ F hF).2.2.2.2.1.nonempty
    obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base κ F hF).2.1 W
    have htr := transcendental_of_isUnif hF W ht
    exact ⟨t, htr, PadicSections.Y.Fin_fd hF htr, uniformiserSeparating_holds (ringChar κ) κ F hp inferInstance hκ hF W t ht⟩
  · obtain ⟨x, hx, -⟩ := hF.2.1
    have hfd := PadicSections.Y.Fin_fd hF hx
    have : CharZero κ := by
      have := ringChar.charP κ
      rw [hp] at this
      exact CharP.charP_to_charZero κ
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap κ F).injective
    refine ⟨x, hx, hfd, ?_⟩
    infer_instance
end PadicSections.G.LocalCurveModels
