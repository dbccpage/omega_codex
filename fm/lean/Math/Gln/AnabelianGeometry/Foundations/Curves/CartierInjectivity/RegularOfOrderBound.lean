import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.Statements
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.DifferentialOrder
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.PlacesInExtensions
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

theorem bOrdRegIn_main : ComponentRegularOfOrder := by
  intro l k F E _ _ _ _ _ _ _ _ _ hl hl2 hF hE c t BB Df hdt hDf i hi g hg hineq
  obtain ⟨-, hUF, hDF, -⟩ := CBaseT_base k F hF
  obtain ⟨-, hUE, hDE, -⟩ := CBaseT_base k E hE
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [c.deg]; exact hl.pos)
  have hy0 : c.y ≠ 0 := by
    intro h0
    have hb : (⊥ : Subalgebra F E) = ⊤ := by
      rw [← c.gen, h0, Algebra.adjoin_singleton_eq_range_aeval]
      refine le_antisymm bot_le ?_
      rintro _ ⟨p, rfl⟩
      show Polynomial.aeval (0 : E) p ∈ _
      rw [← Polynomial.coeff_zero_eq_aeval_zero']
      exact Subalgebra.algebraMap_mem _ _
    have h1 := Subalgebra.bot_eq_top_iff_finrank_eq_one.1 hb
    rw [c.deg] at h1
    exact hl.one_lt.ne' h1
  have hf0 : c.f ≠ 0 := by
    intro h0
    have := c.pow
    rw [h0, map_zero] at this
    exact hy0 (pow_eq_zero_iff hl.ne_zero |>.1 this)
  apply Submodule.subset_span
  intro W s hs
  obtain ⟨e, he, hram⟩ := exists_placeOrder_algebraMap_eq_mul hUF hDF hUE hDE W
  obtain ⟨tV, htV⟩ := hUF (PlaceRestriction₄ W)
  have hin : FormIn (-(2 • BB)) (dd (k := k) t) := (hdt _).2 (by simp)
  obtain ⟨h0, hh0, hv0⟩ := hin (PlaceRestriction₄ W) tV htV
  by_cases h00 : h0 = 0
  · refine ⟨0, ?_, by simp⟩
    rw [hh0, h00]; simp
  have ho0 : 2 * BB (PlaceRestriction₄ W) ≤ PlaceOrder₂ (PlaceRestriction₄ W) h0 := by
    have := hv0
    simp only [Finsupp.neg_apply, neg_neg, Finsupp.smul_apply] at this
    rwa [valuation_eq_zpow_placeOrder₂ hUF hDF h00 _ htV, zpow_le_zpow_iff_right_of_lt_one₀ (isUnif_valuation_pos₃ htV) htV.1] at this
  have htV0 : tV ≠ 0 := ne_zero_of_isUnif₁₄ htV
  have hT0 : algebraMap F E tV ≠ 0 := (map_ne_zero _).2 htV0
  have hT : W.1.valuation (algebraMap F E tV) = W.1.valuation s ^ e.toNat := by
    rw [valuation_eq_zpow_placeOrder₂ hUE hDE hT0 W hs, hram tV htV0, placeOrder_of_isUnif hUF hDF htV, mul_one, ← zpow_natCast,
      Int.toNat_of_nonneg he.le]
  obtain ⟨u, hu, hvu⟩ := exists_differential_coeff_of_valuation_eq_pow hE W s hs (algebraMap F E tV) e.toNat hT
  refine ⟨c.y ^ i * (algebraMap F E g * (algebraMap F E h0 * u)), ?_, ?_⟩
  · rw [hh0]
    simp only [pull, LinearMap.map_smul, KaehlerDifferential.map_D]
    rw [show KaehlerDifferential.D k E (algebraMap F E tV) = dd (k := k) (algebraMap F E tV) from rfl, hu]
    rw [← algebraMap_smul E h0, ← algebraMap_smul E g, smul_smul, smul_smul, smul_smul]
    simp only [mul_assoc]
  · have hG0 : algebraMap F E g ≠ 0 := (map_ne_zero _).2 hg
    have hH0 : algebraMap F E h0 ≠ 0 := (map_ne_zero _).2 h00
    have hπ0 : W.1.valuation s ≠ 0 := (isUnif_valuation_pos₃ hs).ne'
    have hly : (l : ℤ) * PlaceOrder₂ W c.y = e * Df (PlaceRestriction₄ W) := by
      rw [← placeOrder_pow hUE hDE hy0, c.pow, hram _ hf0, placeOrder_eq_of_isDivOf hUF hDf]
    have hvu' : W.1.valuation u ≤ W.1.valuation s ^ (e - 1) := by
      have : ((e.toNat - 1 : ℕ) : ℤ) = e - 1 := by omega
      rw [← this, zpow_natCast]; exact hvu
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
    rw [map_mul, map_mul, map_mul, map_pow, valuation_eq_zpow_placeOrder₂ hUE hDE hy0 W hs, valuation_eq_zpow_placeOrder₂ hUE hDE hG0 W hs,
      valuation_eq_zpow_placeOrder₂ hUE hDE hH0 W hs, hram g hg, hram h0 h00, ← zpow_natCast, ← zpow_mul]
    have hS : 0 ≤ PlaceOrder₂ W c.y * (i : ℤ) + e * PlaceOrder₂ (PlaceRestriction₄ W) g +
        e * PlaceOrder₂ (PlaceRestriction₄ W) h0 + (e - 1) := by
      have hgi := hineq (PlaceRestriction₄ W)
      have h1 : (l : ℤ) * (2 * BB (PlaceRestriction₄ W)) ≤ l * PlaceOrder₂ (PlaceRestriction₄ W) h0 :=
        mul_le_mul_of_nonneg_left ho0 (by positivity)
      have h3 : e * 1 ≤ e * ((l : ℤ) * (PlaceOrder₂ (PlaceRestriction₄ W) g + PlaceOrder₂ (PlaceRestriction₄ W) h0) +
          i * Df (PlaceRestriction₄ W) + l) := mul_le_mul_of_nonneg_left (by nlinarith) he.le
      have h4 : (l : ℤ) * (PlaceOrder₂ W c.y * (i : ℤ) + e * PlaceOrder₂ (PlaceRestriction₄ W) g +
          e * PlaceOrder₂ (PlaceRestriction₄ W) h0 + (e - 1) + 1) = e * ((l : ℤ) * (PlaceOrder₂ (PlaceRestriction₄ W) g +
          PlaceOrder₂ (PlaceRestriction₄ W) h0) + i * Df (PlaceRestriction₄ W) + l) := by
        linear_combination (i : ℤ) * hly
      have hl0 : (0 : ℤ) < l := by exact_mod_cast hl.pos
      by_contra hneg
      push Not at hneg
      have : (l : ℤ) * (PlaceOrder₂ W c.y * (i : ℤ) + e * PlaceOrder₂ (PlaceRestriction₄ W) g +
          e * PlaceOrder₂ (PlaceRestriction₄ W) h0 + (e - 1) + 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hl0.le (by omega)
      omega
    calc _ ≤ W.1.valuation s ^ (PlaceOrder₂ W c.y * (i : ℤ)) *
          (W.1.valuation s ^ (e * PlaceOrder₂ (PlaceRestriction₄ W) g) *
          (W.1.valuation s ^ (e * PlaceOrder₂ (PlaceRestriction₄ W) h0) * W.1.valuation s ^ (e - 1))) := by
          gcongr
      _ = W.1.valuation s ^ (PlaceOrder₂ W c.y * (i : ℤ) + e * PlaceOrder₂ (PlaceRestriction₄ W) g +
          e * PlaceOrder₂ (PlaceRestriction₄ W) h0 + (e - 1)) := by
          rw [zpow_add₀ hπ0, zpow_add₀ hπ0, zpow_add₀ hπ0]; simp only [mul_assoc]
      _ ≤ W.1.valuation s ^ (0 : ℤ) :=
          (zpow_le_zpow_iff_right_of_lt_one₀ (isUnif_valuation_pos₃ hs) hs.1).2 hS
      _ = 1 := zpow_zero _

end G
end PadicSections
