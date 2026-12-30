import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.OrderBound
import Gln.AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V PadicSections.Z

section
variable {k F E₁ E : Type} [Field k] [Field F] [Algebra k F] [Field E₁] [Algebra k E₁]
  [Algebra F E₁] [IsScalarTower k F E₁] [Field E] [Algebra k E] [Algebra E₁ E]
  [IsScalarTower k E₁ E]

theorem component_mem_holo_of_order_bound [FiniteDimensional F E₁] [FiniteDimensional E₁ E]
    (hUF : ∀ V : HPlace k F, ∃ t, IsUnif V t) (hDF : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hU1 : ∀ V : HPlace k E₁, ∃ t, IsUnif V t) (hD1 : ∀ f : E₁, f ≠ 0 → ∃ D : HDiv k E₁, IsDivOf k E₁ f D)
    (hUE : ∀ V : HPlace k E, ∃ t, IsUnif V t) (hDE : ∀ f : E, f ≠ 0 → ∃ D : HDiv k E, IsDivOf k E f D)
    (hDIE : DerivIntegralOfIntegralOn k E) (hFIS : BoundedPoleFormsSpanEqOn k E)
    {n : ℕ} (hn : 0 < n) {y : E} {f : F} (hy : y ^ n = algebraMap E₁ E (algebraMap F E₁ f))
    (hf : f ≠ 0) {Df : HDiv k F} (hDf : IsDivOf k F f Df)
    {θ : KaehlerDifferential k F} {Z : HDiv k F} (hZ : FormDivIs θ Z) (j : ℕ) {g : F} (hg : g ≠ 0)
    (hineq : ∀ V : HPlace k F, 0 ≤ (n : ℤ) * (PlaceOrder₂ V g + Z V) + (j : ℤ) * Df V + ((n : ℤ) - 1)) :
    y ^ j • pull E (pull E₁ (g • θ)) ∈ holo k E := by
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn.ne'] at hy
    exact hf ((map_eq_zero_iff _ (algebraMap F E₁).injective).1
      ((map_eq_zero_iff _ (algebraMap E₁ E).injective).1 hy.symm))
  show _ ∈ BoundedPoleForms k E 0
  rw [hFIS]
  intro W s hs
  set V : HPlace k F := PlaceRestriction₄ (PlaceRestriction₄ (F := E₁) W) with hVdef
  obtain ⟨e, he, hram⟩ := exists_ramificationIndex_tower hUF hDF hU1 hD1 hUE hDE W
  obtain ⟨tV, htV⟩ := hUF V
  have hin : FormIn (-Z) θ := (hZ _).2 (by simp)
  obtain ⟨h0, hh0, hv0⟩ := hin V tV htV
  by_cases h00 : h0 = 0
  · refine ⟨0, ?_, by simp⟩
    rw [hh0, h00]; simp
  have ho0 : Z V ≤ PlaceOrder₂ V h0 := by
    have := hv0
    simp only [Finsupp.neg_apply, neg_neg] at this
    rwa [valuation_eq_zpow_placeOrder₂ hUF hDF h00 _ htV, zpow_le_zpow_iff_right_of_lt_one₀ (isUnif_valuation_pos₃ htV) htV.1] at this
  have htV0 : tV ≠ 0 := ne_zero_of_isUnif₁₄ htV
  set T : E := algebraMap E₁ E (algebraMap F E₁ tV) with hTdef
  have hT0 : T ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 htV0)
  have hT : W.1.valuation T = W.1.valuation s ^ e.toNat := by
    rw [valuation_eq_zpow_placeOrder₂ hUE hDE hT0 W hs, hTdef, hram tV htV0, placeOrder_of_isUnif hUF hDF htV, mul_one,
      ← zpow_natCast, Int.toNat_of_nonneg he.le]
  obtain ⟨u, hu, hvu⟩ := exists_differential_eq_smul_ord_ge hDIE W s hs T e.toNat hT
  set G : E := algebraMap E₁ E (algebraMap F E₁ g) with hGdef
  set H : E := algebraMap E₁ E (algebraMap F E₁ h0) with hHdef
  refine ⟨y ^ j * (G * (H * u)), ?_, ?_⟩
  · rw [hh0, pull_pull_smul_smul_differential, ← hTdef, hu, smul_smul, smul_smul]
    congr 1
    ring
  · have hG0 : G ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 hg)
    have hH0 : H ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 h00)
    have hπ0 : W.1.valuation s ≠ 0 := (isUnif_valuation_pos₃ hs).ne'
    have hly : (n : ℤ) * PlaceOrder₂ W y = e * Df V := by
      rw [← placeOrder_pow hUE hDE hy0, hy, hram _ hf, placeOrder_eq_of_isDivOf hUF hDf]
    have hvu' : W.1.valuation u ≤ W.1.valuation s ^ (e - 1) := by
      have : ((e.toNat - 1 : ℕ) : ℤ) = e - 1 := by omega
      rw [← this, zpow_natCast]; exact hvu
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
    rw [map_mul, map_mul, map_mul, map_pow, valuation_eq_zpow_placeOrder₂ hUE hDE hy0 W hs, valuation_eq_zpow_placeOrder₂ hUE hDE hG0 W hs,
      valuation_eq_zpow_placeOrder₂ hUE hDE hH0 W hs, hGdef, hHdef, hram g hg, hram h0 h00, ← zpow_natCast, ← zpow_mul]
    have hS : 0 ≤ PlaceOrder₂ W y * (j : ℤ) + e * PlaceOrder₂ V g + e * PlaceOrder₂ V h0 + (e - 1) := by
      have hgi := hineq V
      have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
      have key : (n : ℤ) * (PlaceOrder₂ W y * (j : ℤ) + e * PlaceOrder₂ V g + e * PlaceOrder₂ V h0 + (e - 1) + 1)
          = e * ((j : ℤ) * Df V + n * PlaceOrder₂ V g + n * PlaceOrder₂ V h0 + n) := by
        linear_combination (j : ℤ) * hly
      have hY : 1 ≤ (j : ℤ) * Df V + n * PlaceOrder₂ V g + n * PlaceOrder₂ V h0 + n := by nlinarith
      have hpos : 0 < e * ((j : ℤ) * Df V + n * PlaceOrder₂ V g + n * PlaceOrder₂ V h0 + n) :=
        mul_pos he (by omega)
      by_contra hneg
      push Not at hneg
      have : (n : ℤ) * (PlaceOrder₂ W y * (j : ℤ) + e * PlaceOrder₂ V g + e * PlaceOrder₂ V h0 + (e - 1) + 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hn0.le (by omega)
      omega
    calc _ ≤ W.1.valuation s ^ (PlaceOrder₂ W y * (j : ℤ)) *
          (W.1.valuation s ^ (e * PlaceOrder₂ V g) *
          (W.1.valuation s ^ (e * PlaceOrder₂ V h0) * W.1.valuation s ^ (e - 1))) := by
          gcongr
      _ = W.1.valuation s ^ (PlaceOrder₂ W y * (j : ℤ) + e * PlaceOrder₂ V g +
          e * PlaceOrder₂ V h0 + (e - 1)) := by
          rw [zpow_add₀ hπ0, zpow_add₀ hπ0, zpow_add₀ hπ0]; simp only [mul_assoc]
      _ ≤ W.1.valuation s ^ (0 : ℤ) :=
          (zpow_le_zpow_iff_right_of_lt_one₀ (isUnif_valuation_pos₃ hs) hs.1).2 hS
      _ = 1 := zpow_zero _

end
end G
end PadicSections
