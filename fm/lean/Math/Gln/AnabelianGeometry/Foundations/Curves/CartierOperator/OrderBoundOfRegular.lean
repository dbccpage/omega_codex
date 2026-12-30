import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.OrderBound
import Gln.AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.CoefficientOrder
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.ComponentOrderLemmas

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V PadicSections.Z

section
variable {k F E₁ E : Type} [Field k] [Field F] [Algebra k F] [Field E₁] [Algebra k E₁]
  [Algebra F E₁] [IsScalarTower k F E₁] [Field E] [Algebra k E] [Algebra E₁ E]
  [IsScalarTower k E₁ E]

theorem order_bound_of_component_regular
    (hUF : ∀ V : HPlace k F, ∃ t, IsUnif V t) (hDF : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hUE : ∀ V : HPlace k E, ∃ t, IsUnif V t) (hDE : ∀ f : E, f ≠ 0 → ∃ D : HDiv k E, IsDivOf k E f D)
    (hDIF : DerivIntegralOfIntegralOn k F) (hDtF : DUniformizerNeZeroOn k F) (hSpF : FormsSpannedByDUniformizerOn k F)
    (hDIE : DerivIntegralOfIntegralOn k E) (hDtE : DUniformizerNeZeroOn k E) (hFIS : BoundedPoleFormsSpanEqOn k E)
    {n : ℕ} (hn : 0 < n) {y : E} {f : F} (hy : y ^ n = algebraMap E₁ E (algebraMap F E₁ f))
    (hf : f ≠ 0) {Df : HDiv k F} (hDf : IsDivOf k F f Df)
    {θ : KaehlerDifferential k F} {Z : HDiv k F} (hZ : FormDivIs θ Z) (j : ℕ) {g : F} (hg : g ≠ 0)
    (V : HPlace k F) (W : HPlace k E) {e : ℕ} (he : 0 < e) (hek : ((e : ℕ) : k) ≠ 0)
    (hram : ∀ a : F, a ≠ 0 → PlaceOrder₂ W (algebraMap E₁ E (algebraMap F E₁ a)) = e * PlaceOrder₂ V a)
    (hhol : y ^ j • pull E (pull E₁ (g • θ)) ∈ holo k E) :
    0 ≤ (n : ℤ) * (PlaceOrder₂ V g + Z V) + (j : ℤ) * Df V + ((n : ℤ) - 1) := by
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn.ne'] at hy
    exact hf ((map_eq_zero_iff _ (algebraMap F E₁).injective).1
      ((map_eq_zero_iff _ (algebraMap E₁ E).injective).1 hy.symm))
  obtain ⟨tV, htV⟩ := hUF V
  obtain ⟨s, hs⟩ := hUE W
  have htV0 := ne_zero_of_isUnif₁₄ htV
  have hθ0 : θ ≠ 0 := ne_zero_of_formDivIs hZ V
  obtain ⟨h0, hh0⟩ := hSpF V tV htV θ
  have h00 : h0 ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hh0
    exact hθ0 hh0
  have hordt : PlaceOrder₂ V h0 = Z V := BOrdRegOutB_ord hUF hDF hDIF hDtF hZ htV hh0 h00
  have hoy : (n : ℤ) * PlaceOrder₂ W y = e * Df V := by
    rw [← placeOrder_pow hUE hDE hy0, hy, hram _ hf, placeOrder_eq_of_isDivOf hUF hDf]
  set T : E := algebraMap E₁ E (algebraMap F E₁ tV) with hTdef
  have hT0 : T ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 htV0)
  have hTord : PlaceOrder₂ W T = e := by
    rw [hTdef, hram _ htV0, placeOrder_of_isUnif hUF hDF htV, mul_one]
  obtain ⟨h2, h20, hh2, hordh2⟩ := exists_differential_eq_smul_ord_eq hUE hDE hDIE hs hT0 he hTord hek
  set G : E := algebraMap E₁ E (algebraMap F E₁ g) with hGdef
  set H : E := algebraMap E₁ E (algebraMap F E₁ h0) with hHdef
  have hG0 : G ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 hg)
  have hH0 : H ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 h00)
  have hω : y ^ j • pull E (pull E₁ (g • θ)) = (y ^ j * (G * (H * h2))) • dd (k := k) s := by
    rw [hh0, pull_pull_smul_smul_differential, ← hTdef, hh2, smul_smul, smul_smul]
    congr 1
    ring
  have hc0 : y ^ j * (G * (H * h2)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hy0) (mul_ne_zero hG0 (mul_ne_zero hH0 h20))
  obtain ⟨Hc, hHe, hHv⟩ := ((hFIS 0 _).1 hhol) W s hs
  have hHc := BOrdRegOutA_coef (hDtE W s hs) hHe hω
  subst hHc
  have hord0 : 0 ≤ PlaceOrder₂ W (y ^ j * (G * (H * h2))) := by
    rw [valuation_eq_zpow_placeOrder₂ hUE hDE hc0 W hs] at hHv
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero] at hHv
    rwa [zpow_le_zpow_iff_right_of_lt_one₀ (isUnif_valuation_pos₃ hs) hs.1] at hHv
  rw [placeOrder_mul₂ hUE hDE (pow_ne_zero _ hy0) (mul_ne_zero hG0 (mul_ne_zero hH0 h20)),
    placeOrder_mul₂ hUE hDE hG0 (mul_ne_zero hH0 h20), placeOrder_mul₂ hUE hDE hH0 h20, placeOrder_pow hUE hDE hy0,
    hGdef, hHdef, hram _ hg, hram _ h00, hordt, hordh2] at hord0
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have he0 : (0 : ℤ) < e := by exact_mod_cast he
  have key : (e : ℤ) * ((n : ℤ) * (PlaceOrder₂ V g + Z V) + (j : ℤ) * Df V + ((n : ℤ) - 1) + 1) =
      n * ((j : ℤ) * PlaceOrder₂ W y + (e * PlaceOrder₂ V g + (e * Z V + ((e : ℤ) - 1))) + 1) := by
    linear_combination (-(j : ℤ)) * hoy
  have hR : 0 < (n : ℤ) * ((j : ℤ) * PlaceOrder₂ W y + (e * PlaceOrder₂ V g + (e * Z V + ((e : ℤ) - 1))) + 1) :=
    mul_pos hn0 (by omega)
  by_contra hneg
  push Not at hneg
  have : (e : ℤ) * ((n : ℤ) * (PlaceOrder₂ V g + Z V) + (j : ℤ) * Df V + ((n : ℤ) - 1) + 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos he0.le (by omega)
  omega

end
end G
end PadicSections
