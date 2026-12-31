import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.Statements
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.CoefficientOrder
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.TameDifferentialOrder
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.RamificationIndexBound
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.UnramifiedPlaces
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.ComponentOrderLemmas
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.PlacesInExtensions
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.WildCovers.FunctionFields.PlacesAndForms
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.UnitConditionGeometric
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.PowerDecomposition
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.FrobeniusCharacterisation
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierValuations.SeriesUniqueness

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V PadicSections.Z

theorem natCast_eq_one_of_odd_of_charTwo {R : Type} [Ring R] [CharP R 2] {n : ℕ} (hn : Odd n) :
    ((n : ℕ) : R) = 1 := by
  obtain ⟨m, rfl⟩ := hn
  push_cast
  rw [CharTwo.two_eq_zero, zero_mul, zero_add]

theorem regular_component_order_bound : OrderOfRegularComponent := by
  intro l k F E _ _ _ _ _ _ _ _ _ hl hl2 hF hE c t BB Df hBB hDf i hi g hg hhol V
  obtain ⟨-, hUF, hDF, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨-, hUE, hDE, -, -, hdegE, -⟩ := PadicSections.V.CBaseT_base k E hE
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap k E).injective 2
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [c.deg]; exact hl.pos)
  have hp2 := Nat.prime_two
  have hlodd : Odd l := hl.eq_two_or_odd'.resolve_left hl2
  have hlk : (l : k) ≠ 0 := by rw [natCast_eq_one_of_odd_of_charTwo hlodd]; exact one_ne_zero
  have hDIF : DerivIntegralOfIntegralOn k F := PadicSections.Y.derivIntegralOfIntegral_holds 2 k F hp2 hF
  have hDIE : DerivIntegralOfIntegralOn k E := PadicSections.Y.derivIntegralOfIntegral_holds 2 k E hp2 hE
  have hDtF : DUniformizerNeZeroOn k F := PadicSections.Y.uniformizer_differential_ne_zero_universe_zero 2 k F hp2 hF
  have hDtE : DUniformizerNeZeroOn k E := PadicSections.Y.uniformizer_differential_ne_zero_universe_zero 2 k E hp2 hE
  have hSpF : FormsSpannedByDUniformizerOn k F := PadicSections.Z.formsSpannedByDUniformizerImplication_holds.{0} 2 (PadicSections.K.frobenius_uniformizerPowersSpan_holds 2) k F hp2 hF
  have hFIS : BoundedPoleFormsSpanEqOn k E := PadicSections.Z.boundedPoleFormsSpanEqUnconditional_holds.{0} 2 k E hp2 hE
  have hy0 : c.y ≠ 0 := BOrdRegOutF_y hl c.gen c.deg
  have hf0 : c.f ≠ 0 := by
    intro h
    apply pow_ne_zero l hy0
    rw [c.pow, h, map_zero]
  obtain ⟨W, hW⟩ := exists_placeRestriction_eq (F' := E) V
  obtain ⟨e, he, hram⟩ := exists_placeOrder_algebraMap_eq_mul hUF hDF hUE hDE W
  rw [hW] at hram
  obtain ⟨tV, htV⟩ := hUF V
  obtain ⟨s, hs⟩ := hUE W
  have htV0 := ne_zero_of_isUnif₁₄ htV
  have hdt0 : dd (k := k) t ≠ 0 := ne_zero_of_formDivIs hBB V
  obtain ⟨hdt, hdte⟩ := hSpF V tV htV (dd (k := k) t)
  have hdt0' : hdt ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hdte
    exact hdt0 hdte
  have hordt : PlaceOrder₂ V hdt = 2 * BB V := by
    rw [BOrdRegOutB_ord hUF hDF hDIF hDtF hBB htV hdte hdt0']
    simp
  have hordf : PlaceOrder₂ V c.f = Df V := placeOrder_eq_of_isDivOf hUF hDf V
  have hoy : (l : ℤ) * PlaceOrder₂ W c.y = e * Df V := by
    have := placeOrder_pow hUE hDE hy0 l W
    rw [c.pow, hram _ hf0, hordf] at this
    exact this.symm
  obtain ⟨en, rfl⟩ : ∃ en : ℕ, e = en := ⟨e.toNat, (Int.toNat_of_nonneg he.le).symm⟩
  have hodd : Odd en := by
    by_cases hdvd : (l : ℤ) ∣ Df V
    · have h1 := BOrdRegOutE_one hUF hDF hUE hDE W (hdegE W) V (by rw [← hW]; rfl) he hram
        hl.pos hlk c.pow hf0 c.gen (by rwa [hordf])
      have : en = 1 := by exact_mod_cast h1
      rw [this]
      exact odd_one
    · have hle := BOrdRegOutD_le hUE hDE W V he hram hs
      rw [c.deg] at hle
      have hd : (l : ℤ) ∣ (en : ℤ) * Df V := ⟨_, hoy.symm⟩
      have hpl : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
      have hle2 : (l : ℤ) ∣ (en : ℤ) := (hpl.dvd_or_dvd hd).resolve_right hdvd
      have h3 := Nat.le_of_dvd (by exact_mod_cast he) (Int.natCast_dvd_natCast.1 hle2)
      have : en = l := by omega
      rw [this]
      exact hlodd
  have hTne : algebraMap F E tV ≠ 0 := (map_ne_zero _).2 htV0
  have hTord : PlaceOrder₂ W (algebraMap F E tV) = en := by
    rw [hram _ htV0, placeOrder_of_isUnif hUF hDF htV, mul_one]
  obtain ⟨h2, h20, hh2, hordh2⟩ :=
    BOrdRegOutC_diff hUE hDE hDIE hs hTne hodd.pos hTord (natCast_eq_one_of_odd_of_charTwo hodd)
  have hpull : pull E (dd (k := k) tV) = dd (k := k) (algebraMap F E tV) :=
    KaehlerDifferential.map_D k k F E tV
  have hω : c.y ^ i • pull E (g • dd (k := k) t) =
      (c.y ^ i * (algebraMap F E (g * hdt) * h2)) • dd (k := k) s := by
    rw [hdte, smul_smul, LinearMap.map_smul, hpull, hh2, ← algebraMap_smul E (g * hdt),
      smul_smul, smul_smul, mul_assoc]
  have hg' : algebraMap F E g ≠ 0 := (map_ne_zero _).2 hg
  have hdt' : algebraMap F E hdt ≠ 0 := (map_ne_zero _).2 hdt0'
  have hHc0 : c.y ^ i * (algebraMap F E (g * hdt) * h2) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (pow_ne_zero _ hy0) (mul_ne_zero (mul_ne_zero hg' hdt') h20)
  obtain ⟨H, hHe, hHv⟩ := ((hFIS 0 _).1 hhol) W s hs
  have hHc := BOrdRegOutA_coef (hDtE W s hs) hHe hω
  subst hHc
  have hord0 : 0 ≤ PlaceOrder₂ W (c.y ^ i * (algebraMap F E (g * hdt) * h2)) := by
    rw [valuation_eq_zpow_placeOrder₂ hUE hDE hHc0 W hs] at hHv
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero] at hHv
    rwa [zpow_le_zpow_iff_right_of_lt_one₀ (isUnif_valuation_pos₃ hs) hs.1] at hHv
  rw [map_mul, placeOrder_mul₂ hUE hDE (pow_ne_zero _ hy0) (mul_ne_zero (mul_ne_zero hg' hdt') h20),
    placeOrder_mul₂ hUE hDE (mul_ne_zero hg' hdt') h20, placeOrder_mul₂ hUE hDE hg' hdt', placeOrder_pow hUE hDE hy0,
    hram _ hg, hram _ hdt0', hordt, hordh2] at hord0
  exact BOrdRegOutF_arith (by exact_mod_cast hl.pos) he hoy (by linarith)

end G
end PadicSections
