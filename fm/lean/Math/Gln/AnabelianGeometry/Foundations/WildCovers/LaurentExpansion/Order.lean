import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs

namespace PadicSections
namespace Y

open B HahnSeries

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

noncomputable def ExpansionOrder (φ : F →ₐ[k] LaurentSeries k) (g : F) : ℤ := (φ g).order

theorem algebraMap_laurentSeries_eq_C₂ (c : k) : algebraMap k (LaurentSeries k) c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply']; simp

theorem laurentX_zpow_eq_single (m : ℤ) : (PadicSections.V.LaurentSeriesX : LaurentSeries k) ^ m = single m 1 := by
  have hX : (PadicSections.V.LaurentSeriesX : LaurentSeries k) ≠ 0 := by
    unfold PadicSections.V.LaurentSeriesX; exact single_ne_zero one_ne_zero
  have hXi : (PadicSections.V.LaurentSeriesX : LaurentSeries k)⁻¹ = single (-1) 1 := by
    apply inv_eq_of_mul_eq_one_right
    unfold PadicSections.V.LaurentSeriesX
    rw [single_mul_single, mul_one, add_neg_cancel, single_zero_one]
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one₀ hX, ih]; unfold PadicSections.V.LaurentSeriesX; rw [single_mul_single, mul_one]
  | pred i ih =>
    rw [zpow_sub_one₀ hX, ih, hXi, single_mul_single, mul_one]; congr 1

theorem expansionOrder_mul (φ : F →ₐ[k] LaurentSeries k) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ExpansionOrder φ (a * b) = ExpansionOrder φ a + ExpansionOrder φ b := by
  unfold ExpansionOrder
  rw [map_mul]
  apply order_mul_of_ne_zero
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr ((map_ne_zero φ).mpr ha))
    (leadingCoeff_ne_zero.mpr ((map_ne_zero φ).mpr hb))

theorem expansionOrder_one (φ : F →ₐ[k] LaurentSeries k) : ExpansionOrder φ 1 = 0 := by
  unfold ExpansionOrder; rw [map_one, order_one]

theorem expansionOrder_inv (φ : F →ₐ[k] LaurentSeries k) {a : F} (ha : a ≠ 0) :
    ExpansionOrder φ a⁻¹ = - ExpansionOrder φ a := by
  have := expansionOrder_mul φ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, expansionOrder_one] at this
  omega

theorem expansionOrder_zpow (φ : F →ₐ[k] LaurentSeries k) {a : F} (ha : a ≠ 0) (m : ℤ) :
    ExpansionOrder φ (a ^ m) = m * ExpansionOrder φ a := by
  induction m using Int.induction_on with
  | zero => simp [expansionOrder_one]
  | succ i ih =>
    rw [zpow_add_one₀ ha, expansionOrder_mul φ (zpow_ne_zero _ ha) ha, ih]; ring
  | pred i ih =>
    rw [zpow_sub_one₀ ha, expansionOrder_mul φ (zpow_ne_zero _ ha) (inv_ne_zero ha), ih,
      expansionOrder_inv φ ha]; ring

theorem expansionOrder_const (φ : F →ₐ[k] LaurentSeries k) (c : k) :
    ExpansionOrder φ (algebraMap k F c) = 0 := by
  unfold ExpansionOrder
  rw [AlgHom.commutes, algebraMap_laurentSeries_eq_C₂, order_C]

theorem uniformizer_ne_zero_of_expansion₂ {V : HPlace k F} {t : F} {φ : F →ₐ[k] LaurentSeries k}
    (hφ : PadicSections.V.IsLaurentExpansionAt V t φ) : t ≠ 0 := by
  intro h
  have := hφ.2.1
  rw [h, map_zero] at this
  unfold PadicSections.V.LaurentSeriesX at this
  exact single_ne_zero one_ne_zero this.symm

theorem expansionOrder_t {V : HPlace k F} {t : F} {φ : F →ₐ[k] LaurentSeries k}
    (hφ : PadicSections.V.IsLaurentExpansionAt V t φ) : ExpansionOrder φ t = 1 := by
  unfold ExpansionOrder
  rw [hφ.2.1]; unfold PadicSections.V.LaurentSeriesX; exact order_single one_ne_zero

theorem valuation_le_zpow_iff_le_expansionOrder {V : HPlace k F} {t : F} {φ : F →ₐ[k] LaurentSeries k}
    (hφ : PadicSections.V.IsLaurentExpansionAt V t φ) {g : F} (hg : g ≠ 0) (m : ℤ) :
    V.1.valuation g ≤ V.1.valuation t ^ m ↔ m ≤ ExpansionOrder φ g := by
  have ht0 := uniformizer_ne_zero_of_expansion₂ hφ
  have hvt : V.1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).mpr ht0
  have hpos : 0 < V.1.valuation t ^ m := zero_lt_iff.mpr (zpow_ne_zero _ hvt)
  have e1 : V.1.valuation g ≤ V.1.valuation t ^ m ↔ V.1.valuation (g * t ^ (-m)) ≤ 1 := by
    rw [map_mul, map_zpow₀, zpow_neg, mul_inv_le_iff₀ hpos, one_mul]
  rw [e1, hφ.2.2, map_mul, map_zpow₀, hφ.2.1, laurentX_zpow_eq_single]
  have hgφ : φ g ≠ 0 := (map_ne_zero φ).mpr hg
  have e2 : ∀ n : ℤ, (φ g * single (-m) (1 : k)).coeff n = (φ g).coeff (n + m) := by
    intro n
    have : n = (n + m) + (-m) := by ring
    conv_lhs => rw [this]
    rw [coeff_mul_single_add, mul_one]
  simp only [e2]
  unfold ExpansionOrder
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have := h ((φ g).order - m) (by omega)
    rw [sub_add_cancel] at this
    exact hgφ (coeff_order_eq_zero.mp this)
  · intro h n hn
    exact coeff_eq_zero_of_lt_order (by omega)

theorem valuation_eq_zpow_expansionOrder {V : HPlace k F} {t : F} {φ : F →ₐ[k] LaurentSeries k}
    (hφ : PadicSections.V.IsLaurentExpansionAt V t φ) {g : F} (hg : g ≠ 0) :
    V.1.valuation g = V.1.valuation t ^ ExpansionOrder φ g := by
  apply le_antisymm ((valuation_le_zpow_iff_le_expansionOrder hφ hg _).mpr le_rfl)
  have h1 := (valuation_le_zpow_iff_le_expansionOrder hφ (inv_ne_zero hg) (-ExpansionOrder φ g)).mpr
    (by rw [expansionOrder_inv φ hg])
  rw [map_inv₀, zpow_neg] at h1
  exact (inv_le_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hg))
    (zero_lt_iff.mpr (zpow_ne_zero _ ((Valuation.ne_zero_iff _).mpr
    (uniformizer_ne_zero_of_expansion₂ hφ))))).mp h1

theorem val_le_val_iff {V : HPlace k F} {t : F} {φ : F →ₐ[k] LaurentSeries k}
    (hφ : PadicSections.V.IsLaurentExpansionAt V t φ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    V.1.valuation a ≤ V.1.valuation b ↔ ExpansionOrder φ b ≤ ExpansionOrder φ a := by
  rw [valuation_eq_zpow_expansionOrder hφ ha, valuation_eq_zpow_expansionOrder hφ hb]
  exact zpow_le_zpow_iff_right_of_lt_one₀
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (uniformizer_ne_zero_of_expansion₂ hφ))) hφ.1.1

theorem valuation_le_one_iff_expansionOrder_nonneg {V : HPlace k F} {t : F} {φ : F →ₐ[k] LaurentSeries k}
    (hφ : PadicSections.V.IsLaurentExpansionAt V t φ) {g : F} (hg : g ≠ 0) :
    V.1.valuation g ≤ 1 ↔ 0 ≤ ExpansionOrder φ g := by
  rw [← valuation_le_zpow_iff_le_expansionOrder hφ hg 0, zpow_zero]

end Y
end PadicSections
