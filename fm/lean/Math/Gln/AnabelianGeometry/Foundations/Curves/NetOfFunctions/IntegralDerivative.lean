import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.Part06
import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.SeparatingPlacesStatement
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.UnitConditionGeometric
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Differentials.UniformizerAlmostEverywhere
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem place_valuation_const_eq_one₈ {V : HPlace k F} {c : k} (hc : c ≠ 0) : V.1.valuation (algebraMap k F c) = 1 := by
  have h1 : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap k F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have h3 : V.1.valuation (algebraMap k F c) * V.1.valuation (algebraMap k F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  apply le_antisymm h1
  by_contra hlt
  push Not at hlt
  have := mul_lt_one_of_nonneg_of_lt_one_left zero_le hlt h2
  rw [h3] at this
  exact lt_irrefl _ this

theorem eq_zero_of_valuation_const_lt_one {V : HPlace k F} {c : k} (h : V.1.valuation (algebraMap k F c) < 1) : c = 0 := by
  by_contra hc
  rw [place_valuation_const_eq_one₈ hc] at h
  exact lt_irrefl _ h

theorem place_valuation_const_le_one (V : HPlace k F) (c : k) : V.1.valuation (algebraMap k F c) ≤ 1 :=
  (V.1.valuation_le_one_iff _).2 (V.2.1 c)

theorem valuation_derivation_le_one₂ (hDI : PadicSections.Z.DerivIntegralOfIntegralOn k F) (δ : Derivation k F F) {y : F} (hy : δ y = 1)
    {V : HPlace k F} {c : k} (ht : IsUnif V (y - algebraMap k F c)) {h : F}
    (hh : V.1.valuation h ≤ 1) : V.1.valuation (δ h) ≤ 1 := by
  obtain ⟨h', hd, hv⟩ := hDI V _ ht h hh
  have e := congrArg δ.liftKaehlerDifferential hd
  simp only [PadicSections.O.dd, Derivation.liftKaehlerDifferential_comp_D, LinearMap.map_smul] at e
  rw [map_sub, hy, Derivation.map_algebraMap, sub_zero, smul_eq_mul, mul_one] at e
  rw [e]; exact hv

theorem valuation_derivation_le_pow_of_le_pow_succ (hDI : PadicSections.Z.DerivIntegralOfIntegralOn k F) (δ : Derivation k F F) {y : F} (hy : δ y = 1)
    {V : HPlace k F} {c : k} (ht : IsUnif V (y - algebraMap k F c)) {h : F} (n : ℕ)
    (hh : V.1.valuation h ≤ V.1.valuation (y - algebraMap k F c) ^ (n + 1)) :
    V.1.valuation (δ h) ≤ V.1.valuation (y - algebraMap k F c) ^ n := by
  set s := y - algebraMap k F c with hs
  have hs0 : V.1.valuation s ≠ 0 := Voc_unif_ne_zero V ht
  have hs0' : s ≠ 0 := fun h => hs0 (by rw [h, Valuation.map_zero])
  have hds : δ s = 1 := by rw [hs, map_sub, hy, Derivation.map_algebraMap, sub_zero]
  set w := h / s ^ (n + 1) with hw
  have hpow : s ^ (n + 1) ≠ 0 := pow_ne_zero _ hs0'
  have hvw : V.1.valuation w ≤ 1 := by
    rw [hw, map_div₀, map_pow]
    exact div_le_one_of_le₀ hh zero_le
  have hhw : h = w * s ^ (n + 1) := by rw [hw, div_mul_cancel₀ _ hpow]
  have hdw := valuation_derivation_le_one₂ hDI δ hy ht hvw
  have e : δ h = s ^ n * (((n + 1 : ℕ) : F) * w + s * δ w) := by
    rw [hhw, Derivation.leibniz, Derivation.leibniz_pow, hds, smul_eq_mul, smul_eq_mul,
      nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  rw [e, map_mul, map_pow]
  apply mul_le_of_le_one_right' 
  apply (V.1.valuation.map_add _ _).trans (max_le _ _)
  · rw [map_mul]
    exact mul_le_one' (by rw [← map_natCast (algebraMap k F)]; exact place_valuation_const_le_one V _) hvw
  · rw [map_mul]
    exact mul_le_one' ht.1.le hdw

theorem valuation_le_sq_of_derivation_lt_one (hDI : PadicSections.Z.DerivIntegralOfIntegralOn k F) (δ : Derivation k F F) {y : F} (hy : δ y = 1)
    {V : HPlace k F} {c : k} (ht : IsUnif V (y - algebraMap k F c)) {h : F}
    (h0 : V.1.valuation h < 1) (h1 : V.1.valuation (δ h) < 1) :
    V.1.valuation h ≤ V.1.valuation (y - algebraMap k F c) ^ 2 := by
  set s := y - algebraMap k F c with hs
  have hs0 : V.1.valuation s ≠ 0 := Voc_unif_ne_zero V ht
  have hs0' : s ≠ 0 := fun h => hs0 (by rw [h, Valuation.map_zero])
  have hds : δ s = 1 := by rw [hs, map_sub, hy, Derivation.map_algebraMap, sub_zero]
  set w := h / s with hw
  have hle := ht.2 h h0
  have hvw : V.1.valuation w ≤ 1 := by
    rw [hw, map_div₀]
    exact div_le_one_of_le₀ hle zero_le
  have hhw : h = w * s := by rw [hw, div_mul_cancel₀ _ hs0']
  have hdw := valuation_derivation_le_one₂ hDI δ hy ht hvw
  have e : w = δ h - s * δ w := by
    rw [hhw, Derivation.leibniz, hds, smul_eq_mul, smul_eq_mul]; ring
  have hw1 : V.1.valuation w < 1 := by
    rw [e]
    refine lt_of_le_of_lt (V.1.valuation.map_sub _ _) (max_lt h1 ?_)
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le ht.1 hdw
  have := ht.2 w hw1
  rw [hhw, map_mul, pow_two]
  gcongr

end G
end PadicSections
