import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SUnits.Defs
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerClasses.RootsOfUnityConstant

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

theorem exists_eq_mul_pow_of_cocycle_eq (hI : FixedRootMemBaseField) {p : ℕ} (hp : p.Prime) {K' : Type} [Field K'] [CharP K' p]
    {N : ℕ} (hN : 1 ≤ N) (hpN : ¬ p ∣ N) {b1 b2 : K'} {β1 β2 ζ : Cl K'} (hb1 : b1 ≠ 0)
    (hb2 : b2 ≠ 0) (h1 : β1 ^ N = algebraMap K' (Cl K') b1) (h2 : β2 ^ N = algebraMap K' (Cl K') b2)
    (hz : ζ ^ N = 1) (h : ∀ g : GK K', g β1 / β1 = g (ζ * β2) / (ζ * β2)) :
    ∃ γ : K', γ ≠ 0 ∧ b1 = b2 * γ ^ N := by
  have hne : ∀ {x : Cl K'} {b : K'}, b ≠ 0 → x ^ N = algebraMap K' (Cl K') b → x ≠ 0 := by
    intro x b hb hx h0
    rw [h0, zero_pow (by omega)] at hx
    exact hb ((map_eq_zero_iff _ (algebraMap K' (Cl K')).injective).1 hx.symm)
  have hβ1 := hne hb1 h1
  have hβ2 := hne hb2 h2
  have hz0 : ζ ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hz; exact zero_ne_one hz
  have hzb : ζ * β2 ≠ 0 := mul_ne_zero hz0 hβ2
  set d := β1 / (ζ * β2) with hd
  have hfix : ∀ g : GK K', g d = d := by
    intro g
    have hg := h g
    have hg1 : g β1 ≠ 0 := by simpa using hβ1
    have hg2 : g (ζ * β2) ≠ 0 := by simpa using hzb
    rw [hd, map_div₀]
    rw [div_eq_div_iff hβ1 hzb] at hg
    rw [div_eq_div_iff hg2 hzb]
    linear_combination hg
  have hdN : d ^ N = algebraMap K' (Cl K') (b1 / b2) := by
    rw [hd, div_pow, mul_pow, hz, one_mul, h1, h2, map_div₀]
  obtain ⟨γ, hγ⟩ := hI p hp K' N hN hpN d hfix ⟨b1 / b2, hdN.symm⟩
  refine ⟨γ, ?_, ?_⟩
  · rintro rfl
    rw [map_zero] at hγ
    rw [← hγ, zero_pow (by omega)] at hdN
    have := (map_eq_zero_iff _ (algebraMap K' (Cl K')).injective).1 hdN.symm
    exact div_ne_zero hb1 hb2 this
  · rw [← hγ, map_div₀] at hdN
    have hb2' : algebraMap K' (Cl K') b2 ≠ 0 := by simpa using hb2
    apply (algebraMap K' (Cl K')).injective
    rw [map_mul, map_pow, hdN, mul_div_cancel₀ _ hb2']

theorem valuation_constant_eq_one₇ {ka K' : Type} [Field ka] [Finite ka] [Field K'] [Algebra ka K']
    (v : ValuationSubring K') {z : ka} (hz : z ≠ 0) : v.valuation (algebraMap ka K' z) = 1 := by
  have a1 := (v.valuation_le_one_iff _).2 (algebraMap_mem_valuationSubring_of_finite₂ v z)
  have a2 := (v.valuation_le_one_iff _).2 (algebraMap_mem_valuationSubring_of_finite₂ v z⁻¹)
  have hm : v.valuation (algebraMap ka K' z) * v.valuation (algebraMap ka K' z⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hz, map_one, map_one]
  by_contra hne
  have hlt : v.valuation (algebraMap ka K' z) < 1 := lt_of_le_of_ne a1 hne
  have : v.valuation (algebraMap ka K' z) * v.valuation (algebraMap ka K' z⁻¹) < 1 :=
    mul_lt_one_of_lt_of_le hlt a2
  rw [hm] at this
  exact lt_irrefl _ this

end KummerReductionSourceData
end G
end PadicSections
