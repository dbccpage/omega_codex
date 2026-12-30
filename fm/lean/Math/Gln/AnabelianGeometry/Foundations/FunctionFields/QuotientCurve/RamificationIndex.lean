import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.PlaceRestriction

noncomputable section

namespace PadicSections
namespace H
namespace YFixQuotA2

open PadicSections.B

variable {K FY F' : Type} [Field K] [Field FY] [Field F'] [Algebra K FY] [Algebra K F']
  [Algebra F' FY]

theorem le_one_iff {Q : HPlace K FY} {P : HPlace K F'}
    (hQP : Q.1.comap (algebraMap F' FY) = P.1) (g : F') :
    P.1.valuation g ≤ 1 ↔ Q.1.valuation (algebraMap F' FY g) ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, ← hQP,
    ValuationSubring.mem_comap]

theorem eq_one_iff {Q : HPlace K FY} {P : HPlace K F'}
    (hQP : Q.1.comap (algebraMap F' FY) = P.1) (g : F') :
    P.1.valuation g = 1 ↔ Q.1.valuation (algebraMap F' FY g) = 1 := by
  by_cases hg : g = 0
  · subst hg; simp
  have hg' : algebraMap F' FY g ≠ 0 := (map_ne_zero _).2 hg
  constructor
  · intro h
    have h1 : P.1.valuation g ≤ 1 := h.le
    have h2 : P.1.valuation g⁻¹ ≤ 1 := by rw [map_inv₀, h, inv_one]
    rw [le_one_iff hQP] at h1 h2
    rw [map_inv₀] at h2
    exact PadicSections.K.HyperellipticPrincipalDivisors.val_eq_one Q ((ValuationSubring.valuation_le_one_iff _ _).1 h1)
      ((ValuationSubring.valuation_le_one_iff _ _).1 h2) hg'
  · intro h
    have h1 : Q.1.valuation (algebraMap F' FY g) ≤ 1 := h.le
    have h2 : Q.1.valuation (algebraMap F' FY g⁻¹) ≤ 1 := by rw [map_inv₀, map_inv₀, h, inv_one]
    rw [← le_one_iff hQP] at h1 h2
    exact PadicSections.K.HyperellipticPrincipalDivisors.val_eq_one P ((ValuationSubring.valuation_le_one_iff _ _).1 h1)
      ((ValuationSubring.valuation_le_one_iff _ _).1 h2) hg

theorem lt_one_iff {Q : HPlace K FY} {P : HPlace K F'}
    (hQP : Q.1.comap (algebraMap F' FY) = P.1) (g : F') :
    P.1.valuation g < 1 ↔ Q.1.valuation (algebraMap F' FY g) < 1 := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
  exact and_congr (le_one_iff hQP g) (not_congr (eq_one_iff hQP g))

theorem ord_zero_of_val {V : HPlace K FY} {t a : FY} (ht : IsUnif V t) {D : HDiv K FY}
    (hD : IsDivOf K FY a D) (h1 : V.1.valuation a = 1) : D V = 0 := by
  have e : V.1.valuation t ^ (0 : ℤ) = V.1.valuation t ^ D V := by
    rw [zpow_zero, ← h1, hD V t ht]
  exact (PadicSections.K.HyperellipticPrincipalDivisors.unif_zpow_inj V ht e).symm

theorem ord_formula {Q : HPlace K FY} {P : HPlace K F'}
    (hQP : Q.1.comap (algebraMap F' FY) = P.1) {t : F'} (ht : IsUnif P t) {t' : FY}
    (ht' : IsUnif Q t') {f : F'} {D' : HDiv K F'} (hD' : IsDivOf K F' f D')
    {D : HDiv K FY} (hD : IsDivOf K FY (algebraMap F' FY f) D) {E : HDiv K FY}
    (hE : IsDivOf K FY (algebraMap F' FY t) E) : D Q = E Q * D' P := by
  have hvt : P.1.valuation t ≠ 0 := Voc_unif_ne_zero P ht
  have ht0 : t ≠ 0 := fun h => hvt (by rw [h, map_zero])
  have h1 : P.1.valuation (f / t ^ (D' P)) = 1 := by
    rw [map_div₀, map_zpow₀, hD' P t ht, div_self (zpow_ne_zero _ hvt)]
  have h2 := (eq_one_iff hQP _).1 h1
  have hq0 : Q.1.valuation (algebraMap F' FY t) ^ (D' P) ≠ 0 :=
    zpow_ne_zero _ (by rw [Ne, Valuation.zero_iff]; exact (map_ne_zero _).2 ht0)
  rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀, div_eq_one_iff_eq hq0] at h2
  rw [hD Q t' ht', hE Q t' ht', ← zpow_mul] at h2
  exact PadicSections.K.HyperellipticPrincipalDivisors.unif_zpow_inj Q ht' h2

theorem e_pos {Q : HPlace K FY} {P : HPlace K F'}
    (hQP : Q.1.comap (algebraMap F' FY) = P.1) {t : F'} (ht : IsUnif P t) {t' : FY}
    (ht' : IsUnif Q t') {E : HDiv K FY} (hE : IsDivOf K FY (algebraMap F' FY t) E) : 0 < E Q := by
  have h1 : Q.1.valuation (algebraMap F' FY t) < 1 := (lt_one_iff hQP t).1 ht.1
  rw [hE Q t' ht'] at h1
  by_contra hle
  rw [not_lt] at hle
  have hv0 : 0 < Q.1.valuation t' := lt_of_le_of_ne zero_le (Voc_unif_ne_zero Q ht').symm
  have : 1 ≤ Q.1.valuation t' ^ E Q := one_le_zpow_of_nonpos₀ hv0 ht'.1.le hle
  exact absurd h1 (not_lt.2 this)

end YFixQuotA2
end H
end PadicSections
