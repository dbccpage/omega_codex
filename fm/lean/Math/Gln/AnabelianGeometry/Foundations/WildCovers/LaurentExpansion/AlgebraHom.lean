import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.Defs

universe u

namespace PadicSections
namespace Y

open B Polynomial

variable {K' F : Type u} [Field K'] [Field F] [Algebra K' F]

theorem laurentExpansionAtPlace_algebraMap (Q : HPlace K' F) {t : F} (ht : IsUnif Q t) (ht0 : t ≠ 0)
    (hres : ∀ f : F, Q.1.valuation f ≤ 1 → ∃ c : K', Q.1.valuation (f - algebraMap K' F c) < 1)
    (hN : ∀ f : F, ∃ N : ℕ, Q.1.valuation (t ^ N * f) ≤ 1) (c : K') :
    LaurentExpansionAtPlace Q t (algebraMap K' F c) = HahnSeries.C c := by
  have h0 : Q.1.valuation (t ^ 0 * algebraMap K' F c) ≤ 1 := by
    rw [pow_zero, one_mul]; exact PadicSections.K.PlaceChartPoint.cle Q c
  rw [Lau_key Q ht ht0 hres hN h0, pow_zero, one_mul,
    Lau_ser_eq Q ht ht0 hres (Ps3_const Q t c), HahnSeries.ofPowerSeries_C]
  simp

theorem laurentExpansionAtPlace_of_valuation_le_one (Q : HPlace K' F) {t : F} (ht : IsUnif Q t) (ht0 : t ≠ 0)
    (hres : ∀ f : F, Q.1.valuation f ≤ 1 → ∃ c : K', Q.1.valuation (f - algebraMap K' F c) < 1)
    (hN : ∀ f : F, ∃ N : ℕ, Q.1.valuation (t ^ N * f) ≤ 1) {f : F} (hf : Q.1.valuation f ≤ 1) :
    LaurentExpansionAtPlace Q t f = HahnSeries.ofPowerSeries ℤ K' (PowerSeriesExpansionAtPlace Q t f) := by
  have h0 : Q.1.valuation (t ^ 0 * f) ≤ 1 := by rw [pow_zero, one_mul]; exact hf
  rw [Lau_key Q ht ht0 hres hN h0, pow_zero, one_mul]
  simp

theorem laurentExpansionAtPlace_add (Q : HPlace K' F) {t : F} (ht : IsUnif Q t) (ht0 : t ≠ 0)
    (hres : ∀ f : F, Q.1.valuation f ≤ 1 → ∃ c : K', Q.1.valuation (f - algebraMap K' F c) < 1)
    (hN : ∀ f : F, ∃ N : ℕ, Q.1.valuation (t ^ N * f) ≤ 1) (f g : F) :
    LaurentExpansionAtPlace Q t (f + g) = LaurentExpansionAtPlace Q t f + LaurentExpansionAtPlace Q t g := by
  have htl : Q.1.valuation t ≤ 1 := ht.1.le
  set M := LaurentPoleOrderAtPlace Q t f + LaurentPoleOrderAtPlace Q t g
  have hf : Q.1.valuation (t ^ M * f) ≤ 1 :=
    Lau_valid_add Q htl (laurentPoleOrderAtPlace_spec Q hN f) _
  have hg : Q.1.valuation (t ^ M * g) ≤ 1 := by
    have := Lau_valid_add Q htl (laurentPoleOrderAtPlace_spec Q hN g) (LaurentPoleOrderAtPlace Q t f)
    rwa [add_comm] at this
  have hfg : Q.1.valuation (t ^ M * (f + g)) ≤ 1 := by
    rw [mul_add]; exact (Valuation.map_add _ _ _).trans (max_le hf hg)
  rw [Lau_key Q ht ht0 hres hN hf, Lau_key Q ht ht0 hres hN hg,
    Lau_key Q ht ht0 hres hN hfg, ← mul_add, ← map_add]
  congr 2
  apply Lau_ser_eq Q ht ht0 hres
  rw [mul_add]
  exact Ps3_add Q (seriesApproximatesAtPlace_powerSeriesExpansion Q ht ht0 hres hf)
    (seriesApproximatesAtPlace_powerSeriesExpansion Q ht ht0 hres hg)

theorem laurentExpansionAtPlace_mul (Q : HPlace K' F) {t : F} (ht : IsUnif Q t) (ht0 : t ≠ 0)
    (hres : ∀ f : F, Q.1.valuation f ≤ 1 → ∃ c : K', Q.1.valuation (f - algebraMap K' F c) < 1)
    (hN : ∀ f : F, ∃ N : ℕ, Q.1.valuation (t ^ N * f) ≤ 1) (f g : F) :
    LaurentExpansionAtPlace Q t (f * g) = LaurentExpansionAtPlace Q t f * LaurentExpansionAtPlace Q t g := by
  have htl : Q.1.valuation t ≤ 1 := ht.1.le
  set M := LaurentPoleOrderAtPlace Q t f
  set M' := LaurentPoleOrderAtPlace Q t g
  have hf : Q.1.valuation (t ^ M * f) ≤ 1 := laurentPoleOrderAtPlace_spec Q hN f
  have hg : Q.1.valuation (t ^ M' * g) ≤ 1 := laurentPoleOrderAtPlace_spec Q hN g
  have he : t ^ (M + M') * (f * g) = (t ^ M * f) * (t ^ M' * g) := by ring
  have hfg : Q.1.valuation (t ^ (M + M') * (f * g)) ≤ 1 := by
    rw [he, map_mul]
    calc Q.1.valuation (t ^ M * f) * Q.1.valuation (t ^ M' * g) ≤ 1 * 1 := mul_le_mul' hf hg
      _ = 1 := one_mul 1
  rw [Lau_key Q ht ht0 hres hN hf, Lau_key Q ht ht0 hres hN hg,
    Lau_key Q ht ht0 hres hN hfg]
  have hs : PowerSeriesExpansionAtPlace Q t (t ^ (M + M') * (f * g)) =
      PowerSeriesExpansionAtPlace Q t (t ^ M * f) * PowerSeriesExpansionAtPlace Q t (t ^ M' * g) := by
    apply Lau_ser_eq Q ht ht0 hres
    rw [he]
    exact Ps3_mul Q htl (seriesApproximatesAtPlace_powerSeriesExpansion Q ht ht0 hres hf)
      (seriesApproximatesAtPlace_powerSeriesExpansion Q ht ht0 hres hg)
  have hsing : HahnSeries.single (-((M + M' : ℕ) : ℤ)) (1 : K') =
      HahnSeries.single (-(M : ℤ)) 1 * HahnSeries.single (-(M' : ℤ)) 1 := by
    rw [HahnSeries.single_mul_single, mul_one, Nat.cast_add, neg_add]
  rw [hs, map_mul, hsing]
  ring

end Y
end PadicSections
