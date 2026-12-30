import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace GoodPlacesFiniteness

open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem int_mem (w : ValuationSubring K) (a : 𝓞 K) : (a : K) ∈ w := by
  have h1 : IsIntegral ℤ (a : K) := RingOfIntegers.isIntegral_coe a
  have h2 : IsIntegral w (a : K) := h1.tower_top
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := w) (K := K)).mp h2
  rw [← hy]
  exact y.2

def pr (w : ValuationSubring K) : Ideal (𝓞 K) :=
  (IsLocalRing.maximalIdeal w).comap ((algebraMap (𝓞 K) K).codRestrict w (fun a => int_mem w a))

omit [NumberField K] in
theorem mem_primeOfValuation_iff (w : ValuationSubring K) (a : 𝓞 K) :
    a ∈ pr w ↔ w.valuation (a : K) < 1 := by
  unfold pr
  rw [Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]
  rfl

omit [NumberField K] in
theorem val_one (w : ValuationSubring K) (a : 𝓞 K) (ha : a ∉ pr w) :
    w.valuation (a : K) = 1 := by
  rw [mem_primeOfValuation_iff] at ha
  exact le_antisymm ((w.valuation_le_one_iff _).mpr (int_mem w a)) (not_lt.mp ha)

theorem primeOfValuation_ne_bot (w : ValuationSubring K) (hw : w ≠ ⊤) : pr w ≠ ⊥ := by
  intro h
  apply hw
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hb' : b ∉ pr w := by
    rw [h, Ideal.mem_bot]
    exact nonZeroDivisors.ne_zero hb
  rw [← w.valuation_le_one_iff, map_div₀]
  have e1 : w.valuation (algebraMap (𝓞 K) K b) = 1 := val_one w b hb'
  rw [e1, div_one, w.valuation_le_one_iff]
  exact int_mem w a

def hv (w : ValuationSubring K) (hw : w ≠ ⊤) : HeightOneSpectrum (𝓞 K) where
  asIdeal := pr w
  isPrime := by unfold pr; infer_instance
  ne_bot := primeOfValuation_ne_bot w hw

theorem le_w (w : ValuationSubring K) (hw : w ≠ ⊤) :
    HeightOneSpectrum.valuationSubringAtPrime K (hv w hw) ≤ w := by
  rintro x ⟨a, s, hs, rfl⟩
  have e1 : w.valuation (algebraMap (𝓞 K) K s) = 1 := val_one w s hs
  rw [← w.valuation_le_one_iff, map_mul, map_inv₀, e1, inv_one, mul_one, w.valuation_le_one_iff]
  exact int_mem w a

theorem eq_loc (w : ValuationSubring K) (hw : w ≠ ⊤) :
    HeightOneSpectrum.valuationSubringAtPrime K (hv w hw) = w :=
  ValuationSubring.eq_of_le_of_ne_top (hle := le_w w hw) (hTop := hw)

theorem primeOfValuation_injective {w w' : ValuationSubring K} (hw : w ≠ ⊤) (hw' : w' ≠ ⊤) (h : pr w = pr w') :
    w = w' := by
  have e : hv w hw = hv w' hw' := HeightOneSpectrum.ext h
  rw [← eq_loc w hw, ← eq_loc w' hw', e]

theorem fin (x : K) : {w : ValuationSubring K | w ≠ ⊤ ∧ x ≠ 0 ∧ w.valuation x ≠ 1}.Finite := by
  by_cases hx : x = 0
  · convert Set.finite_empty
    ext w; simp [hx]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx
  have hI : Ideal.span {a * b} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero ha0 hb0
  have hF := (Ideal.finite_factors hI).image HeightOneSpectrum.asIdeal
  refine Set.Finite.of_finite_image (f := pr) (hF.subset ?_) ?_
  · rintro _ ⟨w, ⟨hw, -, hv1⟩, rfl⟩
    refine ⟨hv w hw, ?_, rfl⟩
    show pr w ∣ Ideal.span {a * b}
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    by_contra hab
    have ha : a ∉ pr w := fun h => hab (Ideal.mul_mem_right _ _ h)
    have hb' : b ∉ pr w := fun h => hab (Ideal.mul_mem_left _ _ h)
    apply hv1
    rw [map_div₀]
    have e1 : w.valuation (algebraMap (𝓞 K) K a) = 1 := val_one w a ha
    have e2 : w.valuation (algebraMap (𝓞 K) K b) = 1 := val_one w b hb'
    rw [e1, e2, div_one]
  · intro w hw w' hw' h
    exact primeOfValuation_injective hw.1 hw'.1 h

end GoodPlacesFiniteness
end G
end PadicSections
