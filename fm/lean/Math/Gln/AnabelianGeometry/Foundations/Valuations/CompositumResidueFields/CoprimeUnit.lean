import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.PolynomialLipschitz

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial

theorem aeval_pow_frobenius_of_constants_fixed {M k : Type} [Field M] [Field k] [Algebra k M] (p s : ℕ)
    [Fact p.Prime] [CharP M p] (hkN : ∀ c : k, c ^ (p ^ s) = c) (t : M) (h : Polynomial k) :
    (aeval t h) ^ (p ^ s) = aeval (t ^ (p ^ s)) h := by
  have h1 := Polynomial.hom_eval₂ h (algebraMap k M) (iterateFrobenius M p s) t
  have h2 : (iterateFrobenius M p s).comp (algebraMap k M) = algebraMap k M := by
    ext c; simp [iterateFrobenius_def, ← map_pow, hkN]
  rw [h2] at h1
  simpa [iterateFrobenius_def, Polynomial.aeval_def] using h1

theorem valuation_aeval_eq_one_of_not_dvd {M k : Type} [Field M] [Field k] [Algebra k M]
    (v : ValuationSubring M) (hk : ∀ c : k, algebraMap k M c ∈ v) (t : M) (ht : t ∈ v)
    (π h : Polynomial k) (hπ : Irreducible π) (hnd : ¬ π ∣ h)
    (hπt : v.valuation (aeval t π) < 1) : v.valuation (aeval t h) = 1 := by
  obtain ⟨a, b, hab⟩ := (hπ.coprime_iff_not_dvd).2 hnd
  have e := congrArg (aeval t) hab
  simp only [map_add, map_mul, map_one] at e
  have hle := (v.valuation_le_one_iff _).2 (aeval_mem_valuationSubring_of_constants_mem₂ v hk t ht h)
  by_contra hne
  have hlt : v.valuation (aeval t h) < 1 := lt_of_le_of_ne hle hne
  have ha := (v.valuation_le_one_iff _).2 (aeval_mem_valuationSubring_of_constants_mem₂ v hk t ht a)
  have hb := (v.valuation_le_one_iff _).2 (aeval_mem_valuationSubring_of_constants_mem₂ v hk t ht b)
  have h1 : v.valuation (1 : M) < 1 := by
    rw [← e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      calc v.valuation (aeval t a) * v.valuation (aeval t π) ≤ 1 * v.valuation (aeval t π) := by
            gcongr
        _ < 1 := by rw [one_mul]; exact hπt
    · rw [map_mul]
      calc v.valuation (aeval t b) * v.valuation (aeval t h) ≤ 1 * v.valuation (aeval t h) := by
            gcongr
        _ < 1 := by rw [one_mul]; exact hlt
  simp at h1

end KummerReductionSourceData
end G
end PadicSections
