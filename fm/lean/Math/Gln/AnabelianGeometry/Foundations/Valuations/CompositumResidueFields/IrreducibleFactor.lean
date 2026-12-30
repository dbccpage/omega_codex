import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.PolynomialLipschitz
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.FrobeniusFixedResidue

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial

theorem exists_irreducible_dvd_valuation_aeval_lt_one {M k : Type} [Field M] [Field k] [Algebra k M]
    (v : ValuationSubring M) (hk : ∀ c : k, algebraMap k M c ∈ v) (y : M) (hy : y ∈ v)
    (f : Polynomial k) (hf : f ≠ 0) (hfy : v.valuation (aeval y f) < 1) :
    ∃ π : Polynomial k, Irreducible π ∧ π ∣ f ∧ v.valuation (aeval y π) < 1 := by
  revert hf hfy
  refine WfDvdMonoid.induction_on_irreducible f (fun h => absurd rfl h) ?_ ?_
  · intro u hu _ hlt
    exfalso
    obtain ⟨c, hc0, rfl⟩ : ∃ c : k, c ≠ 0 ∧ u = C c := by
      obtain ⟨c, hc, e⟩ := Polynomial.isUnit_iff.mp hu
      exact ⟨c, hc.ne_zero, e.symm⟩
    rw [aeval_C] at hlt
    have h1 : v.valuation (algebraMap k M c) * v.valuation (algebraMap k M c⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc0, map_one, map_one]
    have h2 := (v.valuation_le_one_iff _).2 (hk c⁻¹)
    have h3 : v.valuation (algebraMap k M c) * v.valuation (algebraMap k M c⁻¹) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
    rw [h1] at h3; exact lt_irrefl _ h3
  · intro a i ha hi ih _ hlt
    rw [map_mul, map_mul] at hlt
    have hi1 := (v.valuation_le_one_iff _).2 (aeval_mem_valuationSubring_of_constants_mem₂ v hk y hy i)
    by_cases hiy : v.valuation (aeval y i) < 1
    · exact ⟨i, hi, dvd_mul_right i a, hiy⟩
    · have hi' : v.valuation (aeval y i) = 1 := le_antisymm hi1 (not_lt.mp hiy)
      rw [hi', one_mul] at hlt
      obtain ⟨π, hπ, hπa, hπy⟩ := ih ha hlt
      exact ⟨π, hπ, dvd_mul_of_dvd_right hπa i, hπy⟩

end KummerReductionSourceData
end G
end PadicSections
