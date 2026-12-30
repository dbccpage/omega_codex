import Mathlib

noncomputable section

namespace PadicSections
namespace J

theorem exists_valuationSubring_dominating_prime₂ {F : Type*} [Field F] (A : Subring F) (P : Ideal A) [P.IsPrime] :
    ∃ W : ValuationSubring F, A ≤ W.toSubring ∧ (∀ a : A, a ∈ P → W.valuation (a : F) < 1) ∧
      (∀ a : A, a ∉ P → W.valuation (a : F) = 1) := by
  obtain ⟨W, h1, h2⟩ := (LocalSubring.ofPrime A P).exists_le_valuationSubring
  have hA : A ≤ W.toSubring := (LocalSubring.le_ofPrime A P).trans h1
  refine ⟨W, hA, ?_, ?_⟩
  · intro a ha
    let r : (LocalSubring.ofPrime A P).toSubring := algebraMap A _ a
    have hr : r ∈ IsLocalRing.maximalIdeal _ :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P a).mpr ha
    have hw : ¬ IsUnit (Subring.inclusion h1 r) := fun hu =>
      (IsLocalRing.mem_maximalIdeal _).mp hr (h2.map_nonunit r hu)
    exact (W.valuation_lt_one_iff (Subring.inclusion h1 r)).mp
      ((IsLocalRing.mem_maximalIdeal _).mpr hw)
  · intro a ha
    let r : (LocalSubring.ofPrime A P).toSubring := algebraMap A _ a
    have hu : IsUnit r := IsLocalization.map_units _ (⟨a, ha⟩ : P.primeCompl)
    exact (W.valuation_eq_one_iff (Subring.inclusion h1 r)).mp (hu.map _)

end J
end PadicSections

end
