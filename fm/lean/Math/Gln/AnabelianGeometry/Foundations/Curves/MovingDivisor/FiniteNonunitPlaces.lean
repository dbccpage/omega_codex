import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFibres.Divisors
import Gln.AnabelianGeometry.Foundations.Curves.PrimeSpecialization.ValuesAtPlace

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem finite_places_valuation_ne_one₃ [IsAlgClosed k] (hK : IsFunField k K) {f : K} (hf : f ≠ 0) :
    {P : HPlace k K | P.1.valuation f ≠ 1}.Finite := by
  have hB := functionFieldDivisorFacts_of hK
  obtain ⟨D, hD⟩ := hB.ex f hf
  refine (D.support.finite_toSet).subset ?_
  intro P hP
  simp only [Set.mem_ofPred_eq] at hP
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  obtain ⟨t, ht⟩ := hB.unif P
  apply hP
  rw [hD P t ht, h0, zpow_zero]

theorem finite_places_valuation_lt_one [IsAlgClosed k] (hK : IsFunField k K) {f : K} (hf : f ≠ 0) :
    {P : HPlace k K | P.1.valuation f < 1}.Finite :=
  (finite_places_valuation_ne_one₃ hK hf).subset fun _ hP => ne_of_lt hP

theorem finite_places_not_valuation_le_one [IsAlgClosed k] (hK : IsFunField k K) (f : K) :
    {P : HPlace k K | ¬ P.1.valuation f ≤ 1}.Finite := by
  by_cases hf : f = 0
  · subst hf
    exact Set.finite_empty.subset fun P hP => hP (by simp)
  · exact (finite_places_valuation_ne_one₃ hK hf).subset fun _ hP h1 => hP (le_of_eq h1)

end G
end PadicSections

end
