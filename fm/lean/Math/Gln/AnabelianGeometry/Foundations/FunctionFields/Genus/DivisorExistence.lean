import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.ValuesAndDivisors
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.BasicProperties

noncomputable section

namespace PadicSections
namespace H

open B

theorem exists_divisor_of_ne_zero : PadicSections.V.FunctionDivisorExists := by
  intro K F _ _ _ hF f hf
  have hN : OrderDivisibleEverywhere (K := K) 1 f := fun V => ⟨f, by rw [pow_one, div_self hf, map_one]⟩
  obtain ⟨D, hD⟩ := divisorIsMultiple_holds K F hF 1 f hf hN
  exact ⟨D, by simpa using hD⟩

end H
end PadicSections
