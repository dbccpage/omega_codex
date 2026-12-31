import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.CharacteristicPolynomial.Main
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.Division.Main

noncomputable section

namespace NonPolarizableAndCovers

theorem characteristic_polynomial_lemma_holds : A4P := by
  intro n h Y _ p hp hfin hh d hd f b hf hb
  exact charpoly_cramer h p hp hfin hh d hd f b hf hb

theorem characteristic_polynomial_division_holds : F2r := division_lemma1 characteristic_polynomial_lemma_holds

end NonPolarizableAndCovers

end
