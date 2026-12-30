import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.SymmetricSections
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ProductOfTranslates.ThreeFactors
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ProductOfTranslates.ReductionToThreeFactors
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ProductOfTranslates.SectionsAvoidZeros
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.Part03
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.Main
import Gln.AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.Vanishing
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

namespace PadicSections
namespace G
namespace ZarhinThetaJacobians

open PadicSections.G.ThetaVarieties

theorem z1_of (hS0b : S0b) : Z1 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT L hL n A f hn hA hf hf0 r a X Y hr ha hP
  have hAv := PadicSections.G.GenericPointNeg.section_avoids_zeros hS0b hp hU hT L hL hn hA hf hf0
  obtain ⟨c, b, hb, hH⟩ := PadicSections.G.ReductionToThreeFactors.exists_three_factor_relation hAv hr ha X Y hP
  exact PadicSections.G.ThreeFactors.exists_character_translate_eq_of_three_factors hb hH hAv

theorem z1_holds : Z1 := z1_of (s0b_of (thetaFunctionFirstStatement_of_quadraticProductRelation quadraticProductRelation_holds c0_of))

end ZarhinThetaJacobians
end G
end PadicSections
