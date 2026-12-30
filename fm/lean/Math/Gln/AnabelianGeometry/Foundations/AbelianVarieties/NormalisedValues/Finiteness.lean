import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.BoundedElementsFinite
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.ValuationBound
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.Part01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.Part04
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.Main
import Gln.AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.Vanishing

noncomputable section

open Classical

namespace PadicSections.G.Finiteness₂

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates PadicSections.G.BoundedElementsStatement PadicSections.G.ValuationTransfer PadicSections.G.SingleLevelData PadicSections.G.ValuesInBaseField
  PadicSections.G.ScalingConstants PadicSections.G.ValuationBound

theorem normalised_values_finite_of_degree_bound (hVD : ValueRatioDegreeBound) (hNm : NormalisedThetaValuesBounded) (hNc : BoundedElementsStatement₂) (hQq : Qq) : Val := by
  have hNt : ThetaFunctionFirstStatement := thetaFunctionFirstStatement_of_quadraticProductRelation quadraticProductRelation_holds c0_of
  have hS0a : S0a := s0a_of hNt
  have hS0c : S0c := s0c_of c0_of hNt
  exact val_of_parts (level_data_of_degree_and_valuation_bounds (scalingExistence_of hS0c) (valuesInBaseField_of_premise hS0a) hVD (valueRatioValuationBound_of hNm hQq hS0a hS0c)) (bounded_elements_finite_of hNc)

end PadicSections.G.Finiteness₂
