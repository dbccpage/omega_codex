import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaZeroFiniteness.SecondHypothesis
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaZeroFiniteness.FirstHypothesis

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem thetaRatioIsValue_of_hypotheses₂ (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) (hGv : GenericValuesStatement) (hS0a : S0a) (hS0b : S0b) (hJ8L : J8L) :
    ThetaRatioIsValue :=
  thetaRatioIsValue_of_hypotheses hXt hJR hGv hS0a hS0b hJ8L

theorem thetaZeroPlacesFinite_of_hypotheses (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) (hGv : GenericValuesStatement) (hS0a : S0a) (hS0b : S0b) (hJ8L : J8L) :
    ThetaZeroPlacesFinite :=
  thetaZeroPlacesFinite_of_thetaRatioIsValue (thetaRatioIsValue_of_hypotheses₂ hXt hJR hGv hS0a hS0b hJ8L) hXt hJR hGv hS0a hS0b

end PadicSections.G.Mv
