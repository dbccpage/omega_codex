import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SumMapFibres.InfiniteFibre
import Gln.AnabelianGeometry.Foundations.Curves.SumMapFibres.FiniteFibres
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Extension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem e6_of (hFi : InfiniteFibreProperty) (hFr2 : AlgebraicBaseChangeAuxiliaryC) (hDe : DerivationStatement) : E6 :=
  fibreCases_glue (infiniteFibreCase_of hFi (placeDivisorEleventhStatement_of jR_holds) jR_holds)
    (fibreConditionFailsCase_of hFr2 hDe (placeDivisorEleventhStatement_of jR_holds) jR_holds)

end PadicSections.G.Mv
