import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.FromRiemannRoch
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.DivisibilityByConstants
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.CoefficientReduction
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.ValueAsSum
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.PointWithValue
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.Constants
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.TaylorExpansion
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.DifferenceQuotient
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.UniformizerZero
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.LiftRiemannRochSpace
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Main
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Additivity
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Regularity
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.FromMinimalDivisor
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.ReduceRiemannRochSpace
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.MinimalDivisorDefs
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.MinimalDivisorExists
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.MinimalDivisorPoles
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.DimensionUpperBound
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.MinimalDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.FromSinglePole
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.SinglePoleStatements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.ExactPoleOrder
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.SinglePole
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.Splitting
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.PoleBound
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.Main
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Ultrametric
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.ClassRepresentation
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimateStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RankOneStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.UltrametricStatements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.FixedDivisibleClassesFinite
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.FixedClassesStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.ReductionOfPlaces
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.EmbeddingValuationRing
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Parts.Part01
import Gln.AnabelianGeometry.Foundations.Curves.LiftingForms.Statements
import Gln.AnabelianGeometry.Foundations.Curves.TorsionInjectivity.ParameterFromValues
import Gln.AnabelianGeometry.Foundations.Curves.TorsionInjectivity.Statements
import Gln.AnabelianGeometry.Foundations.Curves.TorsionInjectivity.ParameterFromExpansion
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Unconditional

namespace PadicSections
namespace G
namespace Z



open PadicSections.B PadicSections.V PadicSections.G.V

theorem vanishingDiscParameterExists_of_liftsToDisc (hLift : RegularFunctionLiftsToDisc) (hDisc : Api_Disc5G.{0}) :
    VanishingDiscParameterExists :=
  fun _ _ _ _ _ _ _ _ _ hC hk _ G hND h V hV =>
    exists_vanishing_discParameter_of_expansion hLift hDisc hC hk G hND h V hV

theorem RTorsInjCutPar_ofValG (hLift : RegularFunctionLiftsToDisc) (hVal : DiscParameterValueInMaximalIdeal) :
    VanishingDiscParameterExists :=
  fun E _ O F _ _ Fb _ _ hC hk hAll G hND h V hV =>
    exists_vanishing_discParameter_of_value hLift hC hk G hND h V hV fun t ht htu =>
      hVal E O F Fb hC hk hAll G hND _ (h V hV).1.choose_spec.2 t ht htu V hV
        (h V hV).1.choose_spec.1

theorem RTorsInjCutPar_ofLiftG (hLift : RegularFunctionLiftsToDisc) : VanishingDiscParameterExists :=
  vanishingDiscParameterExists_of_liftsToDisc hLift K.residueDiscExpansion_holds

end Z
end G
end PadicSections
