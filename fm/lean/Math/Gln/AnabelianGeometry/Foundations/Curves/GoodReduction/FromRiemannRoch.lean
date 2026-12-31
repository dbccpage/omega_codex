import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.DivisibilityByConstants
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.CoefficientReduction
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.ValueAsSum
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.PointWithValue
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.Constants
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.TaylorExpansion
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.DifferenceQuotient
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.UniformizerZero
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Additivity
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Regularity
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.FromMinimalDivisor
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
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Main
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.Main
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.LiftRiemannRochSpace
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.ReduceRiemannRochSpace
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionDimension.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.DegreeDrop

namespace PadicSections
namespace G
namespace K

open PadicSections.K

open PadicSections.V

theorem reductionOfPlaces_of_riemannRoch (hRR : RiemannRochAlgClosed.{0}) : Api_RedPlace5G.{0} :=
  reductionOfPlaces_of_degDrop_of_riemannRoch finrank_reductionSpan_eq RDegDrop_main hRR

theorem reductionOfUnits_of_riemannRoch (hRR : RiemannRochAlgClosed.{0}) : Api_RedUnit5G.{0} :=
  (reductionOfUnits_and_principal_of_riemannRoch hRR).1

theorem reductionKeepsPrincipal_of_riemannRoch (hRR : RiemannRochAlgClosed.{0}) : ReductionKeepsPrincipal.{0} :=
  (reductionOfUnits_and_principal_of_riemannRoch hRR).2

theorem riemannRochSpaceReduction_of_riemannRoch (hRR : RiemannRochAlgClosed.{0}) : RiemannRochSpaceReductionEqualChar.{0} :=
  riemannRochSpaceReduction_of_dim_of_inclusion finrank_reductionSpan_eq (riemannRochReductionInclusion_of_reductionOfUnits (reductionOfUnits_of_riemannRoch hRR))

theorem residueDiscExpansion_of_riemannRoch (hRR : RiemannRochAlgClosed.{0}) : Api_Disc5G.{0} :=
  residueDiscExpansion_of_places_of_units (reductionOfPlaces_of_riemannRoch hRR) (reductionOfUnits_of_riemannRoch hRR)

end K
end G
end PadicSections
