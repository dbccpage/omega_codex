import Mathlib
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
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.DiscStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimate
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RegularReduction
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RegularReductionFromUnits
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.DiscProductStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.NormalisationStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.DiscProductValuations
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.DiscLemmas
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Normalisation
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimateStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RankOneStatements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.TorsionReductionStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimateMain
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.ClassRepresentation
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Semicontinuity
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.FromRiemannRoch
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionDimension.Main
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.ReduceRiemannRochSpace
import Gln.AnabelianGeometry.Foundations.Curves.TorsionInjectivity.DiscValues
import Gln.AnabelianGeometry.Foundations.Curves.TorsionInjectivity.Statements

namespace PadicSections
namespace G
namespace Z



open PadicSections.B PadicSections.V PadicSections.G.V

private theorem discParameterValueInjective_of_residueDiscsSplit (hDisc : Api_Disc5G.{0}) : DiscParameterValueInjective := by
  intro E _ O F _ _ Fb _ _ hC hk _ G hND W hW t ht hu V V' hV hV' hVW hV'W a ha hva h1 h2
  obtain ⟨io, hexp, -⟩ := hDisc E O F Fb hC hk G hND W hW t ht hu
  exact (hexp.2.2.2.2 a ha hva).2 V V' hV hV' hVW hV'W h1 h2

theorem reduction_injective_on_torsion_of_discParameter (hRR : RiemannRochAlgClosed.{0}) (hNS : NonspecialReducedPointsExist) (hPar : VanishingDiscParameterExists) :
    Api_TorsInj5G.{0} :=
  reduction_injective_on_torsion_of_kernel_estimate hNS hPar (K.torsionDiscValues_of_residueDiscExpansion (K.residueDiscExpansion_of_riemannRoch hRR))
    (discParameterValueInjective_of_residueDiscsSplit (K.residueDiscExpansion_of_riemannRoch hRR))
    (reductionKernelRep_of_semicontinuity CBaseT_base (riemannRochDimSemicontinuity_of_inclusion K.finrank_reductionSpan_eq (K.riemannRochReductionInclusion_of_reductionOfUnits (K.reductionOfUnits_of_riemannRoch hRR))))
    (reductionKernelLinearEstimate_of_reduction CBaseT_base (K.reductionOfPlaces_of_riemannRoch hRR) (K.reductionOfUnits_of_riemannRoch hRR) (K.residueDiscExpansion_of_riemannRoch hRR)
      K.finrank_reductionSpan_eq)

end Z
end G
end PadicSections
