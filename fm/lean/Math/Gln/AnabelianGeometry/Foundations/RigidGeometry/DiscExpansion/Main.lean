import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.Defs
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.Existence
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibrePoles.PointsOverDiscs
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.EchelonFormOfPoints
import Gln.AnabelianGeometry.Foundations.Curves.GapCount.PolarFunctionsStatement
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.MaximumPrinciple
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.FinitelyManyGaps
import Gln.AnabelianGeometry.Foundations.Curves.GapCount.OrdersOnDiscs
import Gln.AnabelianGeometry.Foundations.Curves.GapCount.RiemannRochDimension
import Gln.AnabelianGeometry.Foundations.Curves.PivotFunctions.Main
import Gln.AnabelianGeometry.Foundations.Curves.GapCount.PolarFunctions
import Gln.AnabelianGeometry.Foundations.Curves.GapCount.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.Multiplication
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.Residues
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.PoleLocation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.Decomposition
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.MaximumPrinciple
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.Part01
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.Main

namespace PadicSections.G.LocalCurveModels

theorem D1_holds (h0 : M0) (h1 : M1) (h2 : M2) (h3 : M3) (h4 : M4) (h9 : M9)
    (hCn : ModelConstantsStatement) (hL0 : L0) (hN1 : N1) (hW1 : W1) (hND : NoDefect₂) (hAx : PadicSections.G.SectionDatumSenTheory.AxLemma₄) : D1 :=
  have hPts : PointsOverDiscs := pointsOverDiscs_of_modelConstants h1 h2 hCn
  have hMx : MaximumPrincipleOffDiscs := maximumPrincipleOffDiscs_isAwayFromConstantTerms hL0 h1 h2 h4
  have hFin : FinitelyManyGaps := finitelyManyGaps_holds hL0 h1 h2 h3
  have hCe : DiscOrdersSumDegree := discOrdersSumDegree_isAwayFromConstantTerms hND h1
  have hECT : GenusLeNumberOfGaps := genusLeNumberOfGaps_isAwayFromConstantTerms hL0 hCe poleSpaceDimensionBound_holds (pivotIsLeadingPivot_holds hL0 h1 h2 h3 hCe)
  have hLf : PivotLiftGivenPoints := pivotLiftGivenPoints_isAwayFromConstantTerms (pivotMaximumPrinciple_isAwayFromConstantTerms hL0 hMx) hFin hECT (polarFunctionsGivenPoints_holds hL0 h1 h2 hAx)
  have hKr : ExistsGapPolarDatum := existsGapPolarDatum_of4 hPts (gapsGivenPoints_isAwayFromConstantTerms hL0 hFin hLf) (expansionMultiplicative_isAwayFromConstantTerms hL0)
    (residueSumGivenPoints_isAwayFromConstantTerms (polesAtDiscCenters_isAwayFromConstantTerms hL0 h2)) (regularOffDiscsEchelonExpansion_isAwayFromConstantTerms hL0 hMx) (echelonSumRegularOffDiscs_isAwayFromConstantTerms hL0 h2)
  D1_of (existsDiscExpansion_holds h0 h1 h2 h3 h9 hCn hL0 hAx) hPts hKr (discExpansionEmbeddingProperty_of_parts h1 h2 h3 hCn h4 hN1 hW1)

end PadicSections.G.LocalCurveModels
