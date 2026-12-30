import Gln.AbcConjecture.NumberFields.Torelli.Curve.Assembly
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Meromorphic.Pushforward
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Analysis.Pullback
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Analysis.PullbackIntegral
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Osgood
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Analysis.SeveralVariables
import Gln.AbcConjecture.NumberFields.Torelli.Curve.FamilyZeroSums
import Gln.AbcConjecture.NumberFields.Torelli.Curve.RiemannRoch.PointDivisors
import Gln.AbcConjecture.NumberFields.Torelli.Curve.RiemannRoch.AvoidTranslates
import Gln.AbcConjecture.NumberFields.Torelli.Curve.RiemannRoch.Places
import Gln.AbcConjecture.NumberFields.Torelli.Curve.RiemannRoch.Theorem
import Gln.AbcConjecture.NumberFields.Torelli.Curve.RiemannRoch.Degree
import Gln.AbcConjecture.NumberFields.Torelli.Curve.RiemannRoch.DivisorClasses
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Sys
import Gln.AbcConjecture.NumberFields.Torelli.Curve.RiemannRoch.Descent
import Gln.AbcConjecture.NumberFields.Torelli.Curve.RiemannRoch.Martens
import Gln.AbcConjecture.NumberFields.Torelli.Curve.CurvesInTori.LatticeOperatorTrace
import Gln.AbcConjecture.NumberFields.Torelli.Curve.CurvesInTori.LatticeIdempotents
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Analysis.Stokes
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Analysis.IntegrationByParts
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Meromorphic.Fibres
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Analysis.LogarithmicPoles
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Analysis.Green
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Analysis.DirichletIntegral
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Meromorphic.Field
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Sections.Level
import Gln.AbcConjecture.NumberFields.Torelli.Curve.CurvesInTori.LocalLifts
import Gln.AbcConjecture.NumberFields.Torelli.Curve.CurvesInTori.Lift
import Gln.AbcConjecture.NumberFields.Torelli.Curve.CurvesInTori.Embedded
import Gln.AbcConjecture.NumberFields.Torelli.Curve.CurvesInTori.CurveClass
import Gln.AbcConjecture.NumberFields.Torelli.Curve.CurvesInTori.MinimalInFactor
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Sections.Zeros
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Sections.LogNorm
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Sections.LogDerivative
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Meromorphic.Automorphisms
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Meromorphic.EnoughFunctions
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Meromorphic.MittagLefflerForms
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Meromorphic.MittagLefflerFunctions
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Meromorphic.Sheets
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Meromorphic.PolarParts
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Analysis.LocalDolbeault
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Analysis.Poisson
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Sections.ResidueSum
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Sections.NearbyZeros
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Sections.LocalZeroSum
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Sections.ZeroSum
import Gln.AbcConjecture.NumberFields.Torelli.Curve.MinimalClass.Cycles
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Sections.SimpleZeros
import Gln.AbcConjecture.NumberFields.Torelli.Curve.MinimalClass.ThetaVanishing
import Gln.AbcConjecture.NumberFields.Torelli.Curve.MinimalClass.ThetaZeros
import Gln.AbcConjecture.NumberFields.Torelli.Curve.MinimalClass.RiemannConstant
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Sections.AbelProductsTranslates
import Gln.AbcConjecture.NumberFields.Torelli.Curve.MinimalClass.CanonicalDivisors
import Gln.AbcConjecture.NumberFields.Torelli.Curve.MinimalClass.AbelTheorem
import Gln.AbcConjecture.NumberFields.Torelli.Curve.CurvesInTori.Hodge
import Gln.AbcConjecture.NumberFields.Torelli.Curve.MinimalClass.ClassicalTheory
import Gln.AbcConjecture.NumberFields.Torelli.Curve.MinimalClass.Albanese
import Gln.AbcConjecture.NumberFields.Torelli.Curve.MinimalClass.RiemannTorelli
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Hyperelliptic.SymmetricPosition
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Hyperelliptic.Involution
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Hyperelliptic.TwoSimplePoles
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Hyperelliptic.EvenFunctions
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Hyperelliptic.DoubleCover
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Analysis.EnergyBound

namespace AbcNumberFields.Torelli

theorem curveStages : CurveStages :=
  ⟨@pushforwardLemmas_holds, @surfaceIsoLemmas_holds, @surfaceIsoIntegralLemmas_holds, @osgoodLemmas_holds, @parameterLemmas_holds, @discSumLemmas_holds,
    @multisetDivisorLemmas_holds, @avoidanceLemmas_holds, @functionFieldPlaceLemmas_holds, @riemannRochLemmas_holds, @divisorDegreeLemmas_holds, @divisorClassLemmas_holds,
    @curve_lemma1, @classSystemDescentLemmas_holds, @martensLemmas_holds, @traceAmGmLemmas_holds, @orthogonalIdempotentLemmas_holds, @surfaceStokesLemmas_holds,
    @integrationByPartsLemmas_holds, @surfaceFibreLemmas_holds, @logSingularFunctionLemmas_holds, @greenFormulaLemmas_holds, @dirichletIntegralLemmas_holds, @functionFieldExistenceLemmas_holds,
    @thetaLevelLemmas_holds, @curveLocalLiftLemmas_holds, @curveLiftLemmas_holds, @curveEmbeddingLemmas_holds, @curveClassLemmas_holds, @minimalCurveRestrictionLemmas_holds,
    @sectionZerosLemmas_holds, @logNormSectionLemmas_holds, @logDerivFunctionLemmas_holds, @functionFieldValueLemmas_holds, @enoughFunctionsLemmas_holds, @mittagLefflerFormLemmas_holds,
    @mittagLefflerFunctionLemmas_holds, @sheetSeparationLemmas_holds, @polarPartLemmas_holds, @localDelBarSolutionLemmas_holds, @surfacePoissonLemmas_holds, @residueSumLemmas_holds,
    @zeroContinuationLemmas_holds, @localZeroSumLemmas_holds, @curveZeroSumLemmas_holds, @curveSplittingLemmas_holds, @curveSimpleLemmas_holds, @riemannVanishingLemmas_holds,
    @riemannConstantLemmas_holds, @allHolomorphicFormsLemmas_holds, @abelSufficiencyLemmas_holds, @canonicalDivisorLemmas_holds, @abelTheoremLemmas_holds, @curveHodgeLemmas_holds,
    @oneCurveLemmas_holds, @albaneseLemmas_holds, @riemannTorelliLemmas_holds, @curveSymmetryLemmas_holds, @curveInvolutionLemmas_holds, @involutionOddLemmas_holds,
    @involutionEvenLemmas_holds, @hyperellipticLemmas_holds, @energyBoundLemmas_holds⟩

instance uptoEnergy : UptoEnergy := curveStages.all

end AbcNumberFields.Torelli
