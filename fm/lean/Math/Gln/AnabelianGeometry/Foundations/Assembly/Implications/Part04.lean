import Gln.AnabelianGeometry.Foundations.AbelianVarieties.QuotientPigeonhole.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaNetRationality.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.Main
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.GaloisBehaviour
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.ClosedFieldCriterion
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ProductSections.Main
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.Main02
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Homomorphisms.RationalSubgroup
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EndomorphismSemisimplicity.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Rigidity.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.Main
import Gln.AnabelianGeometry.Foundations.Heights.HeightPairing.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleSimilitude.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MaximalIsotropicSubspaces.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionMatrices.Main
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.ZarhinTrick.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinTrick.Main
import Gln.AnabelianGeometry.Foundations.Algebra.SemisimpleMatrixAlgebras.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Difference
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinTheorem.Main
import Gln.AnabelianGeometry.Foundations.Lattices.PositiveDefinite.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisActionOnSections.Main
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.ZarhinTrick.MatrixExists
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Homomorphisms.Basic
import Gln.AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.FromSymmetricBilinear
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.ParallelogramLaw
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.PushforwardExistence
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.GenericReduction
import Gln.AnabelianGeometry.Foundations.Assembly.Hypotheses.Conjunction

theorem PadicSections.G.AssembledImplicationsFourth.holds : PadicSections.G.HypothesisConjunction.TheoremConjunctionFourth :=
  ⟨PadicSections.G.ThetaVarieties.posDefQuadraticPadicRankStatement_holds,
    PadicSections.G.ThetaVarieties.tk2_holds,
    PadicSections.G.ThetaVarieties.zarhinTrick_Tk_holds,
    PadicSections.G.ThetaVarieties.ac_of,
    PadicSections.G.ThetaVarieties.thetaNetRationality_of,
    PadicSections.G.ThetaVarieties.rationalPlaceClosedFieldCriterion_of,
    PadicSections.G.ThetaVarieties.quadratic_Qb_holds,
    PadicSections.G.ThetaVarieties.rationalDivisorDifference_holds,
    PadicSections.G.FunctionFieldLFunctionRoots₂.genericConstantReduction_holds,
    PadicSections.G.ZarhinThetaJacobians.existsTorsionBasisWithWeilPairing_of,
    PadicSections.G.ZarhinThetaJacobians.tateCommutantStatement_of_weilPairing_basis,
    PadicSections.G.ZarhinTrickAssembly.zKa_of,
    PadicSections.G.ZarhinThetaJacobians.zKm_of,
    PadicSections.G.ZarhinThetaJacobians.infinitelyManyLevelsIsomorphic_of,
    PadicSections.G.ZarhinThetaJacobians.finite_equations_cut_out_level_images,
    PadicSections.G.GaloisBehaviour.dG_of,
    PadicSections.G.ZarhinThetaJacobians.f2_of,
    PadicSections.G.ZarhinThetaJacobians.s4_of,
    PadicSections.G.ZarhinThetaJacobians.equivariantPointedMapAdditive_of,
    PadicSections.G.ZarhinThetaJacobians.endomorphism_semisimplicity_of,
    PadicSections.G.ZarhinThetaJacobians.semisimpleAlgebraCase_holds,
    PadicSections.G.HomAdjointConclusion.heightPairing_of_height_properties,
    PadicSections.G.ZarhinThetaJacobians.s5_of,
    PadicSections.G.ZarhinThetaJacobians.rk_of,
    PadicSections.G.HomTorsionPoints.h0_of,
    PadicSections.G.ZarhinThetaJacobians.torsionMapsHaveIntegralMatrices_holds,
    PadicSections.G.ZarhinThetaJacobians.automorphismMatrixIsSimilitude_of,
    PadicSections.G.ZarhinThetaJacobians.exists_divisor_pushforward,
    PadicSections.G.ZarhinThetaJacobians.quadratic_of_parallelogram_law_holds,
    PadicSections.G.HomClosureProperties.homClosedUnderOperations_holds,
    PadicSections.G.Products₂.c0,
    PadicSections.G.Products₂.nt,
    PadicSections.G.Products₂.s0a,
    PadicSections.G.Products₂.s0b,
    PadicSections.G.Products₂.s0c,
    PadicSections.G.Products₂.s0d,
    PadicSections.G.Products₂.dv,
    PadicSections.G.Products₂.ds,
    PadicSections.G.Products₂.s2,
    PadicSections.G.Products₂.s3,
    PadicSections.G.Products₂.ps,
    PadicSections.G.Products₂.cn,
    PadicSections.G.Products₂.s1,
    PadicSections.G.Products₂.thetaProductStatement_holds⟩
