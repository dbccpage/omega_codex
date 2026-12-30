import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.IndependenceOfExtension
import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.Part01
import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.Closure
import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.Part02
import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.HeckeKernels.KernelTrace
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.LocalGroups
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Places
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.LocalCharacters
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.TwoLegs
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.TwistedFrobenius
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.Part05
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.Part06
import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.Part02
import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.LatticeSum
import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.Decomposition
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.TestFunctionPair
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.Part07
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.RegularElements
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.UnitDescent
import Gln.AnabelianGeometry.Foundations.TraceFormula.TwistedConjugacy.TwistMap
import Gln.AnabelianGeometry.Foundations.TraceFormula.NormMap.NormClasses
import Gln.AnabelianGeometry.Foundations.TraceFormula.NormMap.Part03
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Degrees
import Gln.AnabelianGeometry.Foundations.TraceFormula.NormMap.Vanishing
import Gln.AnabelianGeometry.Foundations.TraceFormula.NormMap.HasseNormPrinciple
import Gln.AnabelianGeometry.Foundations.TraceFormula.NormMap.NormUpToConstant
import Gln.AnabelianGeometry.Foundations.TraceFormula.NormMap.Part02
import Gln.AnabelianGeometry.Foundations.TraceFormula.NormMap.Part01
import Gln.AnabelianGeometry.Foundations.TraceFormula.TwistedConjugacy.Part01
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.Finiteness
import Gln.AnabelianGeometry.Foundations.TraceFormula.GeometricSide.BoundedPoles
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.Part01
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.Part02
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.Part03
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.Part04
import Gln.AnabelianGeometry.Foundations.TraceFormula.GeometricSide.Volume
import Gln.AnabelianGeometry.Foundations.TraceFormula.GeometricSide.TwistedConjugationAction
import Gln.AnabelianGeometry.Foundations.TraceFormula.GeometricSide.Part01
import Gln.AnabelianGeometry.Foundations.TraceFormula.GeometricSide.Part02
import Gln.AnabelianGeometry.Foundations.TraceFormula.GeometricSide.NormClassComparison
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.LinearFormExtension
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.ExtensionCoordinates
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.Index
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.PolynomialFamilies
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics

theorem kb_of_e0_he (e : E0) (h : TwoPlaceOperatorRelation) : BaseChangeAuxiliaryClaim :=
  heckeKernelTrace_of_traceFormula e (localGroups_of_constantExtension e) (divisor_pullback_of_constantExtension e) (localWeightCharacters_of_premises e (localGroups_of_constantExtension e)) h (spectralTwoLegs_of_premises e (localGroups_of_constantExtension e) h) (spectralTwistedFrobenius_of_premises e)
theorem la_of_e0_br_nc_re_of_fl_fq (e : E0) (b : ClosureApproximationDescent) (n : TwistedClassNorms) (r : AdjoinRingOverPlace) (o : OrbitalSumFiniteness) (f : SymmetricFunctionAlgebra.PosetMoebiusVanishing) (m : MoebiusInversionSemilinear) (q : SubspaceSumOverFiniteField) (s : OrbitSumFreeComplement) : LA :=
  orbitalIntegral_lattice_comparison_of_premises e b n o s (orbitalIntegral_regular_lemma_of_premises e b n r) (latticeCounting_lemma_of_premises e b n q) (latticeSum_of_moebius_inversion e b n f m (latticeCounting_lemma_of_premises e b n q)) (latticeDecomposition_of_premises e b n r (matrixToTensorAlgebra_of_premises e b n))
theorem lu_of_nrm_e0_br_nc (l : Lo.Nrm) (e : E0) (b : ClosureApproximationDescent) (n : TwistedClassNorms) : LocalUnitCountComparison :=
  orbitalIntegral_unit_lemma_of_unitDescent e b n constantExtensionRegularElements_holds (twistedInvariantModuleDescent_of_localNorm l (hilbertNinetyModulo_of_norm l))

theorem baseChangeImplications_one_of_norm : LocalSystemEquidistribution.Lan → Lo.Nrm → TwistedNormImplications := fun a l =>
  ⟨divisor_pullback_of_constantExtension, localGroups_of_constantExtension, norm_conjugacy_classes, fun e => normMap_third_lemma_of_premises e a constantExtension_degrees_holds baseChangeNormClaim_holds, fun e f p => hasseNormPrinciple_of_premises e f p (normUpToConstant_of_premises e (hilbertNinetyModulo_of_norm l)),
    fun e b n => localGlobalNormPrinciple_of_premises e b (norm_conjugacy_classes e) (baseChangeNormThirdClaim_of_hasseNormPrinciple e n), fun l e b n => twistedConjugacy_of_hilbertNinety e b n constantExtensionRegularElements_holds (hilbertNinetyModulo_of_norm l),
    fun _ e b n _ => orbitalIntegralFiniteness_of_premises e b n constantExtensionRegularElements_holds, supportedCharpolySet_of_premises⟩
theorem baseChangeImplications_two_holds : LocalMatchingImplications := fun l e b n o t =>
  ⟨orbitalIntegral_zeroth_lemma_of_norm l e b n o t, orbitalIntegral_first_lemma_of_premises e b n constantExtensionRegularElements_holds o (lu_of_nrm_e0_br_nc l e b n), orbitalIntegral_second_lemma_of_norm l e b n o t,
    fun f m q s => orbitalIntegral_third_lemma_of_premises e b n constantExtensionRegularElements_holds (lu_of_nrm_e0_br_nc l e b n) (la_of_e0_br_nc_re_of_fl_fq e b n constantExtensionRegularElements_holds o f m q s) (orbitalIntegral_regular_lemma_of_premises e b n constantExtensionRegularElements_holds)⟩
theorem baseChangeImplications_three_holds : TraceComparisonImplications :=
  ⟨fun g v p e b n o f => classSumVolumeFactorization_of_premises e b n v p (divisor_pullback_of_constantExtension e) o (classSumOverCentralizer_of_premises e b n g f) (geometricSide_lemma_one e b n constantExtensionRegularElements_holds (matrixToTensorAlgebra_of_premises e b n) o) (geometricSide_lemma_two e b n), twistedTraceComparison_of_premises⟩
theorem baseChangeImplications_nine_holds : DescentImplications :=
  ⟨hilbertNinetyModulo_of_norm, twistedInvariantModuleDescent_of_localNorm, fun e b n r => ⟨twistedConjugacy_of_hilbertNinety e b n r, orbitalIntegralFiniteness_of_premises e b n r, orbitalIntegral_unit_lemma_of_unitDescent e b n r, orbitalIntegral_first_lemma_of_premises e b n r,
    la_of_e0_br_nc_re_of_fl_fq e b n r, orbitalIntegral_regular_lemma_of_premises e b n r, orbitalIntegral_third_lemma_of_premises e b n r⟩, linearFormExtension_of_premises, extensionCoordinates_of_hermiteNormalForm, moduleIndexDegree_of_constantExtension, polynomialFamilies_of_premises⟩
theorem geometricSideImplications_holds : GeometricSideImplications := fun e b n =>
  ⟨classSumOverCentralizer_of_premises e b n, geometricSide_lemma_two e b n, matrixToTensorAlgebra_of_premises e b n, geometricSide_lemma_one e b n, classSumVolumeFactorization_of_premises e b n, latticeCounting_lemma_of_premises e b n, latticeSum_of_moebius_inversion e b n, latticeDecomposition_of_premises e b n, orbitalIntegral_lattice_comparison_of_premises e b n⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
