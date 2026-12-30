import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Differentials
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LefschetzNumber
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.FrameExistence
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.StrongApproximation
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.LocalMatching
import Gln.Functoriality.SmallRank.TraceFormula.TwistedClasses.HermitianSigns
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.LocalComponents
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.KernelConvolution
import Gln.Functoriality.SmallRank.TraceFormula.ConjugationProperness.DefiniteCase
import Gln.Functoriality.SmallRank.TraceFormula.ConjugationProperness.MatrixAlgebras
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Lift
import Gln.Functoriality.SmallRank.PadicGroups.LocalMatching.Main
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.TwistedUnfolding
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.CentraliserProperness
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.FinitelyManyPolynomials
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.TwistedOrbitalVanishing
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.CocompactLattices.UnitaryLattice
import Gln.Functoriality.SmallRank.AutomorphicForms.CocompactLattices.SingleCosetForms
import Gln.Functoriality.SmallRank.PadicGroups.HeckeJacquet.Multiplicativity
import Gln.Functoriality.SmallRank.PadicGroups.SphericalCriterion.StringConvexity
import Gln.Functoriality.SmallRank.PadicGroups.SphericalCriterion.Main
import Gln.Functoriality.SmallRank.PadicGroups.UnitaryIwahori.CosetCount
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.SatakeInversion
import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.Main
import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.FiniteAscent
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.AscentAndDescent
import Gln.Functoriality.SmallRank.RealGroups.UnitaryCohomology.CompactInvariance
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.Main
import Gln.Functoriality.SmallRank.PadicGroups.HeckeJacquet.UnitaryCosetCount
import Gln.Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.Main
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.TrivialCoefficients
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.ArchimedeanComponent
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.LocalJacquetLanglands

namespace UnitaryBaseChange
theorem ellipticOrbitsProper_holds : EllipticOrbitsProper := ConjugationProperness.ellipticOrbitsProper_of_cases SimpleTraceFormula.soft SimpleTraceFormula.divisionIdeleGroupProperties_holds ConjugationProperness.matrix_centralizer_proper UnitaryTorusNorm.twistedConj_on_centralizer_of_elliptic (Fn.matrixEllipticClassesFinite_of_centralizerProper ConjugationProperness.matrix_centralizer_proper) ConjugationProperness.definiteDivisionProper_holds
theorem lm : InertPointwiseMatching := LocalDoubleCosetMatching.lm_all
theorem kg : UnitarySphericalHeckeStatement := SphericalIntertwinerFunctionals.unitarySphericalHecke_of_satakeConjugacyReduction IwahoriExponentSpaces.asm mult
theorem inp (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (gl : BaseChangeAndInduction.Glob) : LocalGlobalInputs₂ :=
  ⟨soft, am, lm, mult, kg, iwahoriSpherical_generalLinear, jq' mult, trace_identity_on_genEigenspaces, finite_ascent SimpleTraceFormula.supercuspidalCoefficients_holds SimpleTraceFormula.iwahoriDoubleCosetTrace_holds SimpleTraceFormula.cone, smo, gl, SimpleTraceFormula.localJacquetLanglandsTransfer_of smo gl, unl,
    cen gl unl SimpleTraceFormula.iwahoriDoubleCosetTrace_holds, SimpleTraceFormula.supercuspidalCoefficients_holds, SimpleTraceFormula.iwahoriDoubleCosetTrace_holds, SimpleTraceFormula.cone⟩
theorem gd' : DefiniteGroupTraceIdentity := gd twistedOrbitalIntegral_eq_zero_of_reducible soft am lm ellipticOrbitsProper_holds SimpleTraceFormula.supercuspidalCoefficients_holds
theorem hp' (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (gl : BaseChangeAndInduction.Glob) (ms : RankinSelbergTheory.ArchimedeanComponentProperty) (h2 : RankinSelbergTheory.H2) (jl : SimpleTraceFormula.GlobalJacquetLanglandsTransfer) : UnitsCuspidalMultiplicityBound :=
  hp aut eulerPoincareExists_holds eulerPoincare_casimir_eigenvalue eulerPoincare_homotopic_id eulerPoincare_decomposition eulerPoincare_lefschetz_one geo ellipticOrbitsProper_holds twistedOrbitalIntegral_eq_zero_of_reducible fla soft am lm loc SimpleTraceFormula.supercuspidalCoefficients_holds smo gl ms h2 jl existsGeneralLinearSymmetricSpace_holds SimpleTraceFormula.soft SimpleTraceFormula.smoothedCuspFormsBounded₂_holds
    SimpleTraceFormula.cuspidalModelComparison_holds arc SimpleTraceFormula.AP_holds ExteriorWeightCohomology.w5 generalLinearLatticeDatum_holds
variable (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (gl : BaseChangeAndInduction.Glob) (ms : RankinSelbergTheory.ArchimedeanComponentProperty) (h2 : RankinSelbergTheory.H2) (jl : SimpleTraceFormula.GlobalJacquetLanglandsTransfer)
include smo gl ms h2 jl
theorem final_of (d : AbstractDescentMultiplicity) : UnitaryBaseChangeAscent ∧ UnitaryBaseChangeDescent ∧ Mult1U :=
  DefiniteUnitaryForms₃.final ⟨abstract_ascent, d, inp smo gl, hp' smo gl ms h2 jl, gd', ida, count soft, landB, exf⟩
theorem clozelU_of (d : AbstractDescentMultiplicity) : ClozelU :=
  clozelU abstract_ascent d (inp smo gl) (hp' smo gl ms h2 jl) gd' ida (count soft) landM loc
theorem uliftK_of (g : UnitaryGroupSideStatement) : ULiftK := uliftK abstract_ascent (inp smo gl) (hp' smo gl ms h2 jl) g ida (count soft) landM loc
end UnitaryBaseChange
