import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.IndependenceOfExtension
import Gln.AnabelianGeometry.Foundations.Assembly.BaseChange.Part03
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitCounting.Volume
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitCounting.ProductCardinality
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.SupportPart03
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Basic
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.LocalGroups
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.LocalCharacters
import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.HeckeKernels.Eigenvalues
import Gln.AnabelianGeometry.Foundations.Combinatorics.SubmoduleMobius.SubspaceSum
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalTypes.HoweIntertwining
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics

theorem baseChangeHypotheses_of_cuspForm_hypotheses : FunctionFieldLFunctionRoots.WeilDifferentialExists → LocalSystemEquidistribution.Lan → Lo.Nrm → Lo.ZMu → SymmetricFunctionAlgebra.PosetMoebiusVanishing → DworkTheory.ArtinHasseSplitting → CuspFormsFiniteSupport → Diag →
    B2.G0 → B2.G1 → B2.LocalZetaHeckeIdentity → B2.RiemannRochForAdelicFamily → B2.FiniteCuspDataOfLevel → B2.CuspFormTwistsAndAdjoints → BaseChangeHypotheses₂ :=
  kt_of_nrm_fl_ah_fSup_diag volume_identity restrictedProductOrbitSum_holds
theorem baseChangeForAll_of_cuspForm_hypotheses : FunctionFieldLFunctionRoots.WeilDifferentialExists → LocalSystemEquidistribution.Lan → Lo.Nrm → Lo.ZMu → SymmetricFunctionAlgebra.PosetMoebiusVanishing → DworkTheory.ArtinHasseSplitting → CuspFormsFiniteSupport → Diag → ScC → RankinSelbergForAll → HOrth2 → ProductFormulaTraceTheory.Rec →
    B2.G0 → B2.G1 → B2.LocalZetaHeckeIdentity → B2.RiemannRochForAdelicFamily → B2.FiniteCuspDataOfLevel → B2.CuspFormTwistsAndAdjoints → B2.ScL → B2.HoweMeanOnPartOfBadSet → B2.ChartPointsAndPlaces → PadicSections.G.FunctionFieldLanglands.BaseChangeForAll :=
  fun w la l z fl ah s d sc r o rc g0 g y rr c t sl hv x =>
    base_change_of_reciprocity (baseChangeHypotheses_of_cuspForm_hypotheses w la l z fl ah s d g0 g y rr c t)
      (spectralSupport_third_of_premises sc constant_extension_holds (localGroups_of_constantExtension constant_extension_holds) (localWeightCharacters_of_premises constant_extension_holds (localGroups_of_constantExtension constant_extension_holds)) (hecke_properties_of_premises z subspace_moebius_sum_holds g y))
      ((baseChangeImplications_five_of_twist c t z g y).2.2.2.2 s (howe_intertwining_of_premises g sl hv)) r o x rc
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
