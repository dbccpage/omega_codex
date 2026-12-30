import Gln.AnabelianGeometry.Foundations.Assembly.BaseChange.Main
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitCounting.Span
import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.ConstantTermRelation
import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.WeightedSumRelation
import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.Relation
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.SupportPart03
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalSupport.Main
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConstantTerm.Main
import Gln.AnabelianGeometry.Foundations.HarmonicAnalysis.AdelicFourier.Part01
import Gln.AnabelianGeometry.Foundations.Assembly.UnramifiedCorrespondence.Part04
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Monodromy.Landau
import Gln.AnabelianGeometry.Foundations.Algebra.Norms.Main
import Gln.AnabelianGeometry.Foundations.Algebra.SymmetricFunctions.Part01
import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.ArtinHasse
namespace PadicSections.G.FunctionFieldLanglands
open ConstantExtensionBaseChange OrbitSumCombinatorics B2 in
theorem counting_and_baseChange_of (w : FunctionFieldLFunctionRoots.WeilDifferentialExists) (x : B2.ChartPointsAndPlaces) (fb : B2.F1b) (kf : CuspFormHypothesesConjunction) (rs : RankinSelbergForAll) (o2 : HOrth2) (kc : CharacterFacts) : B2.CSup ∧ CuspidalPointCountForAll ∧ SupercuspidalPointCountForAll ∧ BaseChangeForAll := by
  obtain ⟨-, -, -, ha, g0, g, b0, c0, rr, dv, s, -, -, -, -, y, -, -, c, t, -, -, sl, -, -, hv, -, -, -, -, -, -, -, -, -, -, d, ho, sc, -⟩ := kf
  have z := Lo.zMu_holds
  have zp := hecke_constant_term_of_parts g0 g z b0 c0 adelicFourier_mean_holds fb Lo.iwasawa_holds
  have kt := baseChangeHypotheses_of_cuspForm_hypotheses w LocalSystemEquidistribution.lan_holds Lo.nrm_holds z SymmetricFunctionAlgebra.fl_holds₄ DworkTheory.artinHasseSplitting_holds s d g0 g y rr c t
  have he := hecke_properties_of_premises z subspace_moebius_sum_holds g y
  obtain ⟨-, -, re, cp, cs⟩ := baseChangeImplications_five_of_twist c t z g y
  exact ⟨cuspidal_support_holds z g0 g adelicFourier_mean_holds c0 s b0 zp c t y,
    countAtPoints_of_span kt s mem_span_of_annihilator_statement (re (heckeConstantTermRelation_of_premises z subspace_moebius_sum_holds g b0 c0 adelicFourier_mean_holds zp he) (heckeWeightedSumRelation_of_premises ha g0 c dv t he)) (cp s ho),
    countOfTypes_of_cuspidalTypes kt (spectralSupport_third_of_premises sc constant_extension_holds (localGroups_of_constantExtension constant_extension_holds) (localWeightCharacters_of_premises constant_extension_holds (localGroups_of_constantExtension constant_extension_holds)) he)
      (cs s (howe_intertwining_of_premises g sl hv)),
    baseChangeForAll_of_cuspForm_hypotheses w LocalSystemEquidistribution.lan_holds Lo.nrm_holds z SymmetricFunctionAlgebra.fl_holds₄ DworkTheory.artinHasseSplitting_holds s d sc rs o2 kc.1 g0 g y rr c t sl hv x⟩
end PadicSections.G.FunctionFieldLanglands
