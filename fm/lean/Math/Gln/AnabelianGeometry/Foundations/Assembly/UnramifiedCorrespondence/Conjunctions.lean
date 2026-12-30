import Gln.AnabelianGeometry.Foundations.Assembly.UnramifiedCorrespondence.HigherDimensionalDefs
import Gln.AnabelianGeometry.Foundations.Assembly.UnramifiedCorrespondence.Part03
import Gln.AnabelianGeometry.Foundations.Assembly.UnramifiedCorrespondence.Part04
import Gln.AnabelianGeometry.Foundations.TraceFormula.TraceSpans.Main
import Gln.AnabelianGeometry.Foundations.TraceFormula.TraceSpans.Part05
import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.Main
import Gln.AnabelianGeometry.Foundations.TraceFormula.SatakeMatching.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterTwists.Main
import Gln.AnabelianGeometry.Foundations.TraceFormula.SatakeMatching.Part05
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.Main
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.CentralCharacter
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalMatching.Part01
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalMatching.Part06
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.SlopeDecomposition.Part01
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.TraceDivisibility.StatementKey
import Gln.AnabelianGeometry.Foundations.FieldTheory.Embeddings.PadicComplexIsomorphism
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Induction.InducedMatrices
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.CharacteristicPolynomial.Powers
namespace PadicSections.G.FunctionFieldLanglands
def FunctionalEquationConjunction : Prop := FunctionalEquationFrameImplication ∧ J6e ∧ BoundedDegreeExtensionImplication ∧ FrobeniusStableSystemExtends
def DworkConjunction : Prop := DworkTheory.D2 ∧ DworkTheory.D3 ∧ DworkTheory.D4 ∧ J8a ∧ J8b ∧ J8c ∧ J8d ∧ ProductFormulaTraceTheory.FieldOfCoverExists ∧ RationalPointSumClosure
theorem unramified_conjunction_of (J : FunctionalEquationConjunction) (D : DworkConjunction) (g : J6a) (ks : CurveSystemFacts) (pr : VirtualProductForAll) (bg : TestCharactersExist) (kf : CuspFormHypothesesConjunction) (rs : RankinSelbergForAll) (o2 : HOrth2) (cl : CuspidalClosureForAll) (cs : B2.CSup)
    (cp : CuspidalPointCountForAll) (cn : SupercuspidalPointCountForAll) (bc : BaseChangeForAll) (kc : CharacterFacts) (pf : UniformProductFormulaForAll) (br : ProductFormulaTraceTheory.B1) : URv ∧ SpanForAll ∧ ConverseTheoremForAll ∧ HAllP := by
  obtain ⟨d2, d3, d4, a, b, c, d, di, rk⟩ := D
  exact joinU ke_holds₃ ks kf localAlgebraFacts_holds kc pr bg rs o2 cl cs cp cn bc pf d2 d3 d4 key_holds padic_complex_isomorphism_holds br di inducedMatrices_holds
    rk cyclotomicCharZPow_holds j4w_holds j4z_holds j4m_holds j4s_holds j4a_holds j4t_holds g
    converseTheoremTwists_holds j6c_holds J.1 J.2.1 converseTheoremImplication_holds isomorphismImplication_holds j7_holds a b c d
theorem langlands_of_conjunctions (H : HigherDimensionalFacts) (J : FunctionalEquationConjunction) (D : DworkConjunction) (g : J6a) (n : J9c) (ks : CurveSystemFacts) (pr : VirtualProductForAll) (bg : TestCharactersExist) (kf : CuspFormHypothesesConjunction) (rs : RankinSelbergForAll) (o2 : HOrth2) (cl : CuspidalClosureForAll)
    (cs : B2.CSup) (cp : CuspidalPointCountForAll) (cn : SupercuspidalPointCountForAll) (bc : BaseChangeForAll) (kc : CharacterFacts) (pf : UniformProductFormulaForAll) (br : ProductFormulaTraceTheory.B1) : LanglandsCorrespondenceForAll := by
  obtain ⟨-, sp, cv, ap⟩ := unramified_conjunction_of J D g ks pr bg kf rs o2 cl cs cp cn bc kc pf br
  exact langlandsCorrespondenceForAll_of padic_complex_isomorphism_holds ke_holds₃ ks J.2.2.2 H.2.2.2.2.2.1 rs o2 cl sp cv ap J.2.2.1 n
end PadicSections.G.FunctionFieldLanglands
