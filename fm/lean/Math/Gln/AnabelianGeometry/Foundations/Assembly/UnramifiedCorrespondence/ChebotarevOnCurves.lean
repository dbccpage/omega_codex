import Gln.AnabelianGeometry.Foundations.Assembly.UnramifiedCorrespondence.HigherDimensionalFromPushforward
import Gln.AnabelianGeometry.Foundations.Assembly.UnramifiedCorrespondence.Pushforward
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionSpreading.Main
import Gln.AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.Main
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.Main
import Gln.AnabelianGeometry.Foundations.TraceFormula.CocycleTrace.Main
import Gln.AnabelianGeometry.Foundations.TraceFormula.FrobeniusTrace.Part03
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main02
namespace PadicSections.G.FunctionFieldLanglands
namespace LocalSystemEquidistribution
open PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory (cocycleTrace_holds frobeniusTrace_two_of_fundamentalIdentity)
theorem tm_holds₅ : LocalSystemEquidistribution.TM := TM_of_TM_of_T2 cocycleTrace_holds (frobeniusTrace_two_of_fundamentalIdentity fundamentalIdentity_holds)
theorem pushforward_and_res_holds : PushforwardRelDimOne ∧ Res := pushforward_and_res_of goodReductionSpreading_holds pts_holds zFg_holds tm_holds₅ smooth_factoriality_holds
theorem pushforward_holds : PushforwardRelDimOne := pushforward_and_res_holds.1
theorem higherDimensionalFacts_holds : HigherDimensionalFacts := higherDimensionalFacts_of pushforward_and_res_holds.1 pushforward_and_res_holds.2
theorem weightZeroRankOne_holds : WeightZeroRankOne := higherDimensionalFacts_holds.2.2.2.2.1
theorem realC_holds : RealC := higherDimensionalFacts_holds.2.2.2.2.2.1
theorem mean_holds : Mean := higherDimensionalFacts_holds.2.2.2.2.2.2.1
theorem chebotarev_equidistribution_holds : ChebotarevPositiveProportion := higherDimensionalFacts_holds.2.2.2.2.2.2.2.1
theorem cheb_holds : Cheb := higherDimensionalFacts_holds.2.2.2.2.2.2.2.2.1
theorem nrm_holds : LocalSystemEquidistribution.Nrm := higherDimensionalFacts_holds.2.2.2.2.2.2.2.2.2.1
theorem rPush_holds : RPush := higherDimensionalFacts_holds.2.2.2.2.2.2.2.2.2.2.1
theorem kep_holds₂ : Kep := higherDimensionalFacts_holds.2.2.2.2.2.2.2.2.2.2.2.1
theorem clf_holds₃ : Clf := higherDimensionalFacts_holds.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem rig_holds : Rig := higherDimensionalFacts_holds.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem det_holds : Det := det_of weightZeroRankOne_holds
theorem real_holds : LocalSystemEquidistribution.Real := real_of pts_holds pushforward_holds pushforward_and_res_holds.2 realC_holds weightZeroRankOne_holds
theorem gap_holds : Gap := gap_of pts_holds pushforward_holds
theorem chebotarev_curve_holds : ChebotarevOnCurve₂ := chebotarev_curve_of_chebotarev cheb_holds
end LocalSystemEquidistribution
end PadicSections.G.FunctionFieldLanglands
