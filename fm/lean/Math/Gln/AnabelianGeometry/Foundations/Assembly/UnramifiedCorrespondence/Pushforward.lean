import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.RelativeCurve
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.RestrictionToFibre
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BranchLocusPurity.Main
import Gln.AnabelianGeometry.Foundations.Valuations.FormalArcs.Main
namespace PadicSections.G.FunctionFieldLanglands
open LocalSystemEquidistribution in
theorem pushforward_and_res_of (s : GoodReductionAtUnitConstants) (p : Pts) (z : ZFg) (t : LocalSystemEquidistribution.TM) (lp : HeightOnePrimesLocallyPrincipal) : PushforwardRelDimOne ∧ Res :=
  ⟨relativeCurve_pushforward_of s (specialization_of_goodReductionAtUnitConstants s) p z t (branchLocusPurity_of_smooth_factoriality lp) arc_holds, res_of s (specialization_of_goodReductionAtUnitConstants s) p arc_holds⟩
end PadicSections.G.FunctionFieldLanglands
