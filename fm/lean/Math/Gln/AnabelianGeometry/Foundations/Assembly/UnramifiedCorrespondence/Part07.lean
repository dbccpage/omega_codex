import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Chebotarev.Main02
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Chebotarev.Average
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TwistClasses.Representatives
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LocalSystems.Induction
import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.Main
namespace PadicSections.G.FunctionFieldLanglands
theorem mergeForAll_and_chebotarev_holds : HCh ∧ HAv ∧ MergeForAll ∧ ConjugateInductionRestriction ∧ WeakChebotarevFunctionField := ⟨hCh_holds, hAv_holds, mergeForAll_holds, xInd_holds, FunctionFieldChebotarev.weak_chebotarev_holds⟩
end PadicSections.G.FunctionFieldLanglands
