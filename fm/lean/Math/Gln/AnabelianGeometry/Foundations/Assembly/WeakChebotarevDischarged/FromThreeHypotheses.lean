import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Main
import Gln.AnabelianGeometry.Foundations.Assembly.ReconstructionThirdStep.Main
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.Main
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldHomomorphisms.Global
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldHomomorphisms.Part02
import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.Main

namespace PadicSections
namespace G

theorem e0_of_open (hM : BlockM) (hT : BlockT) (hL : BlockL) : E0 :=
  e0_of_all_blocks blockK_holds blockC_holds blockH_holds hM hT hL global_block_holds kummerDatum_block_holds

theorem e0_noCheb_of_open (hM : BlockM) (hT : BlockT) (hL : BlockL) :
    LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
    ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
    ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
      B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → HE.HasStableValuationRing D ∨ HE.DegreeCondition p l D :=
  e0_of_open hM hT hL FunctionFieldChebotarev.weak_chebotarev_holds

end G
end PadicSections
