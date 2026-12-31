import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.ConjugateFirst
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.Index
import Gln.AnabelianGeometry.Foundations.FieldTheory.FiniteConstants.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Statement

noncomputable section

namespace PadicSections
namespace G

theorem levelZeroConjLeftStable_holds : LevelZeroConjLeftStable := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 he1 g x c hgx
  have hL : CIsLevel (p := p) (l := l) D m (D.Km m).fixingSubgroup (HE.CkP p D) := Or.inr ⟨rfl, rfl⟩
  have hi := HE.generalLevelSubgroupIndex_of_constantsFinite ConjugationAuxiliaryProofs.algebraicConstantsFinite_holds p l hl hpl ka K hK D hR io ch hKo m t ht
    htc _ _ hL
  exact HE.partnerConjLeftStableAtLevel_holds p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 _ _ hL hi
    (g : HE.GK K) x hgx (c : HE.GK K) c.2

end G
end PadicSections

end
