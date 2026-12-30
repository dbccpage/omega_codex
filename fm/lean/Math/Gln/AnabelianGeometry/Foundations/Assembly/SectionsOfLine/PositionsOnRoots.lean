import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.PositionsOnRoots
import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.PuncturedLine

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

def GroupAuxiliaryProposition : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)) (s : HE.GK K →* RingAut (MarkedLineTower l a)), IsPuncturedLineSection l a s → ∀ S, IsUnramifiedSectionOutside l a s S →
  ∀ (V : Type) [AddCommGroup V] [Module ℚ_[l] V] (D : Pos l (kF (K := K) p) (HE.Cl K) (MarkedLineTower l a) V), Rds p l a s D → D.ClassTypesOnRoots
def FaithfulCocycleCriterionReduction : Prop := AuxiliaryStatementOne → GraphDichotomyOnOpenSubgroup → SectionKeepingSubfield → GroupAuxiliaryProposition

structure PositionsOnRootsHypotheses : Prop where
  dk1 : DeckMapsOnRoots
  tw2 : TwoConstantCuspsClassZero
  cg : CgOf
  cd : ClassesAtCuspDichotomyReduction
  cr : FaithfulCocycleCriterionReduction

theorem sectionPositionsOnRoots_of_hypotheses (L : PositionsOnRootsHypotheses) (hRd : SingleSingularTerm) (hTq : AuxiliaryStatementOne) (hH : GraphDichotomyOnOpenSubgroup) (hPs : SectionKeepingSubfield) : SectionPositionsOnRoots ∧ AuxiliaryStatementTen ∧ GroupAuxiliaryProposition :=
  ⟨L.cg L.dk1 hRd L.tw2, L.cd (L.cg L.dk1 hRd L.tw2), L.cr hTq hH hPs⟩

end PuncturedLineSections
end G
end PadicSections
