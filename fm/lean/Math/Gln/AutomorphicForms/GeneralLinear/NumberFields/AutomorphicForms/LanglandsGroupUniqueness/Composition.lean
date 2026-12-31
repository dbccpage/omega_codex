import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas
import Gln.GaussianModel.Foundations.Motives.Arithmetic.GaloisFrobenius

open NumberField
open GaussianFoundations.Motives (GalQ)

namespace GeneralLinearForms.Unique

theorem part_one (h4 : St_match) (h6 : St_classes) (h42 : ModelComparisonOverNumberField) (M M' : Model) (E : Type) [Field E] [NumberField E] (c : ModelCorollaries.Statement.Claims E)
    (Λ : LanglandsGroupTheory.Labels M.N E) (Λ' : LanglandsGroupTheory.Labels M'.N E) : SameClasses (M.IsFrobeniusPhase Λ) (M'.IsFrobeniusPhase Λ') := by
  have k (M : Model) (Λ : LanglandsGroupTheory.Labels M.N E) : CompactSpace ↥(Λ.group ⊓ M.Z.ker) :=
    isCompact_iff_compactSpace.1 (M.Z.isCompact_ker.inter_left (Λ.group.isClosed_of_isOpen Λ.isOpen))
  have := k M Λ
  have := k M' Λ'
  have m := h4 _ ⟨↥(Λ.group ⊓ M.Z.ker)⟩ ⟨↥(Λ'.group ⊓ M'.Z.ker)⟩ _ _ ⟨h42 M M' E c Λ Λ', h42 M' M E c Λ' Λ⟩
  exact ⟨m.1, h6 _ _ _ m.1, m.2⟩

theorem join_of (h4 : St_match) (h6 : St_classes) (h8 : St_kummer) (h9 : St_generic) (h41 : St_same) (h42 : ModelComparisonOverNumberField) (h43 : ModelComparisonOverRationals) : JoinUnique := fun M M' =>
  ⟨(h43 M M').1, part_one h4 h6 h42 M M', fun c γ γ' g g' =>
    h41 _ ⟨M.Z.ker⟩ ⟨M'.Z.ker⟩ ⟨GalQ⟩ _ _ γ γ' (h9 ⟨GalQ⟩ h8) g.1 g'.1 ⟨(h43 M M').2.1 c, (h43 M' M).2.1 c⟩ ((h43 M M').2.2 γ γ' g g')⟩

end GeneralLinearForms.Unique
