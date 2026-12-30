import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.ConjugateCyclicSubgroups.Statement

noncomputable section

namespace PadicSections
namespace G

def ConjugateProLAcrossLevels : Prop :=
  FourierConjugateOfInducedCharacters → ConjugateOfFiniteQuotients →
  ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [T2Space P] [TotallyDisconnectedSpace P] (Lv : ℕ → Subgroup P) (b : ℕ),
    IsClosed (Lv b : Set P) → ∀ x x' : Lv b,
    (∀ (M : Subgroup (Lv b)) [M.Normal], IsOpen (M : Set (Lv b)) →
      ∃ b' : ℕ, ∃ hle : Lv b' ≤ Lv b, ∃ y y' : Lv b',
        IsConj x (Subgroup.inclusion hle y) ∧ IsConj x' (Subgroup.inclusion hle y') ∧
        ∀ ψ : Subgroup.zpowers
            (QuotientGroup.mk y : Lv b' ⧸ M.comap (Subgroup.inclusion hle)) →* ℂˣ,
          inducedCharacterFromCyclic (QuotientGroup.mk y : Lv b' ⧸ M.comap (Subgroup.inclusion hle)) ψ
              (QuotientGroup.mk y) =
            inducedCharacterFromCyclic (QuotientGroup.mk y : Lv b' ⧸ M.comap (Subgroup.inclusion hle)) ψ
              (QuotientGroup.mk y')) →
    IsConj x x'

end G
end PadicSections

end
