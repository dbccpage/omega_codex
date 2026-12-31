import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.BackAndForthGluing.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.TowerMonotonicity
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.FixedLayers

noncomputable section

namespace PadicSections
namespace G
namespace TowerExhaustion

open B FrattiniFrame CurveSequenceStatements

def FiniteRamification₂ : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    IsAlgClosed k → IsFunField k L → ∀ E : IntermediateField L A, FiniteDimensional L E →
      IsGalois L E → ∃ F : Set (HPlace k L), F.Finite ∧ twUnramOff k L A F E

theorem labelledPlaces_PZ_subset {k L : Type} [Field k] [Field L] [Algebra k L] {n s : ℕ}
    (S : Fin n → HPlace k L) (P : Fin s → HPlace k L) (z : ℕ → HPlace k L) :
    ∀ N, labelledPlaces S P ⊆ labelledPlaces S (AppendedPlaces P z N)
  | 0 => fun _ h => h
  | N + 1 => by
    intro x hx
    rcases labelledPlaces_PZ_subset S P z N hx with h | ⟨i, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨Fin.castSucc i, by simp [AppendedPlaces, Fin.snoc_castSucc]⟩

theorem mem_labelledPlaces_PZ {k L : Type} [Field k] [Field L] [Algebra k L] {n s : ℕ}
    (S : Fin n → HPlace k L) (P : Fin s → HPlace k L) (z : ℕ → HPlace k L) :
    ∀ N j, j < N → z j ∈ labelledPlaces S (AppendedPlaces P z N)
  | 0, j, h => absurd h (Nat.not_lt_zero _)
  | N + 1, j, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | rfl
    · rcases mem_labelledPlaces_PZ S P z N j h' with h2 | ⟨i, hi⟩
      · exact Or.inl h2
      · exact Or.inr ⟨Fin.castSucc i, by simp [AppendedPlaces, Fin.snoc_castSucc, hi]⟩
    · exact Or.inr ⟨Fin.last (s + j), by simp [AppendedPlaces, Fin.snoc_last]⟩

end TowerExhaustion
end G
end PadicSections
