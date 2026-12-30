import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.BackAndForthGluing.Defs

noncomputable section

namespace PadicSections
namespace G
namespace PointSequenceExtension

open B FrattiniFrame LabelledGroupData LevelPointProjections CurveSequenceStatements

theorem addedPoints_succ {k L : Type} [Field k] [Field L] [Algebra k L] {s : ℕ} (P : Fin s → HPlace k L)
    (z : ℕ → HPlace k L) (N : ℕ) :
    AppendedPlaces P z (N + 1) = Fin.snoc (α := fun _ => HPlace k L) (AppendedPlaces P z N) (z N) := rfl

theorem comp_PZ_eq_PZ_comp {k L k' L' : Type} [Field k] [Field L] [Algebra k L] [Field k'] [Field L']
    [Algebra k' L'] {s : ℕ} (f : HPlace k L → HPlace k' L') (P : Fin s → HPlace k L)
    (z : ℕ → HPlace k L) : ∀ N, f ∘ AppendedPlaces P z N = AppendedPlaces (f ∘ P) (f ∘ z) N
  | 0 => rfl
  | N + 1 => by
    rw [addedPoints_succ, addedPoints_succ, Fin.comp_snoc, comp_PZ_eq_PZ_comp f P z N]
    rfl

theorem addedPoints_eq_or_eq {k L : Type} [Field k] [Field L] [Algebra k L] {s : ℕ} (P : Fin s → HPlace k L)
    (z : ℕ → HPlace k L) : ∀ N (a : Fin (s + N)),
    (∃ b, AppendedPlaces P z N a = P b) ∨ ∃ M, M < N ∧ AppendedPlaces P z N a = z M
  | 0, a => Or.inl ⟨a, rfl⟩
  | N + 1, a => by
    induction a using Fin.lastCases with
    | last =>
      right
      refine ⟨N, Nat.lt_succ_self N, ?_⟩
      rw [addedPoints_succ]
      exact Fin.snoc_last (α := fun _ => HPlace k L) _ _
    | cast a =>
      rw [addedPoints_succ, Fin.snoc_castSucc (α := fun _ => HPlace k L)]
      rcases addedPoints_eq_or_eq P z N a with h | ⟨M, hM, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨M, Nat.lt_succ_of_lt hM, h⟩

theorem addedPoints_injective {k L : Type} [Field k] [Field L] [Algebra k L] {s : ℕ} (P : Fin s → HPlace k L)
    (z : ℕ → HPlace k L) (hP : Function.Injective P) (hz : Function.Injective z)
    (hzP : ∀ N, z N ∉ Set.range P) : ∀ N, Function.Injective (AppendedPlaces P z N)
  | 0 => hP
  | N + 1 => by
    rw [addedPoints_succ]
    refine Fin.snoc_injective_of_injective (addedPoints_injective P z hP hz hzP N) ?_
    rintro ⟨a, ha⟩
    rcases addedPoints_eq_or_eq P z N a with ⟨b, hb⟩ | ⟨M, hM, hb⟩
    · exact hzP N ⟨b, hb.symm.trans ha⟩
    · exact absurd (hz (hb.symm.trans ha)) (Nat.ne_of_lt hM)

theorem dHyp_PZ_of_dHyp {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l m b n s : ℕ} {Q : Type} [Group Q] {S : Fin n → HPlace k L}
    {nu : towerGaloisGroup₂ k L A l (Set.range S) →* Q} {ze : k} {P : Fin s → HPlace k L}
    (h : FramedObjectHypotheses (A := A) l m b S nu ze P) (z : ℕ → HPlace k L) (hz : Function.Injective z)
    (hzl : ∀ N, z N ∉ labelledPlaces S P) (N : ℕ) : FramedObjectHypotheses (A := A) l m b S nu ze (AppendedPlaces P z N) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_, h10, h11, h12⟩
  · exact addedPoints_injective P z h8 hz (fun N hN => hzl N (Or.inr hN)) N
  · intro a c
    rcases addedPoints_eq_or_eq P z N a with ⟨b', hb⟩ | ⟨M, -, hb⟩
    · rw [hb]; exact h9 b' c
    · rw [hb]; exact fun hc => hzl M (Or.inl ⟨c, hc.symm⟩)

end PointSequenceExtension
end G
end PadicSections
