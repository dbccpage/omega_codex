import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

theorem exists_maximal_pairwise_finset {α : Type} (P : Set α) (R : α → α → Prop) (hsym : ∀ a b, R a b → R b a)
    (hirr : ∀ a, ¬ R a a) (D : ℕ)
    (hD : ∀ T : Finset α, (T : Set α) ⊆ P → (T : Set α).Pairwise R → T.card ≤ D) :
    ∃ T : Finset α, (T : Set α) ⊆ P ∧ ∀ a ∈ P, ∃ b ∈ T, ¬ R b a := by
  classical
  let Q : ℕ → Prop := fun k => ∃ T : Finset α, (T : Set α) ⊆ P ∧ (T : Set α).Pairwise R ∧ T.card = k
  have hQ0 : Q 0 := ⟨∅, by simp, by simp, rfl⟩
  have hk := Nat.findGreatest_spec (P := Q) (Nat.zero_le D) hQ0
  obtain ⟨T, hTP, hTR, hTc⟩ := hk
  refine ⟨T, hTP, fun a ha => ?_⟩
  by_contra hne
  push_neg at hne
  have haT : a ∉ T := fun h => hirr a (hne a h)
  have hQ1 : Q (Nat.findGreatest Q D + 1) := by
    refine ⟨insert a T, ?_, ?_, ?_⟩
    · rw [Finset.coe_insert]; exact Set.insert_subset ha hTP
    · rw [Finset.coe_insert]
      refine hTR.insert fun b hb _ => ⟨hsym _ _ (hne b hb), hne b hb⟩
    · rw [Finset.card_insert_of_notMem haT, hTc]
  obtain ⟨T', hT'P, hT'R, hT'c⟩ := hQ1
  have hle := hD T' hT'P hT'R
  rw [hT'c] at hle
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle ⟨T', hT'P, hT'R, hT'c⟩

end AffineCurveCorrespondences
end G
end PadicSections
