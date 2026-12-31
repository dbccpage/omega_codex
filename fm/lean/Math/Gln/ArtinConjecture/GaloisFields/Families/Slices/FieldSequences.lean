import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.LevelTowers
set_option autoImplicit false
open Filter ArtinSoluble ArtinSoluble.Z
noncomputable section
namespace ArtinGaloisProofs.SlicePointFormSelection

theorem reindex {P : ℕ → Prop} (h : ∀ᶠ m in (NatHyperfilter : Filter ℕ), P m) :
    ∃ κ : ℕ → ℕ, (∀ m, P (κ m)) ∧ ∀ᶠ m in (NatHyperfilter : Filter ℕ), κ m = m := by
  classical
  obtain ⟨m0, hm0⟩ := h.exists
  refine ⟨fun m => if P m then m else m0, fun m => ?_, h.mono fun m hm => if_pos hm⟩
  by_cases hm : P m
  · simp only [if_pos hm]; exact hm
  · simp only [if_neg hm]; exact hm0

theorem fs_eq {p : ℕ} [Fact p.Prime] {L : Subgroup (𝔾 p)} {G G' : ℕ → Subgroup GQ} (h : IsFieldSeq L G)
    (h' : IsFieldSeq L G') : ∀ᶠ m in (NatHyperfilter : Filter ℕ), G m = G' m := by
  classical
  have key : ∀ {G G' : ℕ → Subgroup GQ}, IsFieldSeq L G → IsFieldSeq L G' →
      ∀ᶠ m in (NatHyperfilter : Filter ℕ), G m ≤ G' m := by
    intro G G' h h'
    by_contra hn
    have hn' : ∀ᶠ m in (NatHyperfilter : Filter ℕ), ¬ G m ≤ G' m := Ultrafilter.eventually_not.2 hn
    let s : ℕ → GQ := fun m => if hm : ¬ G m ≤ G' m then (SetLike.not_le_iff_exists.1 hm).choose else 1
    have hs : ∀ᶠ m in (NatHyperfilter : Filter ℕ), s m ∈ G m := Filter.Eventually.of_forall fun m => by
      by_cases hm : ¬ G m ≤ G' m
      · simp only [s, dif_pos hm]; exact (SetLike.not_le_iff_exists.1 hm).choose_spec.1
      · simp only [s, dif_neg hm]; exact one_mem _
    have hs' := (h' s).1 ((h s).2 hs)
    obtain ⟨m, hm1, hm2⟩ := (hs'.and hn').exists
    simp only [s, dif_pos hm2] at hm1
    exact (SetLike.not_le_iff_exists.1 hm2).choose_spec.2 hm1
  exact ((key h h').and (key h' h)).mono fun m hm => le_antisymm hm.1 hm.2

end ArtinGaloisProofs.SlicePointFormSelection
