import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ErasingSubstitution
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble

theorem not_across_self (Z : Set ℕ) (i : ℕ) : ¬ Across Z i i := by
  rintro ⟨j, -, h⟩
  by_cases hj : i ≤ j
  · exact absurd (h.1 hj) (by omega)
  · exact hj (h.2 (by omega))

theorem across_comm {Z : Set ℕ} {i k : ℕ} : Across Z i k ↔ Across Z k i := by
  constructor <;> rintro ⟨j, hj, h⟩ <;> refine ⟨j, hj, ?_⟩ <;> by_cases a : i ≤ j <;> by_cases b : k ≤ j <;> simp_all <;> omega

theorem across_univ (i k : ℕ) : Across Set.univ i k ↔ i ≠ k := by
  refine ⟨fun h e => by subst e; exact not_across_self _ _ h, fun h => ?_⟩
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨i, trivial, by omega⟩
  · exact ⟨k, trivial, by omega⟩

theorem across_mono {Z Z' : Set ℕ} (l : Z ⊆ Z') {i k : ℕ} (h : Across Z i k) : Across Z' i k :=
  let ⟨j, hj, e⟩ := h; ⟨j, l hj, e⟩

theorem across_union {Z Z' : Set ℕ} {i k : ℕ} : Across (Z ∪ Z') i k ↔ Across Z i k ∨ Across Z' i k := by
  constructor
  · rintro ⟨j, hj | hj, e⟩
    exacts [.inl ⟨j, hj, e⟩, .inr ⟨j, hj, e⟩]
  · rintro (h | h)
    exacts [across_mono Set.subset_union_left h, across_mono Set.subset_union_right h]

theorem across_singleton {j i k : ℕ} : Across {j} i k ↔ (i ≤ j ↔ j < k) := by
  simp [Across]

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ}

theorem diag_cut (𝔠 : Cond F) (v : WildPrime F) : 𝔠.diag.cut v = Set.univ := rfl

theorem sh_sh (hn : Odd n) (i : Fin (n + 1)) : sh (n := n) (n / 2 + 1) (sh (n := n) (n / 2 + 1) i) = i := by
  obtain ⟨m, rfl⟩ := hn
  ext
  simp only [sh, Fin.val_ofNat]
  have : (2 * m + 1) / 2 = m := by omega
  rw [this, Nat.add_mod_mod, show m + 1 + (m + 1 + (i : ℕ)) = (i : ℕ) + (2 * m + 1 + 1) by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.2]

end ArtinAllFieldsProofs.ErasingSubstitution
