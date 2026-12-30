import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CauchyBinetNewtonPolygon
open ArtinAllFieldsProofs.PotentialDiagonalisability

theorem sLeast_antitone {n : ℕ} (i : ℕ) (v : Fin n → ℕ) (hv : Antitone v) :
    sLeast i v = ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i), v (Fin.rev j) := by
  have hsort : (List.ofFn v).mergeSort (fun a b => decide (a ≤ b)) = List.ofFn (v ∘ Fin.revPerm) := by
    refine List.Perm.eq_of_pairwise (le := fun a b : ℕ => a ≤ b) (fun a b _ _ h1 h2 => le_antisymm h1 h2) ?_ ?_ ?_
    · have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
        (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
        (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (List.ofFn v)
      simpa only [decide_eq_true_eq] using this
    · rw [List.pairwise_ofFn]
      intro a b hab
      exact hv (Fin.rev_le_rev.2 hab.le)
    · exact (List.mergeSort_perm _ _).trans (Equiv.Perm.ofFn_comp_perm Fin.revPerm v).symm
  rw [sLeast, hsort, List.sum_take_ofFn]
  rfl

theorem card_rev_lt {n : ℕ} (i a : ℕ) (hi : i ≤ n) :
    (Finset.univ.filter (fun j : Fin n => j.val < i ∧ (Fin.rev j : ℕ) < a)).card = i + min a n - n := by
  have e : (Finset.univ.filter (fun j : Fin n => j.val < i ∧ (Fin.rev j : ℕ) < a)).map Fin.valEmbedding =
      Finset.Ico (n - a) i := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_Ico,
      Fin.val_rev]
    constructor
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, by omega⟩, ⟨h2, by simp only; omega⟩, rfl⟩
  rw [← Finset.card_map, e, Nat.card_Ico]
  omega

open scoped Classical
variable {p : ℕ} [Fact p.Prime] {𝒦 E : PadicHodge.PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {N : ℕ}

theorem sLeast_lamOfK (n : ℕ) (st : Fin N → SgK 𝒦 E × ℕ) (τ : SgK 𝒦 E) (i : ℕ) (hi : i ≤ n) :
    sLeast i (lamOfK n st τ) = ∑ q ∈ Finset.univ.filter (fun q => (st q).1 = τ), (i + min (st q).2 n - n) := by
  classical
  have hanti : Antitone (lamOfK n st τ) := by
    intro a b hab
    apply Finset.card_le_card
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact ⟨hq.1, lt_of_le_of_lt (Fin.le_def.1 hab) hq.2⟩
  rw [sLeast_antitone i _ hanti]
  simp only [lamOfK, Finset.card_eq_sum_ones, Finset.sum_filter]
  calc _ = ∑ a : Fin n, ∑ q : Fin N,
        (if (a : ℕ) < i ∧ ((st q).1 = τ ∧ (a.rev : ℕ) < (st q).2) then 1 else 0) :=
        Finset.sum_congr rfl fun a _ => by split_ifs with ha <;> simp [ha]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : (st q).1 = τ
      · rw [if_pos hq, ← card_rev_lt i (st q).2 hi, Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ => by simp [hq]
      · rw [if_neg hq]
        exact Finset.sum_eq_zero fun j _ => by simp [hq]

end ArtinAllFieldsProofs.CauchyBinetNewtonPolygon
