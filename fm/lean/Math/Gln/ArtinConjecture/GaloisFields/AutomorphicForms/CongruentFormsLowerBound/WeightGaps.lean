import Gln.ArtinConjecture.GaloisFields.Statements.InducedRepresentation.FieldAndCharacters
set_option autoImplicit false
open ArtinGalois.Data

namespace ArtinGaloisProofs.B3low

theorem card_stepWeights (b κ : ℕ) : (stepWeights b κ).card = 2 * b + 1 := by
  unfold stepWeights
  rw [Multiset.card_map, Finset.card_val, Int.card_Icc]
  omega

theorem nodup_stepWeights (b κ : ℕ) (hκ : 0 < κ) : (stepWeights b κ).Nodup := by
  unfold stepWeights
  refine Multiset.Nodup.map ?_ (Finset.nodup _)
  intro x y h
  have : (κ : ℤ) ≠ 0 := by exact_mod_cast hκ.ne'
  exact mul_right_cancel₀ this h

theorem mem_stepWeights_iff {b κ : ℕ} {a : ℤ} : a ∈ stepWeights b κ ↔ ∃ j : ℤ, -(b : ℤ) ≤ j ∧ j ≤ b ∧ j * κ = a := by
  unfold stepWeights
  simp [Multiset.mem_map, Finset.mem_val, Finset.mem_Icc, and_assoc]

theorem map_neg_stepWeights₂ (b κ : ℕ) : (stepWeights b κ).map Neg.neg = stepWeights b κ := by
  unfold stepWeights
  rw [Multiset.map_map]
  have h : (Finset.Icc (-(b : ℤ)) b).val.map (fun j : ℤ => -j) = (Finset.Icc (-(b : ℤ)) b).val := by
    apply Multiset.Nodup.ext ((Finset.nodup _).map neg_injective) (Finset.nodup _) |>.mpr
    intro a
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_Icc]
    constructor
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩; constructor <;> omega
    · intro h; exact ⟨-a, ⟨by omega, by omega⟩, by ring⟩
  conv_rhs => rw [← h, Multiset.map_map]
  congr 1
  funext j
  simp [Function.comp]

theorem le_abs_sub_of_mem_stepWeights (b κ : ℕ) (g : ℕ) (hg : g ≤ κ) : ∀ a ∈ stepWeights b κ, ∀ c ∈ stepWeights b κ, a ≠ c → (g : ℤ) ≤ |a - c| := by
  intro a ha c hc hne
  obtain ⟨i, -, -, rfl⟩ := mem_stepWeights_iff.1 ha
  obtain ⟨j, -, -, rfl⟩ := mem_stepWeights_iff.1 hc
  have hij : i ≠ j := by rintro rfl; exact hne rfl
  have h1 : 1 ≤ |i - j| := Int.one_le_abs (sub_ne_zero.2 hij)
  rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ κ)]
  calc (g : ℤ) ≤ κ := by exact_mod_cast hg
    _ = 1 * κ := by ring
    _ ≤ |i - j| * κ := by gcongr

end ArtinGaloisProofs.B3low
