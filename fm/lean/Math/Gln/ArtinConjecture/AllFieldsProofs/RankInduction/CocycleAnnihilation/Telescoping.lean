import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclotomicCocycle

variable {n : ℕ} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def dif (m : Fin (n + 1) → M) (j : Fin (n + 1)) : M :=
  m j - if h : j.1 = 0 then 0 else m ⟨j.1 - 1, by omega⟩

theorem sum_dif (m : Fin (n + 1) → M) : ∀ k (hk : k < n + 1),
    ∑ j : Fin (n + 1), (if j.1 ≤ k then dif m j else 0) = m ⟨k, hk⟩ := by
  intro k
  induction k with
  | zero =>
    intro hk
    rw [Fintype.sum_eq_single ⟨0, hk⟩ fun j hj => if_neg (fun h => hj (Fin.ext (by simp only; omega)))]
    simp [dif]
  | succ k ih =>
    intro hk
    have e : ∀ j : Fin (n + 1), (if j.1 ≤ k + 1 then dif m j else 0) =
        (if j.1 ≤ k then dif m j else 0) + (if j = ⟨k + 1, hk⟩ then dif m j else 0) := fun j => by
      by_cases h1 : j.1 ≤ k
      · rw [if_pos (by omega), if_pos h1, if_neg (fun h => by rw [h] at h1; simp at h1), add_zero]
      · by_cases h2 : j.1 = k + 1
        · rw [if_pos (by omega), if_neg h1, if_pos (Fin.ext h2), zero_add]
        · rw [if_neg (by omega), if_neg h1, if_neg (fun h => h2 (by rw [h])), add_zero]
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, ih (by omega), Fintype.sum_ite_eq']
    simp [dif]

theorem sum_tail_smul_diff_eq_sum_smul (f : Fin (n + 1) → R) (m : Fin (n + 1) → M) :
    ∑ j : Fin (n + 1), (∑ i : Fin (n + 1) with j.1 ≤ i.1, f i) • dif m j = ∑ i, f i • m i := by
  simp_rw [Finset.sum_smul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sum_dif m i.1 i.2, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp
