import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.HeckeOnWhittaker

open Finset

noncomputable section
namespace GeneralLinearForms.Proofs₂.PieriRecurrence
open GeneralLinearForms.EigenvectorFromZeros
open scoped Classical

variable {m : ℕ}

def dl (a : ℕ) (l : Fin (m + 1) → ℤ) : ℂ := if l 0 = a ∧ ∀ i, i ≠ 0 → l i = 0 then 1 else 0

def W (l : Fin (m + 1) → ℤ) (j : ℕ) (I : Finset (Fin (m + 1))) : ℂ :=
  if (l 0 - (if (0 : Fin (m + 1)) ∈ I then 1 else 0) = (j : ℤ) + 1 - (I.card : ℤ)) ∧ ∀ p, p ≠ 0 → l p - (if p ∈ I then 1 else 0) = 0 then 1 else 0

theorem dl_sub_indicator_eq_W (l : Fin (m + 1) → ℤ) {i j : ℕ} (hi : i ≤ j) {I : Finset (Fin (m + 1))} (hI : I.card = i + 1) :
    dl (j - i) (fun p => l p - if p ∈ I then 1 else 0) = W l j I := by
  have e : ((j - i : ℕ) : ℤ) = (j : ℤ) + 1 - ((i + 1 : ℕ) : ℤ) := by push_cast [Nat.cast_sub hi]; ring
  unfold dl W
  rw [hI, e]

theorem pair (l : Fin (m + 1) → ℤ) (j : ℕ) {t : Finset (Fin (m + 1))} (h : (0 : Fin (m + 1)) ∉ t) : W l j (insert 0 t) = W l j t := by
  unfold W
  rw [card_insert_of_notMem h]
  refine if_congr (and_congr ?_ (forall_congr' fun p => imp_congr_right fun hp => ?_)) rfl rfl
  · simp only [mem_insert_self, if_true, h, if_false]
    push_cast
    constructor <;> intro h' <;> linarith
  · simp only [mem_insert, hp, false_or]

theorem all_zero (l : Fin (m + 1) → ℤ) (j : ℕ) :
    ∑ I ∈ (univ : Finset (Fin (m + 1))).powerset, (-1 : ℂ) ^ I.card * W l j I = 0 := by
  have hu : (univ : Finset (Fin (m + 1))) = insert 0 (univ.erase 0) := (insert_erase (mem_univ 0)).symm
  rw [hu, sum_powerset_insert (notMem_erase 0 _), ← sum_add_distrib]
  refine sum_eq_zero fun t ht => ?_
  have h0 : (0 : Fin (m + 1)) ∉ t := fun h => by
    have := mem_powerset.1 ht h
    simp at this
  rw [card_insert_of_notMem h0, pair l j h0, pow_succ]; ring

theorem swap (A B : ℕ) (X : ℕ → ℂ) : ∑ i ∈ range A, (if i < B then X i else 0) = ∑ i ∈ range B, (if i < A then X i else 0) := by
  rw [← sum_filter, ← sum_filter]
  congr 1
  ext i
  simp [and_comm]

theorem W_big {l : Fin (m + 1) → ℤ} (ha : Antitone l) {j : ℕ} {I : Finset (Fin (m + 1))} (hI : j + 2 ≤ I.card) : W l j I = 0 := by
  unfold W
  rw [if_neg]
  rintro ⟨h1, h2⟩
  obtain ⟨p, hp, hp0⟩ : ∃ p ∈ I, p ≠ 0 := by
    by_contra hn
    push Not at hn
    have : I ⊆ {0} := fun p hp => mem_singleton.2 (hn p hp)
    have := card_le_card this
    simp at this
    omega
  have h3 := h2 p hp0
  rw [if_pos hp] at h3
  have h4 := ha (Fin.zero_le p)
  have h5 : ((j : ℤ) + 2) ≤ (I.card : ℤ) := by exact_mod_cast hI
  split_ifs at h1 <;> omega

theorem antitone_of_eq_zero_of_ne_zero {a : ℕ} {l : Fin (m + 1) → ℤ} (h : l 0 = a ∧ ∀ i, i ≠ 0 → l i = 0) : Antitone l := by
  intro x y hxy
  by_cases hy : y = 0
  · have : x = 0 := by rw [hy] at hxy; exact Fin.le_zero_iff.1 hxy
    rw [hy, this]
  · rw [h.2 y hy]
    by_cases hx : x = 0
    · rw [hx, h.1]; exact Int.natCast_nonneg a
    · rw [h.2 x hx]

theorem step (j : ℕ) (IH : ∀ j' ≤ j, hp ElementaryShiftOnSequences (m + 1) j' (d0 : (Fin (m + 1) → ℤ) → ℂ) = dl j') (l : Fin (m + 1) → ℤ) :
    hp ElementaryShiftOnSequences (m + 1) (j + 1) d0 l = dl (j + 1) l := by
  rw [hp]
  show (∑ i : Fin (j + 1), if i.val < m + 1 then (-1 : ℂ) ^ i.val * ElementaryShiftOnSequences (i.val + 1) (hp ElementaryShiftOnSequences (m + 1) (j - i.val) d0) l else 0) = _
  have e0 : ∀ i : Fin (j + 1), (if i.val < m + 1 then (-1 : ℂ) ^ i.val * ElementaryShiftOnSequences (i.val + 1) (hp ElementaryShiftOnSequences (m + 1) (j - i.val) d0) l else 0)
      = (fun i : ℕ => if i < m + 1 then (-1 : ℂ) ^ i * ElementaryShiftOnSequences (i + 1) (dl (j - i)) l else 0) i.val := fun i => by
    rw [IH _ (Nat.sub_le _ _)]
  rw [sum_congr rfl fun i _ => e0 i, Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < m + 1 then (-1 : ℂ) ^ i * ElementaryShiftOnSequences (i + 1) (dl (j - i)) l else 0) (j + 1)]
  by_cases ha : Antitone l
  · have e1 : ∀ i ∈ range (j + 1), (if i < m + 1 then (-1 : ℂ) ^ i * ElementaryShiftOnSequences (i + 1) (dl (j - i)) l else 0)
        = if i < m + 1 then -∑ I ∈ powersetCard (i + 1) (univ : Finset (Fin (m + 1))), (-1 : ℂ) ^ I.card * W l j I else 0 := by
      intro i hi
      have hij : i ≤ j := by have := mem_range.1 hi; omega
      congr 1
      unfold ElementaryShiftOnSequences
      rw [if_pos ha, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun I hI => ?_
      have hc := (mem_powersetCard.1 hI).2
      rw [dl_sub_indicator_eq_W l hij hc, hc, pow_succ]; ring
    rw [sum_congr rfl e1, swap]
    have e2 : ∀ i ∈ range (m + 1), (if i < j + 1 then -∑ I ∈ powersetCard (i + 1) (univ : Finset (Fin (m + 1))), (-1 : ℂ) ^ I.card * W l j I else 0)
        = -∑ I ∈ powersetCard (i + 1) (univ : Finset (Fin (m + 1))), (-1 : ℂ) ^ I.card * W l j I := by
      intro i _
      split_ifs with h
      · rfl
      · symm
        rw [neg_eq_zero]
        refine sum_eq_zero fun I hI => ?_
        rw [W_big ha (by rw [(mem_powersetCard.1 hI).2]; omega), mul_zero]
    rw [sum_congr rfl e2, sum_neg_distrib]
    have h := all_zero l j
    rw [sum_powerset, card_univ, Fintype.card_fin, sum_range_succ'] at h
    have h0 : ∑ I ∈ powersetCard 0 (univ : Finset (Fin (m + 1))), (-1 : ℂ) ^ I.card * W l j I = dl (j + 1) l := by
      rw [powersetCard_zero, sum_singleton]
      simp [W, dl]
    rw [h0] at h
    linear_combination -h
  · have e1 : ∀ i ∈ range (j + 1), (if i < m + 1 then (-1 : ℂ) ^ i * ElementaryShiftOnSequences (i + 1) (dl (j - i)) l else 0) = 0 := by
      intro i _
      unfold ElementaryShiftOnSequences
      rw [if_neg ha, mul_zero, ite_self]
    rw [sum_eq_zero e1]
    unfold dl
    rw [if_neg fun h => ha (antitone_of_eq_zero_of_ne_zero h)]

theorem main : CompleteHomogeneousOnDeltaSequence := by
  intro m j
  have key : hp ElementaryShiftOnSequences (m + 1) j (d0 : (Fin (m + 1) → ℤ) → ℂ) = dl j := by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j with
      | zero =>
        funext l
        rw [hp]
        unfold d0 dl
        refine if_congr ⟨fun h => by simp [h], fun h => ?_⟩ rfl rfl
        funext i
        by_cases hi : i = 0
        · rw [hi]; simpa using h.1
        · exact h.2 i hi
      | succ j => exact funext fun l => step j (fun j' hj' => ih j' (by omega)) l
  intro l
  rw [key]
  rfl

end GeneralLinearForms.Proofs₂.PieriRecurrence
