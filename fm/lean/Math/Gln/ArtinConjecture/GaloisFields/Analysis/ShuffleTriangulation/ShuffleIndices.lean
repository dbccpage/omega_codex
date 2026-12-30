import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Finset

namespace ArtinGaloisProofs.z6tri

def cA (A : Finset ℕ) (m : ℕ) : ℕ := (A.filter (· < m)).card
def bC (A : Finset ℕ) (m : ℕ) : ℕ := ((range m).filter (· ∉ A)).card
def shuffleIndex (q : ℕ) (A : Finset ℕ) (m : ℕ) : ℕ := if m ∈ A then cA A m else q + bC A m
def IsAntitoneInUnitInterval (n : ℕ) (Z : ℕ → ℝ) : Prop := (∀ m l, m ≤ l → l < n → Z l ≤ Z m) ∧ ∀ m < n, 0 ≤ Z m ∧ Z m ≤ 1
def IsOrderedOnBothBlocks (q q' : ℕ) (V : ℕ → ℝ) : Prop := IsAntitoneInUnitInterval q V ∧ IsAntitoneInUnitInterval q' (fun j => V (q + j))
def Gen (q q' : ℕ) (V : ℕ → ℝ) : Prop := ∀ i < q, ∀ j < q', V i ≠ V (q + j)

theorem cA_add_bC_eq_self (A : Finset ℕ) (m : ℕ) : cA A m + bC A m = m := by
  have h1 : A.filter (· < m) = (range m).filter (· ∈ A) := by
    ext x; simp [and_comm]
  unfold cA bC; rw [h1, card_filter_add_card_filter_not, card_range]

theorem cA_le_cA_of_le (A : Finset ℕ) {m m' : ℕ} (h : m ≤ m') : cA A m ≤ cA A m' :=
  card_le_card (by intro x hx; simp only [mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩)

theorem bC_le_bC_of_le (A : Finset ℕ) {m m' : ℕ} (h : m ≤ m') : bC A m ≤ bC A m' :=
  card_le_card (by intro x hx; simp only [mem_filter, mem_range] at hx ⊢; exact ⟨by omega, hx.2⟩)

theorem cA_lt_cA_of_mem {A : Finset ℕ} {m m' : ℕ} (hm : m ∈ A) (h : m < m') : cA A m < cA A m' := by
  apply card_lt_card
  rw [ssubset_iff_of_subset (by intro x hx; simp only [mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩)]
  exact ⟨m, by simp [hm, h], by simp⟩

theorem bC_lt_bC_of_notMem {A : Finset ℕ} {m m' : ℕ} (hm : m ∉ A) (h : m < m') : bC A m < bC A m' := by
  apply card_lt_card
  rw [ssubset_iff_of_subset (by intro x hx; simp only [mem_filter, mem_range] at hx ⊢; exact ⟨by omega, hx.2⟩)]
  exact ⟨m, by simp [hm, h], by simp⟩

theorem cA_lt_card_of_mem {A : Finset ℕ} {m : ℕ} (hm : m ∈ A) : cA A m < A.card := by
  apply card_lt_card
  rw [ssubset_iff_of_subset (filter_subset _ _)]
  exact ⟨m, hm, by simp⟩

section hA
variable {q q' : ℕ} {A : Finset ℕ} (hA : A ∈ powersetCard q (range (q + q')))
include hA

theorem cA_add_eq_left : cA A (q + q') = q := by
  rw [mem_powersetCard] at hA
  unfold cA
  rw [filter_true_of_mem fun x hx => mem_range.1 (hA.1 hx), hA.2]

theorem bC_lt_right_of_notMem {m : ℕ} (hm : m ∉ A) (hmn : m < q + q') : bC A m < q' := by
  have h1 := bC_lt_bC_of_notMem (A := A) hm hmn
  have h2 := cA_add_bC_eq_self A (q + q')
  rw [cA_add_eq_left hA] at h2
  omega

theorem cA_lt_left_of_mem {m : ℕ} (hm : m ∈ A) : cA A m < q := by
  have := cA_lt_card_of_mem hm
  rw [(mem_powersetCard.1 hA).2] at this
  exact this

theorem shuffleIndex_lt {m : ℕ} (hmn : m < q + q') : shuffleIndex q A m < q + q' := by
  unfold shuffleIndex
  split_ifs with hm
  · have := cA_lt_left_of_mem hA hm; omega
  · have := bC_lt_right_of_notMem hA hm hmn; omega

theorem mem_iff_shuffleIndex_lt {m : ℕ} (hmn : m < q + q') : m ∈ A ↔ shuffleIndex q A m < q := by
  unfold shuffleIndex
  split_ifs with hm
  · exact ⟨fun _ => cA_lt_left_of_mem hA hm, fun _ => hm⟩
  · exact ⟨fun h => absurd h hm, fun h => by omega⟩

theorem shuffleIndex_inj {m m' : ℕ} (hm : m < q + q') (hm' : m' < q + q')
    (h : shuffleIndex q A m = shuffleIndex q A m') : m = m' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · by_cases h1 : m ∈ A
    · by_cases h2 : m' ∈ A
      · have := cA_lt_cA_of_mem h1 hlt; unfold shuffleIndex at h; rw [if_pos h1, if_pos h2] at h; omega
      · have := cA_lt_left_of_mem hA h1; unfold shuffleIndex at h; rw [if_pos h1, if_neg h2] at h; omega
    · by_cases h2 : m' ∈ A
      · have := cA_lt_left_of_mem hA h2; unfold shuffleIndex at h; rw [if_neg h1, if_pos h2] at h; omega
      · have := bC_lt_bC_of_notMem h1 hlt; unfold shuffleIndex at h; rw [if_neg h1, if_neg h2] at h; omega
  · by_cases h1 : m' ∈ A
    · by_cases h2 : m ∈ A
      · have := cA_lt_cA_of_mem h1 hlt; unfold shuffleIndex at h; rw [if_pos h1, if_pos h2] at h; omega
      · have := cA_lt_left_of_mem hA h1; unfold shuffleIndex at h; rw [if_pos h1, if_neg h2] at h; omega
    · by_cases h2 : m ∈ A
      · have := cA_lt_left_of_mem hA h2; unfold shuffleIndex at h; rw [if_neg h1, if_pos h2] at h; omega
      · have := bC_lt_bC_of_notMem h1 hlt; unfold shuffleIndex at h; rw [if_neg h1, if_neg h2] at h; omega

theorem shuffleIndex_surj {k : ℕ} (hk : k < q + q') : ∃ m < q + q', shuffleIndex q A m = k := by
  have himg : (range (q + q')).image (shuffleIndex q A) = range (q + q') := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨m, hm, rfl⟩ := mem_image.1 hx
      exact mem_range.2 (shuffleIndex_lt hA (mem_range.1 hm))
    · rw [card_image_of_injOn fun m hm m' hm' h =>
        shuffleIndex_inj hA (mem_range.1 (mem_coe.1 hm)) (mem_range.1 (mem_coe.1 hm')) h]
  have : k ∈ (range (q + q')).image (shuffleIndex q A) := by rw [himg]; exact mem_range.2 hk
  obtain ⟨m, hm, h⟩ := mem_image.1 this
  exact ⟨m, mem_range.1 hm, h⟩

theorem valid_W {V : ℕ → ℝ} (h : IsAntitoneInUnitInterval (q + q') (fun m => V (shuffleIndex q A m))) : IsOrderedOnBothBlocks q q' V := by
  refine ⟨⟨fun i i' hii' hi' => ?_, fun i hi => ?_⟩, ⟨fun j j' hjj' hj' => ?_, fun j hj => ?_⟩⟩
  · obtain ⟨m, hmn, hm⟩ := shuffleIndex_surj hA (k := i) (by omega)
    obtain ⟨m', hmn', hm'⟩ := shuffleIndex_surj hA (k := i') (by omega)
    have hmA : m ∈ A := (mem_iff_shuffleIndex_lt hA hmn).2 (by omega)
    have hmA' : m' ∈ A := (mem_iff_shuffleIndex_lt hA hmn').2 (by omega)
    have hle : m ≤ m' := by
      by_contra hc
      have := cA_lt_cA_of_mem hmA' (lt_of_not_ge hc)
      unfold shuffleIndex at hm hm'; rw [if_pos hmA] at hm; rw [if_pos hmA'] at hm'; omega
    have := h.1 m m' hle hmn'
    simpa [hm, hm'] using this
  · obtain ⟨m, hmn, hm⟩ := shuffleIndex_surj hA (k := i) (by omega)
    have := h.2 m hmn; simpa [hm] using this
  · obtain ⟨m, hmn, hm⟩ := shuffleIndex_surj hA (k := q + j) (by omega)
    obtain ⟨m', hmn', hm'⟩ := shuffleIndex_surj hA (k := q + j') (by omega)
    have hmA : m ∉ A := fun hh => by have := (mem_iff_shuffleIndex_lt hA hmn).1 hh; omega
    have hmA' : m' ∉ A := fun hh => by have := (mem_iff_shuffleIndex_lt hA hmn').1 hh; omega
    have hle : m ≤ m' := by
      by_contra hc
      have := bC_lt_bC_of_notMem hmA' (lt_of_not_ge hc)
      unfold shuffleIndex at hm hm'; rw [if_neg hmA] at hm; rw [if_neg hmA'] at hm'; omega
    have := h.1 m m' hle hmn'
    simpa [hm, hm'] using this
  · obtain ⟨m, hmn, hm⟩ := shuffleIndex_surj hA (k := q + j) (by omega)
    have := h.2 m hmn; simpa [hm] using this

end hA

end ArtinGaloisProofs.z6tri
