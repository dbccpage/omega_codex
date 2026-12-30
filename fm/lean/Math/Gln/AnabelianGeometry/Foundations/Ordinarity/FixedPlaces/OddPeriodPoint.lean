import Mathlib

namespace PadicSections
namespace O

open Function

theorem iterate_mem_finset_of_forall_mem {α : Type*} {ρ : α → α} {S : Finset α} (hS : ∀ x ∈ S, ρ x ∈ S)
    {x : α} (hx : x ∈ S) : ∀ i : ℕ, ρ^[i] x ∈ S
  | 0 => hx
  | i + 1 => by rw [iterate_succ_apply']; exact hS _ (iterate_mem_finset_of_forall_mem hS hx i)

theorem weight_iterate_eq_of_mem {α : Type*} {ρ : α → α} {S : Finset α} (hS : ∀ x ∈ S, ρ x ∈ S)
    (m : α → ℤ) (hm : ∀ x ∈ S, m (ρ x) = m x) {x : α} (hx : x ∈ S) :
    ∀ i : ℕ, m (ρ^[i] x) = m x
  | 0 => rfl
  | i + 1 => by
    rw [iterate_succ_apply', hm _ (iterate_mem_finset_of_forall_mem hS hx i)]
    exact weight_iterate_eq_of_mem hS m hm hx i

private theorem isPeriodicPt_sub_of_iterate_eq {α : Type*} {ρ : α → α} (hinj : Injective ρ) {x : α} {i j : ℕ}
    (hij : i < j) (h : ρ^[i] x = ρ^[j] x) : IsPeriodicPt ρ (j - i) x := by
  have e : ρ^[j] x = ρ^[i] (ρ^[j - i] x) := by
    rw [← iterate_add_apply]; congr 1; omega
  rw [e] at h
  exact (hinj.iterate i h).symm

theorem mem_periodicPts_and_minimalPeriod_le_card {α : Type*} {ρ : α → α} (hinj : Injective ρ) {S : Finset α}
    (hS : ∀ x ∈ S, ρ x ∈ S) {x : α} (hx : x ∈ S) :
    x ∈ periodicPts ρ ∧ minimalPeriod ρ x ≤ S.card := by
  classical
  have hmap : Set.MapsTo (fun i : ℕ => ρ^[i] x) (Finset.range (S.card + 1) : Set ℕ)
      (S : Set α) := fun i _ => iterate_mem_finset_of_forall_mem hS hx i
  obtain ⟨i, hi, j, hj, hne, he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hmap
  simp only [Finset.mem_range] at hi hj
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have hp := isPeriodicPt_sub_of_iterate_eq hinj h he
    exact ⟨mk_mem_periodicPts (by omega) hp, (hp.minimalPeriod_le (by omega)).trans (by omega)⟩
  · have hp := isPeriodicPt_sub_of_iterate_eq hinj h he.symm
    exact ⟨mk_mem_periodicPts (by omega) hp, (hp.minimalPeriod_le (by omega)).trans (by omega)⟩

theorem exists_odd_minimalPeriod_of_odd_sum {α : Type*} {ρ : α → α} (hinj : Injective ρ) (S : Finset α)
    (hS : ∀ x ∈ S, ρ x ∈ S) (m : α → ℤ) (hm : ∀ x ∈ S, m (ρ x) = m x)
    (hodd : Odd (∑ x ∈ S, m x)) :
    ∃ x ∈ S, Odd (minimalPeriod ρ x) ∧ 0 < minimalPeriod ρ x ∧
      minimalPeriod ρ x ≤ S.card ∧ ρ^[minimalPeriod ρ x] x = x := by
  classical
  by_contra hno
  have key : ∀ x ∈ S, Even (minimalPeriod ρ x) := by
    intro x hx
    by_contra h
    have hper := mem_periodicPts_and_minimalPeriod_le_card hinj hS hx
    exact hno ⟨x, hx, Nat.not_even_iff_odd.1 h, minimalPeriod_pos_of_mem_periodicPts hper.1,
      hper.2, iterate_minimalPeriod⟩
  have h0 : ∑ x ∈ S, (m x : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun x _ => ρ^[minimalPeriod ρ x / 2] x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [weight_iterate_eq_of_mem hS m hm hx, ← two_mul, show (2 : ZMod 2) = 0 from by decide, zero_mul]
    · intro x hx _ heq
      have hper := mem_periodicPts_and_minimalPeriod_le_card hinj hS hx
      have hpos := minimalPeriod_pos_of_mem_periodicPts hper.1
      obtain ⟨r, hr⟩ := key x hx
      have hp : IsPeriodicPt ρ (minimalPeriod ρ x / 2) x := heq
      have hd := Nat.le_of_dvd (by omega) hp.minimalPeriod_dvd
      omega
    · intro x hx
      exact iterate_mem_finset_of_forall_mem hS hx _
    · intro x hx
      have hper := mem_periodicPts_and_minimalPeriod_le_card hinj hS hx
      obtain ⟨r, hr⟩ := key x hx
      rw [minimalPeriod_apply_iterate hper.1, ← iterate_add_apply]
      have : minimalPeriod ρ x / 2 + minimalPeriod ρ x / 2 = minimalPeriod ρ x := by omega
      rw [this]
      exact iterate_minimalPeriod
  have h1 : ((∑ x ∈ S, m x : ℤ) : ZMod 2) = 1 := ZMod.intCast_eq_one_iff_odd.2 hodd
  rw [Int.cast_sum, h0] at h1
  exact absurd h1 (by decide)

end O
end PadicSections
