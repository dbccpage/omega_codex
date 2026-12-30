import Mathlib

namespace PadicSections
namespace G
namespace WildInertiaLayer

theorem wild {T : Type} [Field T] (W : ValuationSubring T) (τ : AddMonoid.End T) (S : AddSubgroup T)
    (hS : ∀ z ∈ S, τ z ∈ S) (hP : ∀ z ∈ S, z ≠ 0 → W.valuation (τ z - z) < W.valuation z)
    (N : ℕ) (hN1 : W.valuation (N : T) = 1) (hN : ∀ z ∈ S, (τ ^ N) z = z) :
    ∀ x ∈ S, τ x = x := by
  intro x hx
  by_contra hne
  set d : AddMonoid.End T := τ - 1 with hd
  have hdz : ∀ z, d z = τ z - z := fun z => rfl
  have hSd : ∀ z ∈ S, d z ∈ S := fun z hz => by rw [hdz]; exact S.sub_mem (hS z hz) hz
  have hmul : ∀ (a b : AddMonoid.End T) z, (a * b) z = a (b z) := fun _ _ _ => rfl
  have hsumap : ∀ (n : ℕ) (f : ℕ → AddMonoid.End T), (∑ k ∈ Finset.range n, f k) x =
      ∑ k ∈ Finset.range n, f k x := by
    intro n f; induction n with
    | zero => rfl
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]; rfl
  have hSk : ∀ k : ℕ, (d ^ k) x ∈ S := by
    intro k; induction k with
    | zero => simpa using hx
    | succ k ih => rw [pow_succ', hmul]; exact hSd _ ih
  have hdec : ∀ z ∈ S, W.valuation (d z) ≤ W.valuation z := by
    intro z hz
    by_cases h0 : z = 0
    · rw [h0, map_zero]
    · rw [hdz]; exact (hP z hz h0).le
  have hmono : ∀ k : ℕ, W.valuation ((d ^ (k + 2)) x) ≤ W.valuation ((d ^ 2) x) := by
    intro k; induction k with
    | zero => exact le_rfl
    | succ k ih =>
      refine le_trans ?_ ih
      rw [show k + 1 + 2 = (k + 2) + 1 by ring, pow_succ', hmul]
      exact hdec _ (hSk _)
  have hd1 : (d ^ 1) x ≠ 0 := by
    rw [pow_one, hdz, sub_ne_zero]; exact hne
  have hd2 : W.valuation ((d ^ 2) x) < W.valuation ((d ^ 1) x) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, pow_succ', hmul, hdz]
    exact hP _ (hSk 1) hd1
  have hτ : τ = d + 1 := by rw [hd]; abel
  have hsum := hN x hx
  rw [hτ, (Commute.one_right d).add_pow, hsumap] at hsum
  simp only [one_pow, mul_one] at hsum
  have hN0 : N ≠ 0 := by
    rintro rfl; simp at hN1
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hsum
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    AddMonoid.End.one_apply] at hsum
  have hc : ∀ (a : AddMonoid.End T) (n : ℕ) z, (a * (n : AddMonoid.End T)) z = (n : T) * a z := by
    intro a n z
    rw [hmul, AddMonoid.End.natCast_apply, map_nsmul, nsmul_eq_mul]
  simp only [hc] at hsum
  have h0 : (∑ k ∈ Finset.range M, ((M + 1).choose (k + 1 + 1) : T) * (d ^ (k + 1 + 1)) x) +
      ((M + 1 : ℕ) : T) * (d ^ 1) x = 0 := by
    simp only [zero_add, Nat.choose_one_right] at hsum
    rw [pow_one] at hsum ⊢; linear_combination hsum
  have hlt : W.valuation (∑ k ∈ Finset.range M, ((M + 1).choose (k + 1 + 1) : T) * (d ^ (k + 1 + 1)) x) <
      W.valuation (((M + 1 : ℕ) : T) * (d ^ 1) x) := by
    rw [map_mul, hN1, one_mul]
    apply Valuation.map_sum_lt _ ((Valuation.ne_zero_iff _).2 hd1)
    intro k _
    rw [map_mul]
    have hc1 : W.valuation (((M + 1).choose (k + 1 + 1) : ℕ) : T) ≤ 1 :=
      by simp
    calc _ ≤ W.valuation ((d ^ (k + 2)) x) := mul_le_of_le_one_left zero_le hc1
      _ ≤ _ := hmono k
      _ < _ := hd2
  have := Valuation.map_add_eq_of_lt_left _ hlt
  rw [add_comm, h0, map_zero, map_mul, hN1, one_mul] at this
  exact ((Valuation.ne_zero_iff _).2 hd1) this.symm

end WildInertiaLayer
end G
end PadicSections
