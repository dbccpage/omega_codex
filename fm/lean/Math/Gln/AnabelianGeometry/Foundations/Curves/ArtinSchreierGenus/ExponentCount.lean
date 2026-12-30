import Mathlib

namespace PadicSections
namespace G

def WeightedExponentSet (p d n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range p).filter (fun q => p * q.1 + d * q.2 ≤ n)

theorem card_filter_range_mul_le {p m n : ℕ} (hp : 1 ≤ p) (hm : m ≤ n) :
    ((Finset.range (n + 1)).filter (fun i => p * i ≤ m)).card = m / p + 1 := by
  have : (Finset.range (n + 1)).filter (fun i => p * i ≤ m) = Finset.range (m / p + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, h⟩
      have : i ≤ m / p := (Nat.le_div_iff_mul_le (by omega)).2 (by linarith [mul_comm p i])
      omega
    · intro h
      have h1 : i ≤ m / p := by omega
      have h2 : p * i ≤ m := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < p)).1 h1
        linarith [mul_comm p i]
      refine ⟨?_, h2⟩
      have : i ≤ p * i := Nat.le_mul_of_pos_left i (by omega)
      omega
  rw [this, Finset.card_range]

theorem card_weightedExponentSet_eq_sum {p d n : ℕ} (hp : 1 ≤ p) (hn : d * (p - 1) ≤ n) :
    (WeightedExponentSet p d n).card = ∑ j ∈ Finset.range p, ((n - d * j) / p + 1) := by
  unfold WeightedExponentSet
  rw [Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : d * j ≤ n := by
    have : j ≤ p - 1 := by simp at hj; omega
    exact le_trans (Nat.mul_le_mul_left d this) hn
  rw [← card_filter_range_mul_le hp (show n - d * j ≤ n by omega), Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  congr 1
  apply propext
  omega

theorem sum_sub_mul_mod_eq_sum_range_of_coprime {p d n : ℕ} (hp : 1 ≤ p) (hc : Nat.Coprime p d) (hn : d * (p - 1) ≤ n) :
    ∑ j ∈ Finset.range p, (n - d * j) % p = ∑ r ∈ Finset.range p, r := by
  have hle : ∀ j ∈ Finset.range p, d * j ≤ n := fun j hj => by
    have : j ≤ p - 1 := by simp at hj; omega
    exact le_trans (Nat.mul_le_mul_left d this) hn
  have inj : Set.InjOn (fun j => (n - d * j) % p) (Finset.range p : Set ℕ) := by
    intro j hj j' hj' h
    simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
    have hj1 := hle j (by simpa using hj)
    have hj2 := hle j' (by simpa using hj')
    have h0 : (n - d * j) ≡ (n - d * j') [MOD p] := h
    have h1 := (h0.add_right (d * j)).add_right (d * j')
    rw [show n - d * j + d * j + d * j' = n + d * j' by omega,
      show n - d * j' + d * j + d * j' = n + d * j by omega] at h1
    have h2 := Nat.ModEq.add_left_cancel' n h1
    have h3 := Nat.ModEq.cancel_left_of_coprime hc h2
    have := Nat.mod_eq_of_lt hj
    have := Nat.mod_eq_of_lt hj'
    unfold Nat.ModEq at h3
    omega
  have himg : (Finset.range p).image (fun j => (n - d * j) % p) = Finset.range p := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      simp only [Finset.mem_image] at hr
      obtain ⟨j, -, rfl⟩ := hr
      simp only [Finset.mem_range]
      exact Nat.mod_lt _ (by omega)
    · rw [Finset.card_image_of_injOn inj]
  conv_rhs => rw [← himg]
  rw [Finset.sum_image inj]

theorem two_mul_card_weightedExponentSet_add {p d n : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d) (hc : Nat.Coprime p d) (hn : d * (p - 1) ≤ n) :
    2 * (WeightedExponentSet p d n).card + (p - 1) * (d - 1) = 2 * (n + 1) := by
  rw [card_weightedExponentSet_eq_sum hp hn]
  have hle : ∀ j ∈ Finset.range p, d * j ≤ n := fun j hj => by
    have : j ≤ p - 1 := by simp at hj; omega
    exact le_trans (Nat.mul_le_mul_left d this) hn
  have hres := sum_sub_mul_mod_eq_sum_range_of_coprime hp hc hn
  have hdm : ∀ j ∈ Finset.range p, p * ((n - d * j) / p) + (n - d * j) % p + d * j = n :=
    fun j hj => by have := Nat.div_add_mod (n - d * j) p; have := hle j hj; omega
  have hs := Finset.sum_congr rfl hdm
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_add_distrib,
    Finset.sum_add_distrib, hres, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have hid := Finset.sum_range_id_mul_two p
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  set Q := ∑ j ∈ Finset.range p, (n - d * j) / p
  set R := ∑ r ∈ Finset.range p, r
  have hR : 2 * R = p * (p - 1) := by rw [← hid]; ring
  have key : p * (2 * Q) + p * (p - 1) + d * (p * (p - 1)) = p * (2 * n) := by
    rw [← hR]
    have : 2 * (p * Q + R + d * R) = 2 * (p * n) := by
      rw [← hs]; try ring
    nlinarith [this]
  have key2 : 2 * Q + (p - 1) + d * (p - 1) = 2 * n := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p by omega)
    rw [← key]; ring
  have : (p - 1) * (d - 1) + 2 * (p - 1) = (p - 1) + d * (p - 1) := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  omega

end G
end PadicSections
