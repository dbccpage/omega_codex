import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.MultiplicationTable

noncomputable section

namespace PadicSections
namespace V

theorem card_filter_mul_add_le_range (n d k : ℕ) (hn : 0 < n) (hd : d ≤ k) :
    ((Finset.range (k + 1)).filter (fun a => n * a + d ≤ k)).card = (k - d) / n + 1 := by
  have e : (Finset.range (k + 1)).filter (fun a => n * a + d ≤ k) =
      Finset.range ((k - d) / n + 1) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    rw [Nat.le_div_iff_mul_le hn, mul_comm n a]
    have h1 : a ≤ a * n := Nat.le_mul_of_pos_right a hn
    generalize a * n = t at h1 ⊢
    omega
  rw [e, Finset.card_range]

theorem count_div (n q i Q ρ : ℕ) (hi : i < n) (hρ : ρ < n)
    (hle : n * q + i ≤ n * Q + ρ) :
    (n * Q + ρ - (n * q + i)) / n + q + (if ρ < i then 1 else 0) = Q := by
  by_cases h : ρ < i
  · rw [if_pos h]
    have hqQ : q < Q := by
      by_contra hc
      have h2 := Nat.mul_le_mul_left n (not_lt.1 hc)
      omega
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hqQ
    have h3 : (n * (q + e + 1) + ρ - (n * q + i)) / n = e := by
      apply Nat.div_eq_of_lt_le
      · rw [mul_add, mul_add, mul_one, mul_comm e n]
        omega
      · rw [mul_add, mul_add, mul_one, add_mul, one_mul, mul_comm e n]
        omega
    omega
  · rw [if_neg h]
    have hqQ : q ≤ Q := by
      by_contra hc
      have h2 := Nat.mul_le_mul_left n (not_le.1 hc : Q + 1 ≤ q)
      rw [Nat.mul_succ] at h2
      omega
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hqQ
    have h3 : (n * (q + e) + ρ - (n * q + i)) / n = e := by
      apply Nat.div_eq_of_lt_le
      · rw [mul_add, mul_comm e n]
        omega
      · rw [mul_add, add_mul, one_mul, mul_comm e n]
        omega
    omega

theorem card_weight_le_eq_sub_poleOrderGapCount (m : ℕ) (d : Fin (m + 1) → ℕ) (hmod : ∀ i, d i % (m + 1) = (i : ℕ))
    (k : ℕ) (hk : ∀ i, d i ≤ k) :
    (((Finset.range (k + 1) ×ˢ (Finset.univ : Finset (Fin (m + 1)))).filter
      (fun a => (m + 1) * a.1 + d a.2 ≤ k)).card : ℤ) = k + 1 - PoleOrderGapCount d := by
  classical
  have hn : 0 < m + 1 := Nat.succ_pos m
  have hcard : ((Finset.range (k + 1) ×ˢ (Finset.univ : Finset (Fin (m + 1)))).filter
      (fun a => (m + 1) * a.1 + d a.2 ≤ k)).card = ∑ i, ((k - d i) / (m + 1) + 1) := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter]
    exact card_filter_mul_add_le_range (m + 1) (d i) k hn (hk i)
  have hi_eq : ∀ i : Fin (m + 1), (k - d i) / (m + 1) + d i / (m + 1) +
      (if k % (m + 1) < (i : ℕ) then 1 else 0) = k / (m + 1) := by
    intro i
    have h1 := count_div (m + 1) (d i / (m + 1)) (d i % (m + 1)) (k / (m + 1))
      (k % (m + 1)) (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
      (by rw [Nat.div_add_mod, Nat.div_add_mod]; exact hk i)
    rwa [Nat.div_add_mod, Nat.div_add_mod, hmod i] at h1
  have hsum := Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin (m + 1)))) => hi_eq i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum
  have hb : ∑ i : Fin (m + 1), (if k % (m + 1) < (i : ℕ) then 1 else 0) = m - k % (m + 1) := by
    rw [Finset.sum_boole, Nat.cast_id]
    have e : (Finset.univ.filter fun i : Fin (m + 1) => k % (m + 1) < (i : ℕ)) =
        Finset.Ioi ⟨k % (m + 1), Nat.mod_lt _ hn⟩ := by
      ext i
      simp [Fin.lt_def]
    rw [e, Fin.card_Ioi]
    simp
  have hk' := Nat.div_add_mod k (m + 1)
  have hρ := Nat.mod_lt k hn
  have hnat : ∑ i, ((k - d i) / (m + 1) + 1) + ∑ i, d i / (m + 1) = k + 1 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    rw [hb] at hsum
    generalize (m + 1) * (k / (m + 1)) = W at hsum hk'
    omega
  unfold PoleOrderGapCount
  rw [hcard]
  have h6 := congrArg (fun n : ℕ => (n : ℤ)) hnat
  push_cast at h6 ⊢
  linarith

end V
end PadicSections
