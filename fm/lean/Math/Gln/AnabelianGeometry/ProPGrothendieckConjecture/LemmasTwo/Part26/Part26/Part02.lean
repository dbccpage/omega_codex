import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part27

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.Z
open Polynomial

variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]

theorem mul_lt_mul_of_lt_of_le_of_ne_zero {a b c d : Γ} (h1 : a < b) (h2 : c ≤ d) (hd : d ≠ 0) : a * c < b * d :=
  lt_of_le_of_lt (mul_le_mul' le_rfl h2) (mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hd))

theorem valuation_sum_Ico_upper_part_lt (v : Valuation F Γ) (a : ℕ → F) (n s : ℕ) (hs : s ≤ n)
    (h1 : ∀ i, v (a i) ≤ v (a s)) (h2 : ∀ j, s < j → v (a j) < v (a s)) (h0 : v (a s) ≠ 0)
    (x : F) (hx : ∑ i ∈ Finset.range (n + 1), a i * x ^ i = 0) :
    (v x ≤ 1 → v (∑ j ∈ Finset.Ico s (n + 1), a j * x ^ (j - s) - a s) < v (a s)) ∧
    (1 < v x → v (∑ j ∈ Finset.Ico s (n + 1), a j * x ^ (j - s)) < v (a s)) := by
  constructor
  · intro hv
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.sub_self, pow_zero, mul_one, add_sub_cancel_left]
    refine v.map_sum_lt h0 fun j hj => ?_
    rw [map_mul, map_pow]
    have := h2 j (by have := (Finset.mem_Ico.1 hj).1; omega)
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' hv _)) this
  · intro hv
    have hx0 : v x ≠ 0 := ne_zero_of_lt hv
    have e : x ^ s * ∑ j ∈ Finset.Ico s (n + 1), a j * x ^ (j - s)
        = -∑ i ∈ Finset.range s, a i * x ^ i := by
      have h3 := Finset.sum_range_add_sum_Ico (fun i => a i * x ^ i) (show s ≤ n + 1 by omega)
      rw [hx] at h3
      have h4 : x ^ s * ∑ j ∈ Finset.Ico s (n + 1), a j * x ^ (j - s)
          = ∑ j ∈ Finset.Ico s (n + 1), a j * x ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have := (Finset.mem_Ico.1 hj).1
        rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' this]
      rw [h4]; linear_combination h3
    have h5 : v (∑ i ∈ Finset.range s, a i * x ^ i) < v x ^ s * v (a s) := by
      refine v.map_sum_lt (mul_ne_zero (pow_ne_zero _ hx0) h0) fun i hi => ?_
      rw [map_mul, map_pow, mul_comm]
      exact mul_lt_mul_of_lt_of_le_of_ne_zero (pow_lt_pow_right₀ hv (Finset.mem_range.1 hi)) (h1 i) h0
    have h6 := congrArg v e
    rw [map_mul, map_pow, Valuation.map_neg] at h6
    rw [← h6] at h5
    exact lt_of_mul_lt_mul_left' h5

def isDominantValuationIndex (v : Valuation F Γ) (d : ℕ → F) (k : ℕ) : Prop :=
  v (d k) ≠ 0 ∧ ∀ i, i ≠ k → v (d i) < v (d k)

theorem df_step (v : Valuation F Γ) {d d' : ℕ → F} {r z : F} {k : ℕ} (h : isDominantValuationIndex v d k)
    (h0 : d' 0 = -(r * d 0)) (hS : ∀ i, d' (i + 1) = z * d i - r * d (i + 1))
    (hr : v r ≠ v z) : ∃ k', isDominantValuationIndex v d' k' := by
  have hle : ∀ i, v (d i) ≤ v (d k) := fun i => by
    by_cases e : i = k
    · rw [e]
    · exact (h.2 i e).le
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · have hz : v z ≠ 0 := ne_zero_of_lt hlt
    have hk : v (d' (k + 1)) = v z * v (d k) := by
      rw [hS, Valuation.map_sub_eq_of_lt_left, map_mul]
      rw [map_mul, map_mul]; exact mul_lt_mul_of_lt_of_le_of_ne_zero hlt (hle _) h.1
    refine ⟨k + 1, by rw [hk]; exact mul_ne_zero hz h.1, fun i hi => ?_⟩
    rw [hk]
    rcases i with _ | j
    · rw [h0, Valuation.map_neg, map_mul]; exact mul_lt_mul_of_lt_of_le_of_ne_zero hlt (hle 0) h.1
    · rw [hS]
      refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_)
      · rw [map_mul]; exact mul_lt_mul_of_pos_left (h.2 j (by omega)) (zero_lt_iff.2 hz)
      · rw [map_mul]; exact mul_lt_mul_of_lt_of_le_of_ne_zero hlt (hle _) h.1
  · have hr0 : v r ≠ 0 := ne_zero_of_lt hgt
    have hk : v (d' k) = v r * v (d k) := by
      rcases k with _ | j
      · rw [h0, Valuation.map_neg, map_mul]
      · rw [hS, Valuation.map_sub_eq_of_lt_right, map_mul]
        rw [map_mul, map_mul]; exact mul_lt_mul_of_lt_of_le_of_ne_zero hgt (h.2 j (by omega)).le h.1
    refine ⟨k, by rw [hk]; exact mul_ne_zero hr0 h.1, fun i hi => ?_⟩
    rw [hk]
    rcases i with _ | j
    · rw [h0, Valuation.map_neg, map_mul]; exact mul_lt_mul_of_pos_left (h.2 0 hi) (zero_lt_iff.2 hr0)
    · rw [hS]
      refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_)
      · rw [map_mul]; exact mul_lt_mul_of_lt_of_le_of_ne_zero hgt (hle j) h.1
      · rw [map_mul]; exact mul_lt_mul_of_pos_left (h.2 (j + 1) hi) (zero_lt_iff.2 hr0)

theorem df_fin (v : Valuation F Γ) {d f : ℕ → F} {z : F} {k : ℕ} (h : isDominantValuationIndex v d k)
    (hz : v z ≠ 0) (h0 : f 0 = -(z * d 0)) (hS : ∀ i, f (i + 1) = z * d i - z * d (i + 1)) :
    v (f (k + 1)) ≠ 0 ∧ v (f (k + 1) + f k) < v (f (k + 1)) := by
  have hk : v (f (k + 1)) = v z * v (d k) := by
    rw [hS, ← mul_sub, map_mul, Valuation.map_sub_eq_of_lt_left _ (h.2 (k + 1) (by omega))]
  refine ⟨by rw [hk]; exact mul_ne_zero hz h.1, ?_⟩
  rw [hk]
  rcases k with _ | j
  · have e : f (0 + 1) + f 0 = -(z * d 1) := by rw [hS, h0]; ring
    rw [e, Valuation.map_neg, map_mul]
    exact mul_lt_mul_of_pos_left (h.2 1 (by omega)) (zero_lt_iff.2 hz)
  · have e : f (j + 1 + 1) + f (j + 1) = z * (d j - d (j + 2)) := by rw [hS, hS]; ring
    rw [e, map_mul]
    exact mul_lt_mul_of_pos_left (lt_of_le_of_lt (v.map_sub _ _)
      (max_lt (h.2 j (by omega)) (h.2 (j + 2) (by omega)))) (zero_lt_iff.2 hz)

theorem exists_isDominantValuationIndex_coeff_prod (v : Valuation F Γ) (z : F) (T : Multiset F) (hT : ∀ r ∈ T, v r ≠ v z) :
    ∃ k, isDominantValuationIndex v (fun i => ((T.map fun r => X - C r).prod).coeff i * z ^ i) k := by
  induction T using Multiset.induction_on with
  | empty =>
    refine ⟨0, by simp, fun i hi => ?_⟩
    simp [Polynomial.coeff_one, hi]
  | cons r T ih =>
    obtain ⟨k, hk⟩ := ih (fun s hs => hT s (Multiset.mem_cons_of_mem hs))
    refine df_step v hk (r := r) (z := z) ?_ ?_ (hT r (Multiset.mem_cons_self r T))
    · simp [Multiset.map_cons, Multiset.prod_cons, mul_coeff_zero]
    · intro i
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [mul_comm (X - C r), coeff_mul_X_sub_C]; ring

theorem root_near_coeff_quotient_of_valuation_unique (v : Valuation F Γ) (z : F) (hz : z ≠ 0) (T : Multiset F)
    (hT : ∀ r ∈ T, v r ≠ v z) :
    ∃ k, (((z ::ₘ T).map fun r => X - C r).prod).coeff (k + 1) ≠ 0 ∧
      v (z + (((z ::ₘ T).map fun r => X - C r).prod).coeff k
        / (((z ::ₘ T).map fun r => X - C r).prod).coeff (k + 1)) < v z := by
  obtain ⟨k, hk⟩ := exists_isDominantValuationIndex_coeff_prod v z T hT
  have hvz : v z ≠ 0 := (Valuation.ne_zero_iff v).2 hz
  obtain ⟨a, b⟩ := df_fin v hk (z := z)
    (f := fun i => (((z ::ₘ T).map fun r => X - C r).prod).coeff i * z ^ i) hvz
    (by simp [Multiset.map_cons, Multiset.prod_cons, mul_coeff_zero])
    (by
      intro i
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [mul_comm (X - C z), coeff_mul_X_sub_C]; ring)
  refine ⟨k, ?_, ?_⟩
  · intro h; apply a; simp only [h, zero_mul, map_zero]
  · generalize (((z ::ₘ T).map fun r => X - C r).prod).coeff (k + 1) = p at a b ⊢
    generalize (((z ::ₘ T).map fun r => X - C r).prod).coeff k = q at b ⊢
    have hp : p ≠ 0 := by intro h; apply a; simp only [h, zero_mul, map_zero]
    have e1 : p * z ^ (k + 1) + q * z ^ k = (z + q / p) * (p * z ^ k) := by field_simp; ring
    have e2 : p * z ^ (k + 1) = z * (p * z ^ k) := by ring
    rw [e1, e2, map_mul, map_mul v z] at b
    exact lt_of_mul_lt_mul_right' b
end ProPGrothendieck.MotivicMarkedExtensions.T1.Z
