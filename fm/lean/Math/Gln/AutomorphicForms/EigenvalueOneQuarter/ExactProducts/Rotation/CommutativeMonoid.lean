import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Rotation.BinomialEstimates

open Finset
open scoped NNReal

noncomputable section

namespace ExactProducts

variable {M : Type*} [AddCommMonoid M] [DistribMulAction ℝ≥0 M]

structure IsVarianceBound (V : M → ℝ → Prop) : Prop where
  mono : ∀ {m s s'}, V m s → s ≤ s' → V m s'
  exists_bound : ∀ m, ∃ s, V m s
  zero : V 0 0
  add : ∀ {m m' s s'}, V m s → V m' s' → V (m + m') (s + s')
  smul : ∀ {m s} (t : ℝ≥0), V m s → V (t • m) ((t : ℝ) ^ 2 * s)

namespace IsVarianceBound

variable {V : M → ℝ → Prop} (hV : IsVarianceBound V)
include hV

theorem nsmul {m : M} {s : ℝ} (h : V m s) (r : ℕ) : V (r • m) (r * s) := by
  induction r with
  | zero => simpa using hV.zero
  | succ r ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact hV.add ih h

theorem sum {ι : Type*} (I : Finset ι) {m : ι → M} {s : ι → ℝ} (h : ∀ i, V (m i) (s i)) :
    V (∑ i ∈ I, m i) (∑ i ∈ I, s i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hV.zero
  | insert i I hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact hV.add (h i) ih

theorem sum_sum (I : Finset ℕ) (r : ℕ → ℕ → ℕ) (t : ℕ → ℕ → ℝ≥0) {m : M} {s b : ℝ} (h : V m s)
    (hs : 0 ≤ s) (hb : ∑ j ∈ I, ∑ k ∈ I, (r j k : ℝ) * (t j k : ℝ) ^ 2 ≤ b) :
    V (∑ j ∈ I, ∑ k ∈ I, r j k • t j k • m) (b * s) := by
  refine hV.mono (hV.sum I fun j => hV.sum I fun k => hV.nsmul (hV.smul (t j k) h) (r j k)) ?_
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right hb hs)
  simp only [sum_mul, mul_assoc]

end IsVarianceBound

def rotScale (c : ℝ≥0) : ℝ≥0 := (NNReal.sqrt (1 + c ^ 2))⁻¹

theorem rotScale_unit (c : ℝ≥0) : (c * rotScale c) ^ 2 + rotScale c ^ 2 = 1 := by
  have pos : 1 + c ^ 2 ≠ 0 := by positivity
  rw [mul_pow, ← add_one_mul, rotScale, inv_pow, NNReal.sq_sqrt, add_comm, mul_inv_cancel₀ pos]

variable (M) in
def rotEnd (c : ℝ≥0) : AddMonoid.End M :=
  DistribMulAction.toAddMonoidEnd ℝ≥0 M (c * rotScale c) +
    DistribMulAction.toAddMonoidEnd ℝ≥0 M (rotScale c)

theorem rotEnd_apply (c : ℝ≥0) (m : M) :
    rotEnd M c m = (c * rotScale c) • m + rotScale c • m := rfl

theorem rotEnd_pow_apply (c : ℝ≥0) (n : ℕ) (m : M) :
    (rotEnd M c ^ n) m = ∑ j ∈ range (n + 1), n.choose j • (c ^ j * rotScale c ^ n) • m := by
  have comm : Commute (DistribMulAction.toAddMonoidEnd ℝ≥0 M (c * rotScale c))
      (DistribMulAction.toAddMonoidEnd ℝ≥0 M (rotScale c)) := (Commute.all _ _).map _
  rw [rotEnd, comm.add_pow]
  refine (AddMonoidHom.finsetSum_apply _ _ _).trans (sum_congr rfl fun j hj => ?_)
  have split : c ^ j * rotScale c ^ n = (c * rotScale c) ^ j * rotScale c ^ (n - j) := by
    rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hj))]
  rw [← map_pow, ← map_pow, ← map_mul, ← split, ← Nat.cast_comm, ← nsmul_eq_mul]
  rfl

theorem rotationEnd_pow_eq_sum_binomialCoeff (c : ℝ≥0) (n : ℕ) (m : M) :
    (rotEnd M c ^ n) m = ∑ j ∈ range (n + 2), binomialCoeff n j • (c ^ j * rotScale c ^ n) • m := by
  rw [sum_range_succ, rotEnd_pow_apply]
  simp [binomialCoeff]

theorem rotationEnd_pow_smul_eq_sum_shiftedBinomialCoeff (c : ℝ≥0) (n : ℕ) (m : M) :
    (rotEnd M c ^ n) (c • m) = ∑ j ∈ range (n + 2), shiftedBinomialCoeff n j • (c ^ j * rotScale c ^ n) • m := by
  rw [sum_range_succ', rotEnd_pow_apply, shiftedBinomialCoeff_zero, zero_nsmul, add_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [shiftedBinomialCoeff_succ, smul_smul, pow_succ, mul_right_comm]

theorem rotEnd_pow_smul (c t : ℝ≥0) (n : ℕ) (m : M) :
    (rotEnd M c ^ n) (t • m) = t • (rotEnd M c ^ n) m := by
  rw [rotEnd_pow_apply, rotEnd_pow_apply, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_comm t (n.choose j), smul_smul, smul_smul, mul_comm t]

theorem sum_smul_sum (c₀ c₁ : ℝ≥0) (n : ℕ) (I : Finset ℕ) (a b : ℕ → ℕ) (m : M) :
    ∑ j ∈ I, a j • (c₀ ^ j * rotScale c₀ ^ n) • ∑ k ∈ I, b k • (c₁ ^ k * rotScale c₁ ^ n) • m =
      ∑ j ∈ I, ∑ k ∈ I, (a j * b k) • normalisedMonomial c₀ c₁ n j k • m := by
  refine sum_congr rfl fun j _ => ?_
  rw [smul_sum, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  have scale : c₀ ^ j * rotScale c₀ ^ n * (c₁ ^ k * rotScale c₁ ^ n) = normalisedMonomial c₀ c₁ n j k := by
    rw [normalisedMonomial, NNReal.sqrt_mul, rotScale, rotScale, div_eq_mul_inv, mul_pow, mul_inv, inv_pow,
      inv_pow, mul_mul_mul_comm]
  rw [smul_comm _ (b k), smul_smul (a j), smul_smul _ _ m, scale]

theorem rotEnd_pow_pow (c₀ c₁ : ℝ≥0) (n : ℕ) (m : M) :
    (rotEnd M c₀ ^ n) ((rotEnd M c₁ ^ n) m) =
      ∑ j ∈ range (n + 2), ∑ k ∈ range (n + 2), doubleBinomialCoeff n j k • normalisedMonomial c₀ c₁ n j k • m := by
  rw [rotationEnd_pow_eq_sum_binomialCoeff c₀, rotationEnd_pow_eq_sum_binomialCoeff c₁, sum_smul_sum]
  rfl

theorem rotEnd_pow_pow_rotate (c₀ c₁ : ℝ≥0) (n : ℕ) (m : M) :
    (rotEnd M c₀ ^ n) ((rotEnd M c₁ ^ n) (c₀ • m + c₁ • m)) =
      ∑ j ∈ range (n + 2), ∑ k ∈ range (n + 2), shiftedDoubleBinomialCoeff n j k • normalisedMonomial c₀ c₁ n j k • m := by
  rw [map_add, map_add, rotEnd_pow_smul c₁ c₀, rotationEnd_pow_smul_eq_sum_shiftedBinomialCoeff c₀, rotationEnd_pow_smul_eq_sum_shiftedBinomialCoeff c₁,
    rotationEnd_pow_eq_sum_binomialCoeff c₀, rotationEnd_pow_eq_sum_binomialCoeff c₁ n m, sum_smul_sum, sum_smul_sum]
  simp only [shiftedDoubleBinomialCoeff, add_nsmul, sum_add_distrib]

theorem le_of_forall_le_convex {a b B : ℝ} (h : ∀ ε, 0 < ε → ε ≤ 1 → a ≤ (1 - ε) * b + ε * B) :
    a ≤ b := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have pos : 0 < η + |B - b| := by positivity
  have key := h (η / (η + |B - b|)) (by positivity)
    (div_le_one_of_le₀ (le_add_of_nonneg_right (abs_nonneg _)) pos.le)
  have small : η / (η + |B - b|) * (B - b) ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ pos]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_left hη.le)) hη.le
  linarith

theorem apply_rotate_add {φ : M → ℝ} {V : M → ℝ → Prop} (hV : IsVarianceBound V)
    (rotated : ∀ d₀ d₁ : ℝ≥0, d₀ ^ 2 + d₁ ^ 2 = 1 → ∀ m, φ (d₀ • m + d₁ • m) = φ m)
    (exchange : ∀ S, ∃ B, ∀ ε, 0 < ε → ε ≤ 1 → ∀ w z z', V w S → V z (ε ^ 2) → V z' (ε ^ 2) →
      φ (w + z) ≤ (1 - ε) * φ (w + z') + ε * B)
    {c₀ c₁ : ℝ≥0} (unit : c₀ ^ 2 + c₁ ^ 2 = 1) (m y : M) :
    φ (c₀ • m + c₁ • m + y) = φ (m + y) := by
  have value (c n x) : φ ((rotEnd M c ^ n) x) = φ x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ']; exact (rotated _ _ (rotScale_unit c) _).trans ih
  have variance (c n x s) (h : V x s) : V ((rotEnd M c ^ n) x) s := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [pow_succ']
      refine hV.mono (hV.add (hV.smul (c * rotScale c) ih) (hV.smul (rotScale c) ih)) ?_
      have one : ((c * rotScale c : ℝ≥0) : ℝ) ^ 2 + (rotScale c : ℝ) ^ 2 = 1 := by
        exact_mod_cast rotScale_unit c
      rw [← add_mul, one, one_mul]
  obtain ⟨s₀, h₀⟩ := hV.exists_bound m
  obtain ⟨S, hy⟩ := hV.exists_bound y
  have hm : V m (max s₀ 1) := hV.mono h₀ (le_max_left _ _)
  have hs : 0 < max s₀ 1 := lt_max_of_lt_right one_pos
  generalize max s₀ 1 = s at hm hs
  obtain ⟨B, hB⟩ := exchange (S + 4 * s)
  have key (ε : ℝ) (pos : 0 < ε) : ∃ w z z', V w (S + 4 * s) ∧ V z (ε ^ 2) ∧ V z' (ε ^ 2) ∧
      φ (w + z) = φ (m + y) ∧ φ (w + z') = φ (c₀ • m + c₁ • m + y) := by
    obtain ⟨n, common, left, right⟩ := exists_rot_numbers unit (η := ε ^ 2 / s) (by positivity)
    refine ⟨_, _, _, hV.add (variance c₀ n _ _ (variance c₁ n _ _ hy))
      (hV.sum_sum _ _ _ hm hs.le common),
      hV.mono (hV.sum_sum _ _ _ hm hs.le left) (div_mul_cancel₀ _ hs.ne').le,
      hV.mono (hV.sum_sum _ _ _ hm hs.le right) (div_mul_cancel₀ _ hs.ne').le, ?_, ?_⟩
    · rw [← value c₁ n (m + y), ← value c₀ n ((rotEnd M c₁ ^ n) (m + y)), add_comm m y, map_add,
        map_add, rotEnd_pow_pow c₀ c₁ n m, add_assoc]
      simp only [← sum_add_distrib, ← add_nsmul]
      congr! 5
      omega
    · rw [← value c₁ n (_ + y), ← value c₀ n ((rotEnd M c₁ ^ n) (_ + y)), add_comm _ y,
        map_add _ y, map_add _ ((rotEnd M c₁ ^ n) y), rotEnd_pow_pow_rotate c₀ c₁ n m, add_assoc]
      simp only [← sum_add_distrib, ← add_nsmul]
      congr! 5
      omega
  refine le_antisymm (le_of_forall_le_convex (B := B) fun ε pos le => ?_)
    (le_of_forall_le_convex (B := B) fun ε pos le => ?_)
  all_goals obtain ⟨w, z, z', hw, hz, hz', eq, eq'⟩ := key ε pos
  · rw [← eq, ← eq']
    exact hB ε pos le w z' z hw hz' hz
  · rw [← eq, ← eq']
    exact hB ε pos le w z z' hw hz hz'

end ExactProducts
