import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part15

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Polynomial
open AbsoluteGrothendieck.L0 (Qb)

section
variable {p : ℕ} [Fact p.Prime] {B : Type} [Field B] [Algebra (Qb p) B] {ν : AbsoluteValue B ℝ}

theorem h6_sub (h : NormalizedValueCondition p ν) (a b : B) : ν (a - b) ≤ max (ν a) (ν b) := by
  have := h.1 a (-b)
  rwa [← sub_eq_add_neg, ν.map_neg] at this

theorem h6_max (h : NormalizedValueCondition p ν) {a b : B} (hab : ν a < ν b) : ν (a + b) = ν b := by
  apply le_antisymm
  · exact (h.1 a b).trans (max_le hab.le le_rfl)
  · have h1 : ν b ≤ max (ν (a + b)) (ν a) := by
      have := h6_sub h (a + b) a
      rwa [add_sub_cancel_left] at this
    rcases le_max_iff.1 h1 with h2 | h2
    · exact h2
    · exact absurd h2 (not_le.2 hab)

theorem h6_sum (h : NormalizedValueCondition p ν) {ι : Type} (s : Finset ι) (f : ι → B) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, ν (f i) ≤ M) : ν (∑ i ∈ s, f i) ≤ M :=
  Finset.sum_induction f (fun x => ν x ≤ M) (fun a b ha hb => (h.1 a b).trans (max_le ha hb))
    (by rw [map_zero]; exact hM) hf

theorem val_pow_sub_pow_le_mul_pow (h : NormalizedValueCondition p ν) {x x0 : B} {R : ℝ} (hR : 1 ≤ R) (hx : ν x ≤ R) (hx0 : ν x0 ≤ R) (i : ℕ) :
    ν (x ^ i - x0 ^ i) ≤ ν (x - x0) * R ^ i := by
  have hR0 : 0 ≤ R := by linarith
  induction i with
  | zero =>
    simp only [pow_zero, sub_self, map_zero, mul_one]
    exact ν.nonneg _
  | succ i ih =>
    have e : x ^ (i + 1) - x0 ^ (i + 1) = x * (x ^ i - x0 ^ i) + (x - x0) * x0 ^ i := by ring
    rw [e]
    refine (h.1 _ _).trans (max_le ?_ ?_)
    · rw [map_mul, pow_succ]
      calc ν x * ν (x ^ i - x0 ^ i) ≤ R * (ν (x - x0) * R ^ i) := mul_le_mul hx ih (ν.nonneg _) hR0
        _ = ν (x - x0) * (R ^ i * R) := by ring
    · rw [map_mul, map_pow, pow_succ]
      refine mul_le_mul_of_nonneg_left ?_ (ν.nonneg _)
      calc ν x0 ^ i ≤ R ^ i := pow_le_pow_left₀ (ν.nonneg _) hx0 i
        _ ≤ R ^ i * R := le_mul_of_one_le_right (pow_nonneg hR0 i) hR

theorem h6_lip (h : NormalizedValueCondition p ν) {x x0 : B} {R A : ℝ} (hR : 1 ≤ R) (hx : ν x ≤ R) (hx0 : ν x0 ≤ R) (f : (Qb p)[X])
    (hA : ∀ i, ‖f.coeff i‖ ≤ A) : ν (aeval x f - aeval x0 f) ≤ ν (x - x0) * (A * R ^ f.natDegree) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hR0 : 0 ≤ R := by linarith
  rw [aeval_eq_sum_range, aeval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine h6_sum h _ _ (mul_nonneg (ν.nonneg _) (mul_nonneg hA0 (pow_nonneg hR0 _))) fun i hi => ?_
  rw [← smul_sub, Algebra.smul_def, map_mul, h.2]
  have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  calc ‖f.coeff i‖ * ν (x ^ i - x0 ^ i) ≤ A * (ν (x - x0) * R ^ i) :=
        mul_le_mul (hA i) (val_pow_sub_pow_le_mul_pow h hR hx hx0 i) (ν.nonneg _) hA0
    _ ≤ A * (ν (x - x0) * R ^ f.natDegree) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hi') (ν.nonneg _)) hA0
    _ = ν (x - x0) * (A * R ^ f.natDegree) := by ring

theorem h6_up (h : NormalizedValueCondition p ν) {x : B} {R A : ℝ} (hR : 1 ≤ R) (hx : ν x ≤ R) (f : (Qb p)[X])
    (hA : ∀ i, ‖f.coeff i‖ ≤ A) : ν (aeval x f) ≤ A * R ^ f.natDegree := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hR0 : 0 ≤ R := by linarith
  rw [aeval_eq_sum_range]
  refine h6_sum h _ _ (mul_nonneg hA0 (pow_nonneg hR0 _)) fun i hi => ?_
  rw [Algebra.smul_def, map_mul, h.2, map_pow]
  have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  exact mul_le_mul (hA i) ((pow_le_pow_left₀ (ν.nonneg _) hx i).trans (pow_le_pow_right₀ hR hi'))
    (pow_nonneg (ν.nonneg _) _) hA0

end

section
variable {p : ℕ} [Fact p.Prime]

def centreScale (z : Qb p) : Qb p := if ‖z‖ ≤ 1 then 1 else z⁻¹

theorem norm_centreScale (z : Qb p) : ‖centreScale z‖ = (max 1 ‖z‖)⁻¹ := by
  unfold centreScale
  split_ifs with hz
  · rw [max_eq_left hz, norm_one, inv_one]
  · rw [max_eq_right (not_le.1 hz).le, norm_inv]

theorem centreScale_ne_zero (z : Qb p) : centreScale z ≠ 0 := by
  intro h0
  have := norm_centreScale z
  rw [h0, norm_zero] at this
  have h1 : (0 : ℝ) < (max 1 ‖z‖)⁻¹ := inv_pos.2 (lt_of_lt_of_le one_pos (le_max_left _ _))
  linarith

theorem h6_free_norm {α z : Qb p} (hα : ‖α‖ ≤ 1) (h : 1 ≤ ‖α - z‖) : ‖α - z‖ = max 1 ‖z‖ := by
  by_cases hz : ‖z‖ ≤ 1
  · rw [max_eq_left hz]
    refine le_antisymm ?_ h
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max α (-z)).trans (max_le hα (by rw [norm_neg]; exact hz))
  · have hz' : ‖α‖ < ‖z‖ := lt_of_le_of_lt hα (not_le.1 hz)
    rw [max_eq_right (not_le.1 hz).le, sub_eq_add_neg,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact hz'.ne), norm_neg,
      max_eq_right hz'.le]

variable {B : Type} [Field B] [Algebra (Qb p) B] {ν : AbsoluteValue B ℝ}

def normalizedFactor (x : B) (z : Qb p) : B := algebraMap _ B (centreScale z) * (x - algebraMap _ B z)

theorem val_normalizedFactor (h : NormalizedValueCondition p ν) (x : B) (z : Qb p) : ν (normalizedFactor x z) = (max 1 ‖z‖)⁻¹ * ν (x - algebraMap _ B z) := by
  rw [normalizedFactor, map_mul, h.2, norm_centreScale]

theorem val_normalizedFactor_le (h : NormalizedValueCondition p ν) {x : B} {R : ℝ} (hR : 1 ≤ R) (hx : ν x ≤ R) (z : Qb p) : ν (normalizedFactor x z) ≤ R := by
  have hm : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [val_normalizedFactor h, inv_mul_le_iff₀ hm]
  have h1 : (1 : ℝ) ≤ max 1 ‖z‖ := le_max_left _ _
  refine (h6_sub h _ _).trans (max_le ?_ ?_)
  · exact hx.trans (le_mul_of_one_le_left (by linarith) h1)
  · rw [h.2]
    exact (le_max_right 1 ‖z‖).trans (le_mul_of_one_le_right hm.le hR)

theorem div_le_val_normalizedFactor (h : NormalizedValueCondition p ν) {x : B} {ρ Z : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hZ : 1 ≤ Z) (hx : ν x ≤ Z)
    (hr : ∀ c : Qb p, ρ ≤ ν (x - algebraMap _ B c)) (z : Qb p) : ρ / Z ≤ ν (normalizedFactor x z) := by
  have hm : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hZ0 : 0 < Z := by linarith
  rw [val_normalizedFactor h, le_inv_mul_iff₀ hm]
  by_cases hz : ‖z‖ ≤ Z
  · calc max 1 ‖z‖ * (ρ / Z) ≤ Z * (ρ / Z) := mul_le_mul_of_nonneg_right (max_le hZ hz) (div_pos hρ hZ0).le
      _ = ρ := by field_simp
      _ ≤ _ := hr z
  · have hz' : Z < ‖z‖ := not_le.1 hz
    have e : ν (x - algebraMap _ B z) = ‖z‖ := by
      rw [sub_eq_add_neg, h6_max h (by rw [ν.map_neg, h.2]; exact lt_of_le_of_lt hx hz'), ν.map_neg, h.2]
    rw [e, max_eq_right (by linarith)]
    have : ρ / Z ≤ 1 := by rw [div_le_one hZ0]; linarith
    exact mul_le_of_le_one_right (norm_nonneg _) this

theorem val_normalizedFactor_eq_one (h : NormalizedValueCondition p ν) {x : B} {α z : Qb p} (hα : ‖α‖ ≤ 1) (hz : 1 ≤ ‖α - z‖)
    (hx : ν (x - algebraMap _ B α) < 1) : ν (normalizedFactor x z) = 1 := by
  have hm : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have e : x - algebraMap _ B z = (x - algebraMap _ B α) + algebraMap _ B (α - z) := by rw [map_sub]; ring
  rw [val_normalizedFactor h, e, h6_max h (by rw [h.2]; linarith), h.2, h6_free_norm hα hz]
  exact inv_mul_cancel₀ hm.ne'

end
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
