import Gln.GaussianModel.FiniteCovers.Entropy.FlagCalculus.Sums

noncomputable section
namespace FiniteCoverTheory.Entropy
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives ProbabilityTheory Function Rules

variable {L : Lin} [World L] {C : Constants L} {G : Gauss C} {Ω A : Type} {α β κ₀ κ₁ : Type*}

namespace Model
variable (M : Model G Ω) (k : Ω → α) (k' : Ω → β) (k₀ : Ω → κ₀) (k₁ : Ω → κ₁) (γ : Equiv.Perm Ω) (s t : ℝ)

private theorem fst_factors : k.FactorsThrough fun x => (k x, k' x) := fun _ _ e => congr($e.1)
private theorem snd_factors : k'.FactorsThrough fun x => (k x, k' x) := fun _ _ e => congr($e.2)

theorem info_le_pair_flag [Fintype Ω] : info k k' ≤ 2 * pair (M.flag k) (M.flag k') := by
  have a := sq_nonneg (d2 (M.flag k + M.flag k') (M.flag fun x => (k x, k' x)))
  have b := le_pair_add_left (M.flag k) (M.flag k') (M.flag fun x => (k x, k' x))
  simp only [d2_sq, Flag.norm_add_sq, norm_flag_sq, M.pair_flag_of_factors (fst_factors k k'), M.pair_flag_of_factors (snd_factors k k')] at a b
  rw [info_eq]; linarith

theorem pair_flag_nonneg : 0 ≤ pair (M.flag k) (M.flag k') := by let := M.fintype; linarith [M.info_le_pair_flag k k', info_nonneg k k']

variable [Fintype Ω]

theorem pair_flag_le : pair (M.flag k) (M.flag k') ≤ info k k' := by
  obtain ⟨y, -, -, -, l, -, a, d⟩ := M.exists_part k k'
  have := le_pair_add_right (M.flag k) y (M.flag k')
  rw [a, M.pair_flag_of_factors (fst_factors k k'), Flag.pair_comm] at this
  rw [Real.le_sqrt (d2_nonneg ..) (info_nonneg ..), d2_sq, sq_of_law l (given_nonneg ..), norm_flag_sq] at d
  unfold info at *; linarith

theorem d2_flag_pair_right : d2 (M.flag k') (M.flag fun x => (k x, k' x)) = √(given k k') := by
  rw [M.d2_flag_of_factors (snd_factors k k'), given_of_factors (snd_factors k k'), given]

theorem d2_flag_pair_left : d2 (M.flag k) (M.flag fun x => (k x, k' x)) = √(given k' k) := by
  rw [M.d2_flag_of_factors (fst_factors k k'), given_of_factors (fst_factors k k'), given, ent_comm]

theorem d2_flag_le : d2 (M.flag k) (M.flag k') ≤ √(given k k') + √(given k' k) := by
  grw [d2_triangle _ (M.flag fun x => (k x, k' x)), d2_flag_pair_left, d2_comm, d2_flag_pair_right, add_comm]

theorem d2_flag_le_gap : d2 (M.flag k) (M.flag k') ≤ √(2 * gap k k') :=
  (M.d2_flag_le k k').trans (Real.le_sqrt_of_sq_le (add_sq_le.trans (by simp [gap, given_nonneg])))

theorem le_pair_flag_neg : -√(ent k * given k k') ≤ pair (M.flag k) (M.neg k') := by
  have := neg_le_of_abs_le (abs_pair_sub_le (M.flag k') (M.flag fun x => (k x, k' x)) (M.flag k))
  rwa [d2_flag_pair_right, norm_flag, Flag.pair_comm, Flag.pair_comm _ (M.flag k), M.pair_flag_of_factors (fst_factors k k'), ← pair_flag_neg,
    mul_comm, ← Real.sqrt_mul (ent_nonneg k)] at this

variable {k k' k₀ k₁}

theorem d2_add_sq_le (h : k₀.FactorsThrough k) (h' : k₀.FactorsThrough k') :
    d2 (M.flag k + M.flag k') (M.flag k₀ + M.flag fun x => (k x, k' x)) ^ 2 ≤ info k k' - ent k₀ := by
  grw [d2_sq, ← le_pair_add_add]
  simp only [Flag.norm_add_sq, norm_flag_sq, Flag.pair_comm _ (M.flag k₀), M.pair_flag_of_factors (fst_factors k k'),
    M.pair_flag_of_factors (snd_factors k k'), M.pair_flag_of_factors h, M.pair_flag_of_factors h',
    M.pair_flag_of_factors (k := k₀) (k' := fun x => (k x, k' x)) fun _ _ e => h congr($e.1)]
  linarith [M.pair_flag_le k k', info_eq k k']

variable (k k' k₀ k₁) in
structure _root_.FiniteCoverTheory.Entropy.Modular (η : ℝ) : Prop where
  left : given k₀ k ≤ η
  right : given k₀ k' ≤ η
  le_join : given k₁ (fun x => (k x, k' x)) ≤ η
  join_le : given (fun x => (k x, k' x)) k₁ ≤ η
  count : ent k + ent k' - ent k₀ - ent k₁ ≤ η

variable {η : ℝ} (h : Modular k k' k₀ k₁ η)
include h

theorem d2_flag_add_flag : d2 (M.flag k + M.flag k') (M.flag k₀ + M.flag k₁) ≤ 7 * √η := by
  have a : d2 (M.flag (fun x => (k₀ x, k x)) + M.flag fun x => (k₀ x, k' x)) (M.flag k₀ + M.flag fun x => (k₀ x, k x, k' x)) ≤ 2 * √η := by
    have e : ∀ x y, (k₀ x, k x, k' x) = (k₀ y, k y, k' y) ↔ ((k₀ x, k x), k₀ x, k' x) = ((k₀ y, k y), k₀ y, k' y) := by grind
    refine le_of_sq_le_sq ?_ (by positivity)
    grw [M.flag_congr e, M.d2_add_sq_le (fst_factors k₀ k) (fst_factors k₀ k'), mul_pow, Real.sq_sqrt ((given_nonneg ..).trans h.left), info_eq,
      ← ent_congr e]
    linarith [h.1, h.2, h.3, h.5, ent_pair k₀ k, ent_pair k₀ k', ent_le_add k₁ fun x => (k x, k' x), ent_mono (snd_factors k₀ fun x => (k x, k' x))]
  have b : d2 (M.flag fun x => (k₀ x, k x, k' x)) (M.flag k₁) ≤ 3 * √η := by
    grw [d2_triangle _ (M.flag fun x => (k x, k' x)), d2_comm, d2_flag_pair_right, d2_flag_le, h.3, h.4,
      given_mono (k := k₀) (k' := k₀) (by simp) (fst_factors k k'), h.1]
    linarith
  grw [d2_triangle _ (M.flag k₀ + M.flag fun x => (k₀ x, k x, k' x)), d2_add_add_le (M.flag k₀), b,
    d2_triangle (M.flag k + _) (M.flag (fun x => (k₀ x, k x)) + M.flag fun x => (k₀ x, k' x)), a, d2_add_add_le, d2_flag_pair_right, d2_flag_pair_right,
    h.1, h.2, d2_self]
  linarith

theorem d2_flag_add_neg : d2 (M.flag k + M.neg k') (M.flag k₀ + M.neg k₁) ≤ 7 * √η := by
  simpa only [flag_add_neg, Parallel.d2_add_total, Parallel.add, parallel_flag] using M.d2_flag_add_flag h

theorem d2_neg_add_neg : d2 (M.neg k + M.neg k') (M.neg k₀ + M.neg k₁) ≤ 7 * √η := by
  simpa only [neg, Parallel.add_total, Parallel.d2_add_total, Parallel.add, parallel_flag] using M.d2_flag_add_flag h

end Model
end FiniteCoverTheory.Entropy
