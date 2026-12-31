import Gln.GaussianModel.FiniteCovers.Companions.DigitInduction.TranslationDecomposition

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Ladder
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology Matrix MeasureTheory Real
open FiniteCoverTheory.Rigid hiding push
open Integers (window placesOver PrimePlace)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z} {ℓ : ℕ} [Fact ℓ.Prime]
  (B : Box T ℓ)

theorem lifts_top : ∀ᶠ m : ℕ in atTop, ∀ n, m = n + 1 → ∀ (N : ℕ) [NeZero N], N ^ 2 ≤ m → ∀ price,
    Lifts (B.Y price N 0 m) (B.Y price N 0 n) (top B.R B.M.D n) ((m : ℝ) ^ 2)⁻¹ := by
  obtain ⟨V, pV, row⟩ := B.exists_row_le
  have one : (1 : ℝ) < ℓ := one_lt_two.trans_le two_le_base
  have t := Tiny.rpow_neg (c := 4⁻¹) one (by simp)
  filter_upwards [(((tiny_perturbationRadius B.c t).mul_left (.const 2)).add (tiny_perturbationRadius B.c (t.mul_left (.const (B.M.D * V))))) 2, eventually_ge_atTop 4]
    with m small four n e N _ lN price
  have le : (ℓ : ℝ) ^ N / ℓ ^ n ≤ ℓ ^ (-(4⁻¹ * m : ℝ)) := by
    have : (4 * N + m : ℝ) ≤ 4 * n := mod_cast by nlinarith [two_mul_le_add_sq N 2]
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_sub base_pos]; gcongr; exacts [one.le, by linarith]
  unfold Box.Y; simp only [marks_zero]
  refine lifts T price (by positivity) (B.M.bddFlags_marks B.c _ .zero) (B.M.bddFlags_marks B.c _ .zero) (B.R.neutral_q _)
    (fun ζ => B.M.liesOn_marks B.c _ (S := (↑(digits B.M.D n (n + 1 : ℕ)))ᶜ) (dependsOn_univ _)
      (fun j m => by obtain ⟨_, _, _, _, _, rfl⟩ := mem_digits.1 m; simp; omega) (by simp) (by simp)) ((liesOn_ones _ _).compl disjoint_compl_right)
    (fun _ => pair_mark_nonneg B.c (B.M.plain .zero ..) (by simp)) fun ζ mem => le_trans ?_ (le_of_abs_le small)
  refine (B.M.d2_marks_level (N := N) (t := 1) B.c (fun _ => 1) .zero n.le_succ () ζ
    (inv_le_one_of_one_le₀ (one_le_sqrt.2 (mod_cast NeZero.pos N)))).trans' (by simp [e, top]) |>.trans ?_
  unfold Rigid.slack; gcongr 2 * perturbationRadius B.c ?_ + perturbationRadius B.c ?_
  · grw [← le, ← one_div]; gcongr; exact one_le_pow₀ one.le
  · grw [row _ (abs_pos_le mem), ← le]; exact le_of_eq (by ring)

variable [Values T] [LieValues T]

theorem blind_integral_mid_top_digit_le (A : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ n, m = n + 1 → ∀ (N : ℕ) [NeZero N], N ^ 2 ≤ m → ∀ price ≤ (m : ℝ) ^ A,
    ∀ h ∈ Set.Icc ((m : ℝ) ^ A)⁻¹ (m ^ A), ∀ ξ ≥ √m, ∀ P ≥ √m,
      ∫ z in unitBand Z ξ, ∫ ω, mid T (B.Y price N 0 m) (top B.R B.M.D n) h z ω ∂window D 1 P ≤ ((m : ℝ) ^ 2)⁻¹ ^ 2 := by
  choose C k P colours using mid_colours B
  obtain ⟨K, lK⟩ := Finite.exists_le k
  obtain ⟨c, c₁, c₂⟩ := exists_ge_ge (log ℓ) (B.r + B.a * (2 * B.r + 3))
  have pℓ : 0 < log ℓ := log_pos (one_lt_two.trans_le two_le_base)
  filter_upwards [blind_integral_mid_coordinate_flag_le B 0 A (18 * K + 19) B.r B.M.D, eventually_cast_ge 2, eventually_cast_ge (8 * B.M.D + 2), eventually_far one_pos one_half_pos,
    Moderate.le_exp (f := fun m => m ^ 18) (by moderate) (pℓ.trans_le c₁), eventually_all.2 fun l => (tendsto_root.eventually (colours l)).and
      ((eventually_cast_ge (C l)).and (Rigid.Ladder.eventually_sqrt_le ((P l + 1) * c) 0 pℓ))]
    with m blind two large far le all n e N _ lN price lp h lh ξ lξ P' lP
  have one : (1 : ℝ) ≤ m := by linarith
  have root : 1 ≤ √m := one_le_sqrt.2 one
  refine (blind N (by nlinarith) price lp h lh ((m : ℝ) ^ 5)⁻¹ (inv_pow_le_inv_pow_of_le one (by simp)) B.M.D (top B.R · n) (by simp [top, Rigid.digits])
    (fun j l => ⟨_, _, _, reads_restrict (digits j n (n + 1 : ℕ)), by simpa, B.R.flag_digits _⟩) (fun l => ?_) ξ lξ P' lP).trans
    (by grw [large]; exact le_of_eq (by field_simp))
  obtain ⟨colours, lC, small⟩ := all l
  obtain ⟨O, sub, ms, vol, key⟩ := colours (m ^ 18) (le_trans (mod_cast two) (Nat.le_self_pow (by simp) m))
  push_cast at vol key
  refine ⟨O, sub, ms, le_trans ?_ vol, fun z mem => (key N price h n (exp (c * √m)) (le _ (by simpa only [one_mul, sqrt_eq_rpow] using far))
    ?_ ?_ ?_ z mem).mono fun ω k => ?_⟩
  · rw [inv_pow, ← pow_mul]; exact inv_pow_le_inv_pow_of_le one (by linarith [lK l])
  · grw [← exp_log (base_pos (ℓ := ℓ)), ← exp_nat_mul, mul_comm, ← c₁, le_sqrt_of_sq_le (x := N) (y := m) (mod_cast lN)]
  · grw [show (2 : ℝ) ≤ exp 1 by linarith [add_one_le_exp 1], ← exp_nat_mul, ← exp_add, ← c₂, exp_le_exp]
    linarith [mul_nonneg (show (0 : ℝ) ≤ B.r + B.a * (B.r + 2) by positivity) (sub_nonneg.2 root)]
  · rw [← exp_log (base_pos (ℓ := ℓ)), ← exp_nat_mul, ← exp_nat_mul, exp_le_exp, show (n : ℝ) = m - 1 by simp [e]]; nlinarith only [small, c₁, pℓ, root]
  rw [← e] at k
  have := spread_nonneg T (Y := B.Y price N 0 m) (h := h) B.r z ω
  have cube : ((m : ℝ) ^ 18)⁻¹ ^ (3⁻¹ : ℝ) = ((m : ℝ) ^ 6)⁻¹ := by
    rw [pow_mul _ 6 3, ← inv_pow]; exact pow_rpow_inv_natCast (by positivity) three_ne_zero
  grw [k, lC, cube, ← pow_succ']; gcongr _ + ?_ + _ ^ ?_ * _; exacts [le_of_eq (by field_simp), by simp]

end FiniteCoverTheory.FrobeniusIntegralMatrices.Ladder
