import Gln.ForMathlib.Modular.Functions.LineUnit
import Gln.ForMathlib.Modular.Galois.Matrix
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane ModularForm Real Finset LaurentSeries
open ZMod (stdAddChar)
open scoped MatrixGroups

namespace Modular

variable {m : ℕ} {X Z : MatInt} {τ : ℍ}

theorem norm_deltaQuotient_mul_jInvariant_pow_le (hX : 0 < X.det) (hτ : 1 / 2 ≤ τ.im) {i : ℕ}
    (hi : i ≤ 1) : ‖deltaQuotient X τ * jInvariant (moebiusAct X τ) ^ i‖ ≤
      X.det ^ 12 * exp (log⁺ ‖jInvariant τ‖ + 76) := by
  obtain ⟨γ, high⟩ := ModularGroup.exists_one_half_le_im_smul (moebiusAct X τ)
  have invariant : slash 12 γ discriminant = discriminant := funext fun z => by
    simp [slash, moebiusAct_coe, discriminant_smul, ← ModularGroup.denom_apply, denom_ne_zero,
      -ModularGroup.sl_moeb]
  set Y := γ * X
  have le_denom : 1 / 2 ≤ ‖Y 1 0 * (τ : ℂ) + Y 1 1‖ :=
    le_norm_intCast_mul_add (denom_ne_zero_of_det_pos (by simpa [Y]) τ) (by norm_num) hτ
  set w := γ • moebiusAct X τ
  calc _ = (X.det / ‖Y 1 0 * (τ : ℂ) + Y 1 1‖) ^ 12 * ‖discriminant w * jInvariant w ^ i‖ *
        ‖discriminant τ‖⁻¹ := by
        rw [deltaQuotient, ← congrArg (slash 12 X) invariant, ← slash_mul _ hX, slash,
          moebiusAct_coe_mul γ hX, jInvariant_smul]
        simp [abs_of_pos, hX, Y, w, field, -ModularGroup.sl_moeb]
    _ ≤ (X.det * exp 1) ^ 12 * exp 27 * exp (log⁺ ‖jInvariant τ‖ + 37) := by
        grw [← le_denom, norm_discriminant_mul_pow_le high hi, inv_norm_discriminant_le hτ,
          ← exp_one_gt_two, one_div, div_inv_eq_mul]
    _ = _ := by
        simp only [mul_pow, mul_assoc, ← exp_nat_mul, ← exp_add]
        ring_nf

theorem card_heckeReps_le (m : ℕ) : #(heckeReps m) ≤ m ^ 2 := by
  rw [card_eq_sum_ones, sum_heckeReps]
  simpa [Nat.sum_divisorsAntidiagonal' fun _ d => d, ArithmeticFunction.sigma_one_apply]
    using ArithmeticFunction.sigma_le_pow_succ 1 m

section Sum

variable [NeZero m] {i : ℕ} (hi : i ≤ 1) (Y : MatMod m)
include hi

theorem mul_deltaQuotientSum_mem {O : ValuationSubring ℂ} {s : ℂ} (hs : s ∈ O)
    (hsj : s * jInvariant τ ∈ O) : s * deltaQuotientSum i Y τ ∈ O := by
  obtain ⟨u, hu, u_eq, pole_le⟩ := exists_coe_eq_deltaQuotientSum m hi
  simpa [u_eq] using pow_mul_apply_mem_valuationSubring (a := 1) hu.mem_forms
    (hu.mem_coeffSubring_valuationSubring O) pole_le hs hsj Y

theorem norm_map_deltaQuotientSum_le (σ : ℂ ≃+* ℂ) (τ : ℍ) :
    ‖σ (deltaQuotientSum i Y τ)‖ ≤ exp (log⁺ ‖σ (jInvariant τ)‖ + 14 * log m + 76) := by
  obtain ⟨u, hu, u_eq, -⟩ := exists_coe_eq_deltaQuotientSum m hi
  obtain ⟨τ', hj, le_im⟩ := exists_eq_jInvariant_and_le_im (σ (jInvariant τ))
  obtain ⟨M, hM⟩ := exists_isGaloisMatrix hj m
  have term_le {X} (hX : X ∈ heckeReps m) : ‖deltaQuotient X τ' *
      jInvariant (moebiusAct X τ') ^ i‖ ≤
      m ^ 12 * exp (log⁺ ‖jInvariant τ'‖ + 76) := by
    grw [norm_deltaQuotient_mul_jInvariant_pow_le (det_pos_of_mem_heckeReps hX) (by linarith) hi,
      det_of_mem_heckeReps hX, Int.cast_natCast]
  calc _ = ‖deltaQuotientSum i (M * Y) τ'‖ := by rw [hM.map_apply ⟨u, hu, funext u_eq⟩]
    _ ≤ m ^ 2 * (m ^ 12 * exp (log⁺ ‖jInvariant τ'‖ + 76)) := by
        grw [deltaQuotientSum,
          norm_sum_le_of_le _ fun X hX => term_le (mem_filter.1 hX).1, sum_const,
          nsmul_eq_mul, card_filter_le, card_heckeReps_le, Nat.cast_pow]
    _ = _ := by
        rw [hj, ← mul_assoc, ← pow_add, ← exp_log (x := m ^ _) (by positivity [NeZero.pos m]),
          ← exp_add, log_pow]
        ring_nf

end Sum

noncomputable def modularPolynomialFactor (N : ℕ) [NeZero N] (X : MatInt) (τ : ℍ) :
    QSeriesFunction N :=
  deltaQuotient X τ • (jFunction N - algebraMap ℂ _ (jInvariant (moebiusAct X τ)))

variable {N : ℕ} [NeZero N] (hZ : Z ∈ heckeReps m)
include hZ

theorem modularPolynomialFactor_eq (τ : ℍ) : modularPolynomialFactor N Z τ =
    deltaQuotientSum 0 (reduce m Z.adjugate) τ • jFunction N -
      algebraMap ℂ _ (deltaQuotientSum 1 (reduce m Z.adjugate) τ) := by
  simp [modularPolynomialFactor, deltaQuotientSum, filter_heckeReps_eq hZ, Algebra.smul_def,
    mul_sub]

theorem smul_modularPolynomialFactor_mem {O : ValuationSubring ℂ} {s : ℂ} (hs : s ∈ O)
    (hsj : s * jInvariant τ ∈ O) :
    (s • modularPolynomialFactor N Z τ).series ∈ coeffSubring O.toSubring := by
  have := NeZero.of_pos (pos_of_mem_heckeReps hZ)
  have mem {i} (hi : i ≤ 1) :
      .C (s * deltaQuotientSum i (reduce m Z.adjugate) τ) ∈ coeffSubring O.toSubring :=
    single_mem_coeffSubring 0 (mul_deltaQuotientSum_mem hi _ hs hsj)
  have j_mem : (jFunction N).series ∈ coeffSubring O.toSubring :=
    levelOneMonomial_mem_coeffSubring _
  simpa [modularPolynomialFactor_eq hZ, Algebra.smul_def, mul_sub, mul_assoc, -HahnSeries.C_apply]
    using sub_mem (mul_mem (mem zero_le_one) j_mem) (mem le_rfl)

theorem norm_map_modularPolynomialFactor_mul_le {σ : ℂ ≃+* ℂ} (τ : ℍ) {z w : ℍ}
    (hj : σ (jInvariant z) = jInvariant w) (hw : 1 / 2 ≤ w.im) :
    ‖σ (modularPolynomialFactor N Z τ z) * discriminant w‖ ≤
      exp (log⁺ ‖σ (jInvariant τ)‖ + 14 * log m + 104) := by
  have := NeZero.of_pos (pos_of_mem_heckeReps hZ)
  let term (i i') :=
    σ (deltaQuotientSum i (reduce m Z.adjugate) τ) * (discriminant w * jInvariant w ^ (i' : ℕ))
  have term_le {i i'} (hi : i ≤ 1) (hi' : i' ≤ 1) :
      ‖term i i'‖ ≤ exp (log⁺ ‖σ (jInvariant τ)‖ + 14 * log m + 76) * exp 27 := by
    grw [norm_mul, norm_map_deltaQuotientSum_le hi, norm_discriminant_mul_pow_le hw hi']
  calc _ = ‖term 0 1 - term 1 0‖ := by
        simp [modularPolynomialFactor_eq hZ, term, hj, sub_mul, mul_assoc, mul_comm (jInvariant w)]
    _ ≤ _ := by
        grw [norm_sub_le, term_le zero_le_one le_rfl, term_le le_rfl zero_le_one, ← mul_two,
          exp_one_gt_two, ← exp_add, ← exp_add]
        exact le_of_eq (by ring_nf)

end Modular
