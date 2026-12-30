import Gln.ForMathlib.LFunction.Artin.Basic
import Gln.ForMathlib.NumberField.Discriminant.Basic
import Gln.ForMathlib.NumberField.Prime.Counting
later_mathlib

open ArithmeticFunction Complex Finset IsDedekindDomain LSeries Module Subgroup
open scoped Nat

open Classical in
open scoped Moebius in
theorem abs_sum_orderOf_eq_le {G : Type*} [CommGroup G] [Fintype G] {f : G → ℝ} {ε : ℝ}
    (small : ∀ U : Subgroup G, |∑ τ : U, f τ| ≤ ε) {n : ℕ} (hn : 0 < n) :
    |∑ τ with orderOf τ = n, f τ| ≤ n * ε := by
  obtain ⟨U, mem⟩ : ∃ U : ℕ → Subgroup G, ∀ d τ, τ ∈ U d ↔ orderOf τ ∣ d :=
    ⟨fun d => (powMonoidHom d : G →* G).ker, fun _ _ => orderOf_dvd_iff_pow_eq_one.symm⟩
  have by_order (d) (hd : 0 < d) :
      ∑ e ∈ d.divisors, ∑ τ with orderOf τ = e, f τ = ∑ τ : U d, f τ := by
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_subtype _ (by simp [mem, hd.ne']) f
  have nonneg : 0 ≤ ε := (abs_nonneg _).trans (small ⊥)
  calc _ = |∑ d ∈ n.divisors, μ d * ∑ τ : U (n / d), f τ| := by
        rw [← sum_eq_iff_sum_mul_moebius_eq.1 by_order n hn,
          Nat.sum_divisorsAntidiagonal fun d e => μ d * ∑ τ : U e, f τ]
    _ ≤ ∑ _d ∈ n.divisors, ε := (abs_sum_le_sum_abs ..).trans <| sum_le_sum fun d _ => by
        grw [abs_mul, small, ← Int.cast_abs, abs_moebius_le_one, Int.cast_one, one_mul]
    _ ≤ n * ε := by grw [sum_const, nsmul_eq_mul, Nat.card_divisors_le_self]

namespace LSeries

noncomputable def smoothedCount (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' n, a n * (Real.log n ^ k / k ! / n ^ 2)

variable {a : ℕ → ℝ} (ha : (fun n => (a n : ℂ)) =O[⊤] ⇑Λ)
include ha

theorem abscissaOfAbsConv_lt_two : abscissaOfAbsConv (a ·) < (2 : ℂ).re :=
  (LSeriesSummable_of_isBigO_vonMangoldt (s := 3 / 2) ha
    (by norm_num)).abscissaOfAbsConv_le.trans_lt (mod_cast by norm_num)

theorem hasSum_smoothedCount_and_iteratedDeriv_eq (k : ℕ) :
    HasSum (fun n => a n * (Real.log n ^ k / k ! / n ^ 2)) (smoothedCount a k) ∧
      iteratedDeriv k (LSeries (a ·)) 2 = (-1) ^ k * k ! * smoothedCount a k := by
  have abscissa := abscissaOfAbsConv_lt_two ha
  have ne : (k ! : ℂ) ≠ 0 := mod_cast k.factorial_ne_zero
  have term_eq : term (logMul^[k] (a ·)) 2 =
      fun n => k ! * ((a n * (Real.log n ^ k / k ! / n ^ 2) : ℝ) : ℂ) := funext fun n => by
    have iterate (j : ℕ) : logMul^[j] (a ·) n = Real.log n ^ j * a n := by
      induction j <;> simp [Function.iterate_succ_apply', logMul, pow_succ', mul_assoc, *]
    simp [term_of_ne_zero', iterate, field]
  have summable : Summable (term (logMul^[k] (a ·)) 2) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissaOfAbsConv_logPowMul.trans_lt abscissa)
  rw [term_eq, summable_mul_left_iff ne, summable_ofReal] at summable
  exact ⟨summable.hasSum, by
    rw [LSeries_iteratedDeriv k abscissa, LSeries, term_eq, tsum_mul_left, ← ofReal_tsum, mul_assoc,
      smoothedCount]⟩

theorem smoothedCount_le_sum_Ioc_add (nonneg : ∀ n, 0 ≤ a n) {k N : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (hN : 0 < N) (large : k + 1 ≤ θ * Real.log N) :
    smoothedCount a k ≤ (∑ n ∈ Ioc 0 N, a n) / 2 ^ k + θ * smoothedCount a (k + 1) := by
  let w (n : ℕ) := Real.log n ^ k / k ! / n ^ 2 * (1 - θ * Real.log n / (k + 1))
  have count (j) := (hasSum_smoothedCount_and_iteratedDeriv_eq ha j).1
  have series : HasSum (fun n => a n * w n) (smoothedCount a k - θ * smoothedCount a (k + 1)) := by
    convert! (count k).sub ((count (k + 1)).mul_left θ) using 2
    simp only [w, Nat.factorial_succ]
    push_cast
    field
  have early (n : ℕ) (pos : 0 < n) : w n ≤ 1 / 2 ^ k :=
    calc w n ≤ (2 * Real.log n) ^ k / k ! / n ^ 2 / 2 ^ k := by
          unfold w
          grw [sub_le_self _ (by positivity)]
          simp [mul_pow, field]
      _ ≤ Real.exp (2 * Real.log n) / n ^ 2 / 2 ^ k := by
          grw [Real.pow_div_factorial_le_exp _ (by positivity)]
      _ = 1 / 2 ^ k := by simp [two_mul, Real.exp_add, Real.exp_log, pos, field]
  have late (n : ℕ) (hn : n ∉ Ioc 0 N) : w n ≤ 0 := by
    obtain rfl | le : n = 0 ∨ N ≤ n := by grind
    · simp [w]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    grw [sub_nonpos, one_le_div (by positivity), large, le]
  rw [← sub_le_iff_le_add]
  calc _ ≤ ∑ n ∈ Ioc 0 N, a n * w n := sum_le_hasSum (α := ℝᵒᵈ) _
        (fun n hn => mul_nonpos_of_nonneg_of_nonpos (nonneg n) (late n hn)) series
    _ ≤ ∑ n ∈ Ioc 0 N, a n * (1 / 2 ^ k) :=
        sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (early n (mem_Ioc.1 hn).1) (nonneg n)
    _ = _ := by rw [← sum_mul, mul_one_div]

end LSeries

namespace NumberField

theorem RiemannHypothesis.abs_smoothedCount_sub_one_le {F : Type*} [Field F] [NumberField F]
    (hF : RiemannHypothesis F) (k : ℕ) : |smoothedCount (vonMangoldt F) k - 1| ≤
      (k + 1) * (16 * Real.log (10 * |(discr F : ℝ)| ^ 2)) / (5 / 4) ^ k := by
  have bounded := isBigO_vonMangoldt F
  have near : logDeriv (entireZeta F) =ᶠ[nhds 2]
      fun s => (s - 1)⁻¹ - LSeries (vonMangoldt F ·) s := by
    filter_upwards [(continuous_re.tendsto 2).eventually_const_lt (u := 1) (by simp)] with s hs
    simpa using logDeriv_eq_of_eq_zpow_mul_ofLogDeriv bounded (entireZeta_eq_mul_exp F) hs
  have pole : iteratedDeriv k (fun s : ℂ => (s - 1)⁻¹) 2 = (-1) ^ k * k ! := by
    simpa [iteratedDeriv_eq_iterate, show (2 : ℂ) - 1 = 1 by norm_num] using
      congrFun (iter_deriv_inv_linear_sub k (1 : ℂ) 1) 2
  have derivative : iteratedDeriv k (logDeriv (entireZeta F)) 2 =
      (-1) ^ (k + 1) * k ! * (smoothedCount (vonMangoldt F) k - 1 : ℝ) := by
    rw [near.iteratedDeriv_eq, iteratedDeriv_fun_sub (by fun_prop (disch := norm_num))
      (LSeries_analyticOnNhd _ 2 (abscissaOfAbsConv_lt_two bounded)).contDiffAt, pole,
      (hasSum_smoothedCount_and_iteratedDeriv_eq bounded k).2]
    push_cast
    ring
  calc _ = ‖iteratedDeriv k (logDeriv (entireZeta F)) 2‖ / k ! := by
        simp [derivative, k.factorial_ne_zero, -ofReal_sub]
    _ ≤ _ := by
        grw [hF.norm_iteratedDeriv_logDeriv_entireZeta_le k]
        simp [k.factorial_succ, field]

variable {L : Type} [Field L] [NumberField L] {G : Type*} [Group G] [Fintype G]
  [MulSemiringAction G L] [FaithfulSMul G L] {y k : ℕ}

variable (L G) in
theorem card_le_finrank : Nat.card G ≤ finrank ℚ L :=
  (IsGaloisGroup.card_eq_finrank G (FixedPoints.subfield G L) L).trans_le
    (finrank_top_le_finrank_of_isScalarTower ℚ _ L)

variable (degree_le : finrank ℚ L ≤ y) (discr_le : Real.log |(discr L : ℝ)| ≤ y)
  (riemann : ∀ F : Subfield L, RiemannHypothesis F) (large : 100 ≤ y)
include discr_le riemann large

theorem abs_smoothedCount_subfield_sub_one_le (hk : 80 * Real.log y ≤ k) (F : Subfield L) :
    |smoothedCount (vonMangoldt F) k - 1| ≤ 1 / y ^ 3 := by
  replace large : (100 : ℝ) ≤ y := mod_cast large
  have subfield : |(discr F : ℝ)| ≤ |(discr L : ℝ)| :=
    mod_cast Int.le_abs_of_dvd (discr_ne_zero L) (by simpa using discr_dvd_discr F L)
  have pos : 0 < |(discr F : ℝ)| := by simp [discr_ne_zero]
  have size : 16 * Real.log (10 * |(discr F : ℝ)| ^ 2) ≤ y ^ 2 :=
    calc _ = 16 * (Real.log 10 + 2 * Real.log |(discr F : ℝ)|) := by
          rw [Real.log_mul (by simp) (by positivity), Real.log_pow, Nat.cast_two]
      _ ≤ 16 * (10 + 2 * y) := by grw [subfield, discr_le, Real.log_le_self (by simp)]
      _ ≤ y ^ 2 := by nlinarith [large]
  have decay : (k + 1 : ℝ) / y * y ^ 6 ≤ (5 / 4) ^ k := Real.le_pow_of_log_le (by norm_num) <|
    calc _ = Real.log ((k + 1) / y) + 6 * Real.log y := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
      _ ≤ (k + 1) / 100 - 1 + 6 * Real.log y := by
          grw [Real.log_le_sub_one_of_pos (x := (k + 1) / y) (by positivity)]
          gcongr
      _ ≤ k * (1 - (5 / 4)⁻¹) := by linarith [hk, Real.log_natCast_nonneg y]
      _ ≤ k * Real.log (5 / 4) := by grw [Real.one_sub_inv_le_log_of_pos (by norm_num)]
  calc _ ≤ (k + 1) * (16 * Real.log (10 * |(discr F : ℝ)| ^ 2)) / (5 / 4) ^ k :=
        (riemann F).abs_smoothedCount_sub_one_le k
    _ ≤ (k + 1) * y ^ 2 / ((k + 1) / y * y ^ 6) := by grw [size, ← decay]
    _ = 1 / y ^ 3 := by field

include degree_le

variable (G) in
open Classical in
open scoped IsMulCommutative in
theorem abs_sum_smoothedCount_sub_one_le [IsCyclic G] (hk : 80 * Real.log y ≤ k) :
    |∑ τ : G with orderOf τ = Nat.card G, (smoothedCount (frobeniusVonMangoldt L τ) k - 1)| ≤
      1 / 100 := by
  let error (τ : G) := smoothedCount (frobeniusVonMangoldt L τ) k - 1
  have small (U : Subgroup G) : |∑ τ : U, error τ| ≤ y * (1 / y ^ 3) := by
    let F := FixedPoints.subfield U L
    have sum_eq (n) : ∑ τ : U, frobeniusVonMangoldt L (τ : G) n = Nat.card U * vonMangoldt F n :=
      sum_frobeniusVonMangoldt F L n
    have mean : ∑ τ : U, smoothedCount (frobeniusVonMangoldt L (τ : G)) k =
        Nat.card U * smoothedCount (vonMangoldt F) k := by
      rw [← (hasSum_sum fun (τ : U) _ => (hasSum_smoothedCount_and_iteratedDeriv_eq
        (isBigO_frobeniusVonMangoldt L (τ : G)) k).1).tsum_eq]
      simp only [← sum_mul, sum_eq, mul_assoc, tsum_mul_left, smoothedCount]
    calc _ = Nat.card U * |smoothedCount (vonMangoldt F) k - 1| := by
          simp [error, mean, ← mul_sub_one]
      _ ≤ _ := by
          grw [abs_smoothedCount_subfield_sub_one_le discr_le riemann large hk, card_le_finrank L,
            degree_le]
  calc _ ≤ Nat.card G * (y * (1 / y ^ 3) : ℝ) := abs_sum_orderOf_eq_le small Nat.card_pos
    _ ≤ y * (y * (1 / y ^ 3)) := by grw [card_le_finrank L, degree_le]
    _ = 1 / y := by field
    _ ≤ _ := by grw [← large, Nat.cast_ofNat]

variable {P : ℕ → Prop} (hP : OutsideFewPrimes y P)
include hP

open Classical in
omit [Fintype G] [FaithfulSMul G L] discr_le riemann in
theorem sum_frobeniusVonMangoldt_le_of_card_le {τ : G} (few : #{p ∈ Iic (y ^ 100) |
      p.Prime ∧ P p ∧ ∃ Q : HeightOneSpectrum (𝓞 L), Q.residueChar = p ∧ ActsAsPow τ p Q} ≤ y) :
    ∑ n ∈ Ioc 0 (y ^ 100), frobeniusVonMangoldt L τ n ≤ y ^ 55 / 100 := by
  replace large : (100 : ℝ) ≤ y := mod_cast large
  let S := {n ∈ Ioc 0 (y ^ 100) | frobeniusVonMangoldt L τ n ≠ 0}
  have acts {p} (prime : p.Prime) (ne : frobeniusVonMangoldt L τ p ≠ 0) :
      ∃ Q : HeightOneSpectrum (𝓞 L), Q.residueChar = p ∧ ActsAsPow τ p Q :=
    have ⟨Q, ⟨⟨_, _, power⟩, hτ⟩, _⟩ := exists_ne_zero_of_finsum_mem_ne_zero ne
    ⟨Q, (prime.pow_eq_iff.1 power).1, hτ⟩
  have primes : #{p ∈ S | p.Prime ∧ P p} ≤ y := few.trans' (card_le_card (by grind))
  have subset : S ⊆ Ioc 0 ⌊(y : ℝ) ^ 100⌋₊ :=
    (filter_subset ..).trans (Ioc_subset_Ioc_right (Nat.le_floor (by simp)))
  have root : √(y ^ 100 : ℝ) = y ^ 50 := by rw [pow_mul (y : ℝ) 50 2, Real.sqrt_sq (by positivity)]
  have le_pow : (y : ℝ) ≤ y ^ 50 := le_self_pow₀ (by linarith) (by simp)
  calc _ ≤ y * ∑ n ∈ S, Λ n := by
        grw [← sum_filter_ne_zero, frobeniusVonMangoldt_le, degree_le, ← mul_sum]
    _ ≤ y * ((#{p ∈ S | p.Prime ∧ P p} + 2 * √(y ^ 100 : ℝ)) * Real.log (y ^ 100) + y) := by
        grw [hP.sum_vonMangoldt_le_card_primes_mul_log (one_le_pow₀ (by linarith)) subset]
    _ ≤ y * ((y + 2 * y ^ 50) * (100 * y) + y) := by
        grw [Real.log_pow, primes, root, Real.log_le_self y.cast_nonneg, Nat.cast_ofNat]
    _ ≤ y * (100 ^ 3 * y ^ 51 / 100) := by
        gcongr y * ?_
        nlinarith [le_pow]
    _ ≤ y * (y ^ 3 * y ^ 51 / 100) := by gcongr
    _ = _ := by ring

variable (G) in
open Classical in
omit [Fintype G] in
theorem exists_many_small_primes_actsAsPow [Finite G] [IsCyclic G] : ∃ τ : G, zpowers τ = ⊤ ∧
    y < #{p ∈ Iic (y ^ 100) |
      p.Prime ∧ P p ∧ ∃ Q : HeightOneSpectrum (𝓞 L), Q.residueChar = p ∧ ActsAsPow τ p Q} := by
  have := Fintype.ofFinite G
  by_contra! few
  let k := ⌈80 * Real.log y⌉₊
  let μ (τ : G) := smoothedCount (frobeniusVonMangoldt L τ)
  let T : Finset G := {τ | orderOf τ = Nat.card G}
  have log_ge : Real.log 2 ≤ Real.log y := Real.log_le_log two_pos (mod_cast by omega)
  have two_pow : (y : ℝ) ^ 55 ≤ 2 ^ k := by
    refine Real.le_pow_of_log_le two_pos ?_
    grw [← Real.log_two_gt_d9, ← Nat.le_ceil, Real.log_pow]
    push_cast
    linarith [Real.log_natCast_nonneg y]
  have cutoff : k + 1 ≤ 5 / 6 * Real.log (y ^ 100 : ℕ) := by
    grw [Nat.ceil_lt_add_one (by positivity), Nat.cast_pow, Real.log_pow]
    push_cast
    linarith [log_ge, Real.log_two_gt_d9]
  have grows (τ) (hτ : τ ∈ T) : μ τ k ≤ 1 / 100 + 5 / 6 * μ τ (k + 1) := by
    have generates : zpowers τ = ⊤ :=
      eq_top_of_card_eq _ ((Nat.card_zpowers τ).trans (mem_filter.1 hτ).2)
    calc _ ≤ (∑ n ∈ Ioc 0 (y ^ 100), frobeniusVonMangoldt L τ n) / 2 ^ k + 5 / 6 * μ τ (k + 1) :=
          smoothedCount_le_sum_Ioc_add (isBigO_frobeniusVonMangoldt L τ)
            (frobeniusVonMangoldt_nonneg L τ) (by norm_num) (by positivity) cutoff
      _ ≤ y ^ 55 / 100 / y ^ 55 + 5 / 6 * μ τ (k + 1) := by
          grw [sum_frobeniusVonMangoldt_le_of_card_le degree_le large hP (few τ generates),
            ← two_pow]
      _ = _ := by field
  have total : ∑ τ ∈ T, μ τ k ≤ #T * (1 / 100) + 5 / 6 * ∑ τ ∈ T, μ τ (k + 1) := by
    simpa only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] using sum_le_sum grows
  have close {j : ℕ} (hj : k ≤ j) : |∑ τ ∈ T, μ τ j - #T| ≤ 1 / 100 := by
    simpa [T] using abs_sum_smoothedCount_sub_one_le G degree_le discr_le riemann large
      (Nat.ceil_le.1 hj)
  have nonempty : (1 : ℝ) ≤ #T :=
    mod_cast card_pos.2 (IsCyclic.exists_ofOrder_eq_natCard.imp (by simp [T]))
  linarith [total, nonempty, abs_le.1 (close le_rfl), abs_le.1 (close k.le_succ)]

end NumberField
