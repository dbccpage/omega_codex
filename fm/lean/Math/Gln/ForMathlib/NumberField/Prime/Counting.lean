import Gln.ForMathlib.Arithmetic.ExceptionalPrimes
import Gln.ForMathlib.NumberField.House.MeanLogNorm
import Gln.ForMathlib.NumberField.Order

open Module Real IsDedekindDomain Chebyshev

theorem Chebyshev.sq_div_four_le_theta_sq {x : ℝ} (hx : 100 ≤ x) : x ^ 2 / 4 ≤ θ (x ^ 2) := by
  have log_le {y : ℝ} (hy : 100 ≤ y) : log y ≤ y / 20 := by
    have tangent : log y - log (2 ^ 7) ≤ y / 2 ^ 7 - 1 := by
      grw [← log_div (by positivity) (by positivity), log_le_sub_one_of_pos (by positivity)]
    rw [log_pow, Nat.cast_ofNat] at tangent
    linarith [log_two_lt_d9]
  have large : 100 * x ≤ x ^ 2 := by nlinarith
  grw [← theta_ge' (by linarith), log_le (y := x ^ 2 + 2) (by linarith), sqrt_sq (by linarith),
    log_pow, log_le hx, Nat.cast_two]
  nlinarith [log_two_gt_d9]

theorem exists_log_pow_mem_Ioc {q : ℕ} (hq : 1 < q) {Y : ℝ} (hY : 0 ≤ Y) :
    ∃ M : ℕ, Real.log (q ^ M : ℕ) ∈ Set.Ioc (Y - Real.log q) Y := by
  have log_pos : 0 < Real.log q := Real.log_pos (mod_cast hq)
  refine ⟨⌊Y / Real.log q⌋₊, ?_⟩
  rw [Nat.cast_pow, Real.log_pow]
  exact ⟨by linarith [(div_lt_iff₀ log_pos).1 (Nat.lt_floor_add_one (Y / Real.log q))],
    (le_div_iff₀ log_pos).1 (Nat.floor_le (by positivity))⟩

namespace OutsideFewPrimes

open Finset

variable {B x : ℝ} {P : ℕ → Prop} (few : OutsideFewPrimes B P)
include few

open ArithmeticFunction in
theorem sum_vonMangoldt_le_card_primes_mul_log [DecidablePred P] (hx : 1 ≤ x) {S : Finset ℕ}
    (subset : S ⊆ Ioc 0 ⌊x⌋₊) :
    ∑ n ∈ S, Λ n ≤ (#{p ∈ S | p.Prime ∧ P p} + 2 * √x) * Real.log x + B := by
  obtain ⟨r, pos, log_le, holds⟩ := few
  set I := {p ∈ S | p.Prime ∧ P p}
  have cover : S ⊆ I ∪ {n ∈ Ioc 0 ⌊x⌋₊ | ¬ n.Prime} ∪ r.divisors := by grind
  have union (A B : Finset ℕ) : ∑ n ∈ A ∪ B, Λ n ≤ ∑ n ∈ A, Λ n + ∑ n ∈ B, Λ n := by
    grw [← sum_union_inter, ← le_add_of_nonneg_right (by positivity)]
  have each (p) (hp : p ∈ I) : Λ p ≤ Real.log x := by
    obtain ⟨pos, le⟩ := mem_Ioc.1 (subset (mem_filter.1 hp).1)
    grw [vonMangoldt_le_log, (Nat.le_floor_iff (by positivity)).1 le]
  calc _ ≤ ∑ p ∈ I, Λ p + (ψ x - θ x) + Real.log r := by
        grw [cover, union, union, vonMangoldt_sum, psi_sub_theta_eq_sum_not_prime]
    _ ≤ _ := by grw [sum_le_card_nsmul I _ _ each, psi_sub_theta_le hx, log_le, nsmul_eq_mul, add_mul]

theorem exists_prime_mem_Ioc_sq (hx : 100 ≤ x) (le : 4 * B ≤ x) :
    ∃ q : ℕ, q.Prime ∧ (q : ℝ) ∈ Set.Ioc x (x ^ 2) ∧ P q := by
  obtain ⟨N, pos, log_le, holds⟩ := few
  by_contra! none
  have dvd : primorial ⌊x ^ 2⌋₊ ∣ primorial ⌊x⌋₊ * N := by
    refine prod_primes_dvd _ (fun q hq ↦ (Nat.prime_of_mem_primesLE hq).prime) fun q hq ↦ ?_
    obtain ⟨q_le, prime⟩ := Nat.mem_primesLE.1 hq
    rw [Nat.le_floor_iff (by positivity)] at q_le
    rw [prime.dvd_mul, prime.dvd_primorial_iff, Nat.le_floor_iff (by positivity)]
    exact (le_or_gt ..).imp_right fun lt ↦ of_not_not (mt (holds q prime) (none q prime ⟨lt, q_le⟩))
  have chebyshev := calc x ^ 2 / 4
    _ ≤ θ (x ^ 2) := sq_div_four_le_theta_sq hx
    _ ≤ θ x + log N := by
        have ne (n) : (primorial n : ℝ) ≠ 0 := mod_cast primorial_ne_zero n
        grw [theta_eq_log_primorial, theta_eq_log_primorial, ← log_mul (ne _) (by positivity),
          Nat.le_of_dvd (mul_pos (primorial_pos _) pos) dvd, Nat.cast_mul]
        exact mod_cast primorial_pos _
    _ ≤ 4 * x + B := by
        grw [theta_le_log4_mul_x (by linarith), log_le_self (x := 4) (by positivity), log_le]
  nlinarith [chebyshev]

end OutsideFewPrimes

open NumberField in
theorem NumberField.outsideFewPrimes_isCoprime {F : Type*} [Field F] [NumberField F] {M : 𝓞 F}
    (hM : M ≠ 0) :
    OutsideFewPrimes (finrank ℚ F * meanLogAbs (M : F)) fun q ↦ IsCoprime (q : 𝓞 F) M := by
  refine ⟨Ideal.absNorm
    (Ideal.span {M}), by simpa [Nat.pos_iff_ne_zero], ?_, fun q prime not_dvd ↦ ?_⟩
  · simp [meanLogAbs_coe, mul_div_cancel₀, finrank_pos.ne', Nat.cast_natAbs]
  · exact .of_isCoprime_of_dvd_right (prime.coprime_iff_not_dvd.2 not_dvd).cast
      (Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _))

open NumberField in
theorem NumberField.log_prod_residueChar_le {F : Type*} [Field F] [NumberField F]
    (P : Finset (HeightOneSpectrum (𝓞 F))) : Real.log (∏ l ∈ P, l.residueChar : ℕ) ≤
      finrank ℚ F * truncatedCount (P : Set (HeightOneSpectrum (𝓞 F))) := by
  rw [truncatedCount_coe, mul_div_cancel₀ _ (mod_cast finrank_pos.ne'), Nat.cast_prod,
    Real.log_prod fun l _ ↦ mod_cast l.residueChar_prime.ne_zero]
  gcongr with l
  rw [l.logNorm_eq_inertiaDeg_mul]
  exact le_mul_of_one_le_left (Real.log_natCast_nonneg _) (mod_cast Ideal.inertiaDeg_pos ..)

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

variable {K} in
theorem outsideFewPrimes_residueChar_ne {S : Set (HeightOneSpectrum (𝓞 K))} (finite : S.Finite) :
    OutsideFewPrimes (finrank ℚ K * truncatedCount S) fun p ↦ ∀ v ∈ S, v.residueChar ≠ p := by
  obtain ⟨S, rfl⟩ := finite.exists_finset_coe
  refine ⟨_, Finset.prod_pos fun v _ ↦ v.residueChar_prime.pos, log_prod_residueChar_le S, ?_⟩
  rintro _ - not_dvd v hv rfl
  exact not_dvd (Finset.dvd_prod_of_mem _ hv)

noncomputable def primesAbove (S : Finset ℕ) : Finset (HeightOneSpectrum (𝓞 K)) :=
  Set.Finite.toFinset (s := {v | v.residueChar ∈ S}) <|
    (finite_setOf_residueChar_dvd (S.sup id).factorial_ne_zero).subset fun v hv ↦
      Nat.dvd_factorial v.residueChar_prime.pos (Finset.le_sup (f := id) hv)

variable {K} in
@[simp] theorem mem_primesAbove {S : Finset ℕ} {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ primesAbove K S ↔ v.residueChar ∈ S :=
  Set.Finite.mem_toFinset _

end NumberField
