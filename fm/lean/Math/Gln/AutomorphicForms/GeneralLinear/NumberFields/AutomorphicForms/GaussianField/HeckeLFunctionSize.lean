import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.Steps
import Gln.GaussianModel.Foundations.Hecke.LFunctions.Growth

open NumberField Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.NoTransfers.Family
open GeneralLinearForms.SatakeSystemBackground GaussianFoundations.Statement GaussianFoundations.Statement.Hecke

theorem gam (z : ℂ) (j : ℕ) : ‖Gammaℝ z‖⁻¹ ≤ (‖z‖ + 2 * j) ^ j * ‖Gammaℝ (z + 2 * j)‖⁻¹ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : ‖z + 2 * j‖ ≤ ‖z‖ + 2 * (j + 1 : ℕ) := (norm_add_le _ _).trans (by simp)
    have h2 : (‖z‖ + 2 * j) ^ j ≤ (‖z‖ + 2 * (j + 1 : ℕ)) ^ j := by gcongr; simp
    refine ih.trans ((mul_le_mul h2 ((GaussianFoundations.HeckeCharacters₂.inv_gammaℝ _).trans (mul_le_mul_of_nonneg_right h1 (by positivity))) (by positivity) (by positivity)).trans_eq ?_)
    rw [pow_succ, mul_assoc, show z + 2 * j + 2 = z + 2 * (j + 1 : ℕ) by push_cast; ring]

variable {K : Type} [Field K] [NumberField K]

theorem shift_le (ψ : Hecke K) (ht : ψ.t = 0) (v) : ‖ψ.shift v‖ ≤ |(ψ.n v : ℝ)| := by
  have h1 : (1 : ℝ) ≤ v.mult := mod_cast v.mult_pos
  have h2 : (ψ.order v : ℝ) ≤ |(ψ.n v : ℝ)| := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, Nat.cast_le, order]
    split_ifs
    exacts [Nat.mod_le _ _, le_rfl]
  simp only [shift, ht, Pi.zero_apply, ofReal_zero, zero_mul, sub_zero, norm_div, Complex.norm_natCast]
  exact (div_le_self (by positivity) h1).trans h2

theorem fac (ψ : Hecke K) (ht : ψ.t = 0) (j : ℕ) (y : ℝ) : ‖ψ.factor (1 / 2 - j + y * I)‖⁻¹ ≤ (ψ.level : ℝ) ^ j *
    (∏ v, ((3 * j + 2) * (1 + |y|) * (1 + |(ψ.n v : ℝ)|)) ^ (v.mult * j)) * ‖ψ.factor (1 / 2 - j + y * I + 2 * j)‖⁻¹ := by
  set s : ℂ := 1 / 2 - j + y * I with hs
  have l0 : (0 : ℝ) < ψ.level := mod_cast ψ.level_pos
  have e : ‖exp (Real.log ψ.level / 2 * s)‖⁻¹ = (ψ.level : ℝ) ^ j * ‖exp (Real.log ψ.level / 2 * (s + 2 * j))‖⁻¹ := by
    rw [mul_add _ s, Complex.exp_add, norm_mul, show (Real.log ψ.level / 2 * (2 * j) : ℂ) = ((j * Real.log ψ.level : ℝ) : ℂ) by push_cast; ring,
      norm_exp_ofReal, Real.exp_nat_mul, Real.exp_log l0]
    field_simp
  have n : ‖s‖ ≤ 1 / 2 + j + |y| := (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by simp)) (by simp))
  simp only [factor, gamma, gammaAt, norm_mul, mul_inv, norm_prod, ← Finset.prod_inv_distrib, e]
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun v _ => ?_) (by positivity)
  rw [mul_comm v.mult, pow_mul, ← Finset.card_range v.mult, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i hi => (gam _ j).trans ?_
  rw [add_right_comm s]
  have i1 : (i : ℝ) ≤ 1 := by
    have : v.mult ≤ 2 := by unfold InfinitePlace.mult; split_ifs <;> omega
    exact_mod_cast (by have := Finset.mem_range.1 hi; omega : i ≤ 1)
  have : ‖s + (ψ.shift v + i)‖ ≤ 1 / 2 + j + |y| + (|(ψ.n v : ℝ)| + 1) :=
    (norm_add_le _ _).trans (add_le_add n ((norm_add_le _ _).trans (add_le_add (shift_le ψ ht v) (by simpa using i1))))
  gcongr
  have a := abs_nonneg y
  have b := abs_nonneg (ψ.n v : ℝ)
  have c : (0 : ℝ) ≤ j := by positivity
  nlinarith [mul_nonneg a b, mul_nonneg c a, mul_nonneg c b, mul_nonneg c (mul_nonneg a b)]

theorem full (j : ℕ) (hj : 1 ≤ j) : ∃ C ≥ (0 : ℝ), ∀ ψ : Hecke K, ψ.𝔪 = ⊤ → ψ.t = 0 → (∀ s, ¬ ψ.IsPower s) → ∃ L, Differentiable ℂ L ∧
    (∀ s : ℂ, 1 < s.re → L s = ψ.series s) ∧ ∀ y : ℝ, ‖L (1 / 2 - j + y * I)‖ ≤ C * ((1 + |y|) ^ Module.finrank ℚ K * ∏ v, (1 + |(ψ.n v : ℝ)|) ^ v.mult) ^ j := by
  have j1 : (1 : ℝ) < 1 / 2 + j := by have : (1 : ℝ) ≤ j := mod_cast hj; linarith
  set Z := ∑' 𝔞 : Ideal (𝓞 K), ((𝔞.absNorm : ℝ) ^ (1 / 2 + j : ℝ))⁻¹
  have Z0 : 0 ≤ Z := tsum_nonneg fun _ => by positivity
  refine ⟨Z * ((discr K).natAbs * (3 * j + 2) ^ Module.finrank ℚ K) ^ j, by positivity, fun ψ hm ht hp => ?_⟩
  obtain ⟨m, τ, ξ, -, h2, h3, -, ⟨ε, h5⟩, h6⟩ := ψ.exists_xi fun _ _ _ => hm ▸ le_top
  obtain rfl : m = 0 := not_not.1 fun h => hp _ (h2 h).1
  simp only [pow_zero, one_mul] at h6
  have e1 : ‖ε‖ = 1 := by
    have x2 : ‖ξ 2‖ ≠ 0 := norm_ne_zero_iff.2 (h6 (s := 2) (by simp) ▸ mul_ne_zero (ψ.factor_ne_zero (by simp)) (ψ.series_ne_zero (by simp)))
    have := congrArg norm (h5 2)
    rw [h5 (1 - _)] at this
    simp only [map_sub, map_one, conj_conj, sub_sub_cancel, norm_mul, norm_conj, ← mul_assoc] at this
    exact (mul_self_eq_one_iff.1 (mul_right_cancel₀ x2 (this.symm.trans (one_mul _).symm))).resolve_right fun h => by linarith [norm_nonneg ε]
  refine ⟨fun s => ξ s * (ψ.factor s)⁻¹, h3.mul ψ.mild_factor.1, fun s hs => ?_, fun y => ?_⟩
  · have := ψ.factor_ne_zero (s := s) (by linarith)
    simp only [h6 hs]; field_simp
  · have e : 1 - conj (1 / 2 - j + y * I : ℂ) = 1 / 2 - j + y * I + 2 * j := by apply Complex.ext <;> simp; ring
    have r : (1 / 2 - j + y * I + 2 * j : ℂ).re = 1 / 2 + j := by simp; ring
    have f0 := norm_ne_zero_iff.2 (ψ.factor_ne_zero (s := 1 / 2 - j + y * I + 2 * j) (by linarith))
    have z : ‖ψ.series (1 / 2 - j + y * I + 2 * j)‖ ≤ Z :=
      tsum_of_norm_bounded (summable_ideals K j1).hasSum fun _ => r ▸ ψ.norm_term_le (by linarith)
    beta_reduce
    rw [h5, e, h6 (by linarith), norm_mul, norm_mul, e1, one_mul, norm_conj, norm_mul, norm_inv]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left z (norm_nonneg _)) (fac ψ ht j y) (by positivity) (by positivity)).trans_eq ?_
    generalize ‖ψ.factor _‖ = x at f0
    simp only [level, hm, Ideal.absNorm_top, mul_one, pow_mul, Finset.prod_pow, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    field_simp

theorem part (S : Finset (Pl K)) (j : ℕ) (hj : 1 ≤ j) : ∃ C ≥ (0 : ℝ), ∀ ψ : Hecke K, ψ.𝔪 = ⊤ → ψ.t = 0 → (∀ s, ¬ ψ.IsPower s) →
    ∃ Λ, IsEntirePartialLFunction₃ S (ch fun v => ψ.χ v.asIdeal) Λ ∧ ∀ y : ℝ, ‖Λ (1 / 2 - j + y * I)‖ ≤ C * ((1 + |y|) ^ Module.finrank ℚ K * ∏ v, (1 + |(ψ.n v : ℝ)|) ^ v.mult) ^ j := by
  obtain ⟨C, C0, h⟩ := full (K := K) j hj
  refine ⟨(∏ v ∈ S, (1 + ((v.asIdeal.absNorm : ℝ) ^ (1 / 2 - j : ℝ))⁻¹)) * C, by positivity, fun ψ hm ht hp => ?_⟩
  obtain ⟨L, h1, h2, h3⟩ := h ψ hm ht hp
  refine ⟨fun s => (∏ v ∈ S, (1 - ψ.term s v.asIdeal)) * L s, ⟨.mul (.fun_finsetProd fun v _ => (ψ.mild_term _).1.const_sub 1) h1, fun s hs => ?_⟩, fun y => ?_⟩
  · have p := (hasProd_prod_of_ne_finset_one (L := .unconditional _) (s := S) (f := fun v => if v ∈ S then 1 - ψ.term s v.asIdeal else 1) fun v hv => if_neg hv).mul (ψ.hasProd (s := s) (by linarith))
    beta_reduce
    rw [h2 s (by linarith), ← Finset.prod_ite_of_true (s := S) (p := (· ∈ S)) (fun _ h => h) _ fun _ => 1]
    have key {f : Pl K → ℂ} {a} (h : HasProd ({v | v ∉ S}.mulIndicator f) a) : HasProd (fun v : {v // v ∉ S} => f v) a := hasProd_subtype_iff_mulIndicator.2 h
    refine key (f := fun v => (eulerFactorPolynomial {ψ.χ v.asIdeal} (qs v s))⁻¹) (p.congr_fun fun v => ?_)
    by_cases hv : v ∈ S
    · rw [Set.mulIndicator_of_notMem (by simpa), if_pos hv, mul_inv_cancel₀ (sub_ne_zero.2 fun e => by simpa [← e] using ψ.norm_term_lt (s := s) (by linarith) v)]
    · rw [Set.mulIndicator_of_mem (by simpa), if_neg hv, one_mul, term_apply]
      simp [eulerFactorPolynomial, qs, q, cpow_neg, div_eq_mul_inv]
  · have r : (1 / 2 - j + y * I : ℂ).re = 1 / 2 - j := by simp
    have : (1 : ℝ) ≤ j := mod_cast hj
    beta_reduce
    rw [norm_mul, mul_assoc, norm_prod]
    gcongr with v
    exacts [(norm_sub_le _ _).trans (add_le_add norm_one.le (r ▸ ψ.norm_term_le (by linarith))), h3 y]

end GeneralLinearForms.NoTransfers.Family
