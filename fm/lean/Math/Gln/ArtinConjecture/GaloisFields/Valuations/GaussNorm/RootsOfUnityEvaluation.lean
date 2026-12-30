import Mathlib
set_option autoImplicit false
noncomputable section
open Polynomial
namespace ArtinGaloisProofs.F8A_gauss

section roots
variable {C : Type} [Field C] (v : Valuation C NNReal)

theorem v_eq_one_of_pow {μ : C} {m : ℕ} (hm : m ≠ 0) (h : μ ^ m = 1) : v μ = 1 := by
  have : v μ ^ m = 1 := by rw [← map_pow, h, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le hm).1 this

theorem v_geom_le {μ : C} (hμ : v μ = 1) (a : ℕ) : v (∑ i ∈ Finset.range a, μ ^ i) ≤ 1 :=
  Valuation.map_sum_le v fun i _ => by rw [map_pow, hμ, one_pow]

theorem v_one_sub_pow_le {μ : C} (hμ : v μ = 1) (a : ℕ) : v (1 - μ ^ a) ≤ v (1 - μ) := by
  rw [← mul_neg_geom_sum, map_mul]
  exact mul_le_of_le_one_right' (v_geom_le v hμ a)

theorem v_prim_eq {μ ν : C} {m : ℕ} (hm : m ≠ 0) (hμ : IsPrimitiveRoot μ m) (hν : IsPrimitiveRoot ν m) :
    v (1 - ν) = v (1 - μ) := by
  have : NeZero m := ⟨hm⟩
  have h1 : v μ = 1 := v_eq_one_of_pow v hm hμ.pow_eq_one
  have h2 : v ν = 1 := v_eq_one_of_pow v hm hν.pow_eq_one
  obtain ⟨a, -, ha⟩ := hμ.eq_pow_of_pow_eq_one hν.pow_eq_one
  obtain ⟨b, -, hb⟩ := hν.eq_pow_of_pow_eq_one hμ.pow_eq_one
  refine le_antisymm ?_ ?_
  · rw [← ha]; exact v_one_sub_pow_le v h1 a
  · rw [← hb]; exact v_one_sub_pow_le v h2 b

variable (p : ℕ) [Fact p.Prime]

theorem v_prim_pow (hvp : v (p : C) = (p : NNReal)⁻¹) (n : ℕ) {μ : C} (hμ : IsPrimitiveRoot μ (p ^ (n + 1))) :
    v (μ - 1) ^ (p ^ (n + 1)).totient = (p : NNReal)⁻¹ := by
  have hm : p ^ (n + 1) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have e1 := eval_one_cyclotomic_prime_pow (R := C) (p := p) n
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hμ, eval_prod] at e1
  have e2 : v (∏ j ∈ primitiveRoots (p ^ (n + 1)) C, eval 1 (X - Polynomial.C j)) = v (p : C) := by rw [e1]
  rw [map_prod, hvp] at e2
  rw [← e2, ← hμ.card_primitiveRoots, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun ν hν => ?_
  rw [eval_sub, eval_X, eval_C, Valuation.map_sub_swap]
  exact (v_prim_eq v hm hμ ((mem_primitiveRoots (Nat.pos_of_ne_zero hm)).1 hν)).symm

def tt (n : ℕ) : ℝ := ((p : ℝ)⁻¹) ^ ((((p ^ (n + 1)).totient : ℕ) : ℝ)⁻¹)

theorem tot_pos (n : ℕ) : 0 < (p ^ (n + 1)).totient :=
  Nat.totient_pos.2 (pow_pos (Fact.out : p.Prime).pos _)

theorem v_prim_eq_tt (hvp : v (p : C) = (p : NNReal)⁻¹) (n : ℕ) {μ : C} (hμ : IsPrimitiveRoot μ (p ^ (n + 1))) :
    ((v (μ - 1) : NNReal) : ℝ) = tt p n := by
  have h := congrArg (fun x : NNReal => (x : ℝ)) (v_prim_pow v p hvp n hμ)
  simp only [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast] at h
  unfold tt
  rw [← h, ← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg _),
    mul_inv_cancel₀ (by exact_mod_cast (tot_pos p n).ne'), Real.rpow_one]

theorem p_inv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
theorem p_inv_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem tt_pos (n : ℕ) : 0 < tt p n := Real.rpow_pos_of_pos (p_inv_pos p) _
theorem tt_lt_one (n : ℕ) : tt p n < 1 :=
  Real.rpow_lt_one (p_inv_pos p).le (p_inv_lt_one p) (inv_pos.2 (by exact_mod_cast tot_pos p n))

theorem tt_pow (n m : ℕ) : tt p (n + m) ^ (p ^ m) = tt p n := by
  unfold tt
  rw [← Real.rpow_natCast, ← Real.rpow_mul (p_inv_pos p).le]
  congr 1
  have hp := (Fact.out : p.Prime)
  rw [Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hp, pow_add]
  have : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have : (0 : ℝ) < (p : ℝ) - 1 := by have := hp.one_lt; rw [sub_pos]; exact_mod_cast this
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
  field_simp

theorem tt_mono {n m : ℕ} (h : n ≤ m) : tt p n ≤ tt p m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← tt_pow p n k]
  exact pow_le_of_le_one (tt_pos p _).le (tt_lt_one p _).le (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

theorem tendsto_tt : Filter.Tendsto (tt p) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun n : ℕ => ((((p ^ (n + 1)).totient : ℕ) : ℝ)⁻¹)) Filter.atTop (nhds 0) := by
    refine tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ?_)
    refine Filter.tendsto_atTop_mono (fun n => ?_) (Filter.tendsto_add_atTop_nat 1)
    rw [Nat.totient_prime_pow_succ (Fact.out : p.Prime)]
    have := (Fact.out : p.Prime).two_le
    calc n + 1 ≤ p ^ n := Nat.lt_pow_self (by omega)
      _ ≤ p ^ n * (p - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h2 := ((Real.continuousAt_const_rpow (a := (p : ℝ)⁻¹) (p_inv_pos p).ne').tendsto).comp h1
  rw [Real.rpow_zero] at h2
  exact h2

end roots


section eval
variable {W : Type} [CommRing W] [IsLocalRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W]
variable (p : ℕ) [Fact p.Prime]

def rootOfUnityShiftPolynomial (N : ℕ) : W[X] := (X + 1) ^ (p ^ N) - 1

omit [IsLocalRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W] in
theorem natDegree_X_add_one_pow [Nontrivial W] (k : ℕ) : ((X + 1 : W[X]) ^ k).natDegree = k := by
  rw [natDegree_pow', show (X + 1 : W[X]) = X + Polynomial.C 1 by simp, natDegree_X_add_C, mul_one]
  rw [show (X + 1 : W[X]) = X + Polynomial.C 1 by simp, (monic_X_add_C (1 : W)).leadingCoeff, one_pow]
  exact one_ne_zero

omit [IsAdicComplete (IsLocalRing.maximalIdeal W) W] in
theorem natDegree_gpol (N : ℕ) : (rootOfUnityShiftPolynomial (W := W) p N).natDegree = p ^ N := by
  have h1 := natDegree_X_add_one_pow (W := W) (p ^ N)
  unfold rootOfUnityShiftPolynomial
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [h1, natDegree_one]; exact pow_pos (Fact.out : p.Prime).pos _), h1]

omit [IsAdicComplete (IsLocalRing.maximalIdeal W) W] in
theorem gpol_distinguished (hpW : (p : W) ∈ IsLocalRing.maximalIdeal W) (N : ℕ) :
    (rootOfUnityShiftPolynomial (W := W) p N).IsDistinguishedAt (IsLocalRing.maximalIdeal W) where
  monic := by
    unfold rootOfUnityShiftPolynomial
    refine Monic.sub_of_left ?_ ?_
    · rw [show (X + 1 : W[X]) = X + Polynomial.C 1 by simp]; exact (monic_X_add_C (1 : W)).pow _
    · refine degree_lt_degree ?_
      rw [natDegree_one, natDegree_X_add_one_pow]; exact pow_pos (Fact.out : p.Prime).pos _
  mem := by
    intro n hn
    rw [natDegree_gpol] at hn
    unfold rootOfUnityShiftPolynomial
    rw [coeff_sub, coeff_X_add_one_pow, coeff_one]
    by_cases h0 : n = 0
    · subst h0; simp
    · rw [if_neg h0, sub_zero]
      obtain ⟨c, hc⟩ := (Fact.out : p.Prime).dvd_choose_pow h0 hn.ne
      rw [hc, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ hpW

variable {C : Type} [Field C] [Algebra W C]

omit [IsLocalRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W] in
def evQ (N : ℕ) (y : C) (hy : (1 + y) ^ (p ^ N) = 1) : (W[X] ⧸ Ideal.span {rootOfUnityShiftPolynomial (W := W) p N}) →ₐ[W] C :=
  Ideal.Quotient.liftₐ (Ideal.span {rootOfUnityShiftPolynomial (W := W) p N}) (aeval y) (fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      simp only [rootOfUnityShiftPolynomial, map_mul, map_sub, map_pow, map_add, aeval_X, map_one]
      rw [add_comm y, hy, sub_self, mul_zero])

omit [IsLocalRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W] in
theorem evalQuotient_mk (N : ℕ) (y : C) (hy : (1 + y) ^ (p ^ N) = 1) (P : W[X]) :
    evQ p N y hy (Ideal.Quotient.mk _ P) = aeval y P := rfl

def evT (hpW : (p : W) ∈ IsLocalRing.maximalIdeal W) (N : ℕ) (y : C) (hy : (1 + y) ^ (p ^ N) = 1) :
    PowerSeries W →ₐ[W] C :=
  (evQ p N y hy).comp ((gpol_distinguished p hpW N).algEquivQuotient.symm.toAlgHom.comp (Ideal.Quotient.mkₐ W _))

theorem evalPowerSeries_X (hpW : (p : W) ∈ IsLocalRing.maximalIdeal W) (N : ℕ) (y : C) (hy : (1 + y) ^ (p ^ N) = 1) :
    evT p hpW N y hy PowerSeries.X = y := by
  have : (gpol_distinguished p hpW N).algEquivQuotient.symm (Ideal.Quotient.mk _ PowerSeries.X) = Ideal.Quotient.mk _ X := by
    rw [AlgEquiv.symm_apply_eq]
    simp
  change evQ p N y hy ((gpol_distinguished p hpW N).algEquivQuotient.symm (Ideal.Quotient.mk _ PowerSeries.X)) = _
  rw [this, evalQuotient_mk, aeval_X]

theorem valuation_evalPowerSeries_le_one (hpW : (p : W) ∈ IsLocalRing.maximalIdeal W) (N : ℕ) (y : C) (hy : (1 + y) ^ (p ^ N) = 1)
    (v : Valuation C NNReal) (hy1 : v y ≤ 1) (hW : ∀ w, v (algebraMap W C w) ≤ 1) (a : PowerSeries W) :
    v (evT p hpW N y hy a) ≤ 1 := by
  obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective
    ((gpol_distinguished p hpW N).algEquivQuotient.symm (Ideal.Quotient.mk _ a))
  have : evT p hpW N y hy a = aeval y P := by
    change evQ p N y hy ((gpol_distinguished p hpW N).algEquivQuotient.symm (Ideal.Quotient.mk _ a)) = _
    rw [← hP, evalQuotient_mk]
  rw [this, aeval_eq_sum_range]
  refine Valuation.map_sum_le v fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (hW _) (pow_le_one' hy1 _)

end eval

end ArtinGaloisProofs.F8A_gauss
