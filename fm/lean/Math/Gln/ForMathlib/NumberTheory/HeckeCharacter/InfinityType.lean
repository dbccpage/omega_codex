import Gln.ForMathlib.NumberTheory.HeckeCharacter.Defs
import Gln.ForMathlib.NumberTheory.NumberField.InfinitePlaces

noncomputable section
namespace HeckeCharacter
open NumberField Complex AlgebraicNumberTheory
open scoped Classical ComplexConjugate

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K]

structure InfinityType (K : Type) [Field K] where
  k : InfinitePlace K → ℤ
  t : InfinitePlace K → ℝ

def InfinityType.IsNormalized (T : InfinityType K) : Prop := ∑ w : InfinitePlace K, (w.mult : ℝ) * T.t w = 0

def InfinityType.neg (T : InfinityType K) : InfinityType K := ⟨-T.k, -T.t⟩

def InfinityType.eval (T : InfinityType K) (a : K) : ℂ :=
  ∏ w : InfinitePlace K, (w.embedding a / (w a : ℝ)) ^ T.k w * cexp (I * w.mult * T.t w * Real.log (w a))

example : (⟨fun _ => 1, 0⟩ : InfinityType ℚ).eval (-2) = -1 := by
  rw [InfinityType.eval, Fintype.prod_subsingleton _ Rat.infinitePlace, ← InfinitePlace.norm_embedding_eq]
  simp

def InfinityType.degree (T : InfinityType K) (w : InfinitePlace K) : ℕ :=
  if w.IsReal then (T.k w).natAbs % 2 else (T.k w).natAbs

def InfinityType.gammaFactor (T : InfinityType K) (s : ℂ) : ℂ :=
  ∏ w : InfinitePlace K, if w.IsReal then Gammaℝ (s - I * T.t w + T.degree w)
    else Gammaℂ (s - I * T.t w + T.degree w / 2)

def IsFiniteOrderType (T : InfinityType K) : Prop := T.t = 0 ∧ ∀ w : InfinitePlace K, ¬ w.IsReal → T.k w = 0

def degreeSum (T : InfinityType K) : ℕ := ∑ w : InfinitePlace K, T.degree w

theorem InfinityType.eval_mul (T : InfinityType K) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) : T.eval (a * b) = T.eval a * T.eval b := by
  rw [InfinityType.eval, InfinityType.eval, InfinityType.eval, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [map_mul, map_mul, Real.log_mul ((map_ne_zero w).2 ha) ((map_ne_zero w).2 hb), ofReal_mul, ofReal_add, mul_add,
    Complex.exp_add, mul_div_mul_comm, mul_zpow]
  ring

theorem InfinityType.norm_eval (T : InfinityType K) (a : K) (ha : a ≠ 0) : ‖T.eval a‖ = 1 := by
  rw [InfinityType.eval, norm_prod]
  refine Finset.prod_eq_one fun w _ => ?_
  rw [norm_mul, norm_zpow, norm_embedding_div_eq_one w ha, one_zpow, one_mul, Complex.norm_exp]
  simp

theorem InfinityType.eval_ne_zero (T : InfinityType K) {x : K} (hx : x ≠ 0) : T.eval x ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [T.norm_eval x hx]; exact one_ne_zero)

theorem InfinityType.isMulOffZero_eval (T : InfinityType K) : IsMulOffZero T.eval :=
  ⟨T.eval_mul, fun _ => T.eval_ne_zero⟩

theorem InfinityType.eval_neg (T : InfinityType K) (a : K) : T.neg.eval a = conj (T.eval a) := by
  rw [InfinityType.eval, InfinityType.eval, map_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hu : (w.embedding a / (w a : ℝ))⁻¹ = conj (w.embedding a / (w a : ℝ)) := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact Complex.inv_eq_conj (norm_embedding_div_eq_one w ha)
  rw [map_mul, map_zpow₀, ← hu, inv_zpow, ← zpow_neg, ← Complex.exp_conj]
  simp [InfinityType.neg]

theorem InfinityType.eval_div (T : InfinityType K) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) : T.eval (a / b) = T.eval a / T.eval b := by
  have h := InfinityType.eval_mul T (a / b) b (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  rw [h, mul_div_cancel_right₀ _ (T.eval_ne_zero hb)]

theorem InfinityType.eval_sub (T T' : InfinityType K) (a : K) (ha : a ≠ 0) :
    (⟨T.k - T'.k, T.t - T'.t⟩ : InfinityType K).eval a = T.eval a / T'.eval a := by
  simp only [InfinityType.eval, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  have h1 : w.embedding a / ((w a : ℝ) : ℂ) ≠ 0 :=
    div_ne_zero (by simpa using ha) (by simpa using ha)
  rw [mul_div_mul_comm, ← exp_sub, Pi.sub_apply, Pi.sub_apply, zpow_sub₀ h1]
  congr 2
  push_cast
  ring

theorem InfinityType.eval_eq_exp_of_degree_eq_zero (T : InfinityType K) (hk : ∀ w, T.degree w = 0) (a : K) (ha : a ≠ 0) :
    T.eval a = cexp (I * (∑ w : InfinitePlace K, (w.mult : ℝ) * T.t w * Real.log (w a) : ℝ)) := by
  rw [ofReal_sum, Finset.mul_sum, exp_sum]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hw := hk w
  unfold InfinityType.degree at hw
  have h1 : (w.embedding a / ((w a : ℝ) : ℂ)) ^ T.k w = 1 := by
    split_ifs at hw with hr
    · obtain ⟨j, hj⟩ : Even (T.k w) := Int.natAbs_even.1 (Nat.even_iff.2 hw)
      have hr' := InfinitePlace.embedding_of_isReal_apply hr a
      rw [← InfinitePlace.norm_embedding_eq, ← hr', Complex.norm_real, Real.norm_eq_abs, ← ofReal_div, hj,
        ← two_mul, zpow_mul, zpow_two, ← ofReal_mul, div_mul_div_comm, abs_mul_abs_self, div_self,
        ofReal_one, one_zpow]
      have : InfinitePlace.embedding_of_isReal hr a ≠ 0 := by simpa using ha
      exact mul_ne_zero this this
    · rw [Int.natAbs_eq_zero.1 hw, zpow_zero]
  rw [h1, one_mul]
  congr 1
  push_cast
  ring

theorem InfinityType.eval_eq_one_of_t_and_degree_eq_zero (T : InfinityType K) (ht : T.t = 0) (hk : ∀ w, T.degree w = 0) (a : K) (ha : a ≠ 0) :
    T.eval a = 1 := by
  simp [InfinityType.eval_eq_exp_of_degree_eq_zero T hk a ha, ht]

lemma InfinityType.IsNormalized.neg {T : InfinityType K} (hT : T.IsNormalized) : T.neg.IsNormalized := by
  unfold InfinityType.IsNormalized at *
  simpa [InfinityType.neg, Finset.sum_neg_distrib] using hT

lemma InfinityType.degree_neg (T : InfinityType K) (w : InfinitePlace K) : T.neg.degree w = T.degree w := by
  simp [InfinityType.degree, InfinityType.neg]

lemma IsFiniteOrderType.gammaFactor_neg (T : InfinityType K) (h : IsFiniteOrderType T) (s : ℂ) : T.neg.gammaFactor s = T.gammaFactor s := by
  simp only [InfinityType.gammaFactor, InfinityType.degree_neg]
  simp [InfinityType.neg, h.1]

lemma IsFiniteOrderType.gammaFactor_eq_prod (T : InfinityType K) (h : IsFiniteOrderType T) (s : ℂ) :
    T.gammaFactor s = ∏ w : InfinitePlace K, Gammaℝ s ^ (1 - T.degree w) *
      Gammaℝ (s + 1) ^ (T.degree w + if w.IsReal then 0 else 1) := by
  refine Finset.prod_congr rfl fun w _ => ?_
  by_cases hw : w.IsReal
  · have : T.degree w = 0 ∨ T.degree w = 1 := by simp only [InfinityType.degree, if_pos hw]; omega
    rcases this with h0 | h0 <;> simp [hw, h0, h.1]
  · have : T.degree w = 0 := by simp [InfinityType.degree, hw, h.2 w hw]
    simp [hw, this, h.1, Gammaℝ_mul_Gammaℝ_add_one]

lemma IsFiniteOrderType.isNormalized {T : InfinityType K} (h : IsFiniteOrderType T) : T.IsNormalized := by
  simp [InfinityType.IsNormalized, h.1]

lemma IsFiniteOrderType.degree_le_one (T : InfinityType K) (h : IsFiniteOrderType T) (w : InfinitePlace K) : T.degree w ≤ 1 := by
  by_cases hw : w.IsReal
  · simp only [InfinityType.degree, if_pos hw]; omega
  · simp [InfinityType.degree, hw, h.2 w hw]

theorem InfinityType.conj_eval_div (T : InfinityType K) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    conj (T.eval (a / b)) = T.eval b / T.eval a := by
  rw [← Complex.inv_eq_conj (T.norm_eval _ (div_ne_zero ha hb)), T.eval_div a b ha hb, inv_div]

theorem InfinityType.eval_natCast (T : InfinityType K) (hT : T.t = 0) {r : ℕ} (hr : r ≠ 0) : T.eval (r : K) = 1 := by
  simp only [InfinityType.eval, hT]
  refine Finset.prod_eq_one fun w _ => ?_
  have : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have h2 : w (r : K) = r := by rw [← InfinitePlace.norm_embedding_eq]; simp
  simp [h2, this]

def InfinityType.pow (T : InfinityType K) (j : ℕ) : InfinityType K := ⟨fun w => T.k w * j, fun w => T.t w * j⟩

theorem InfinityType.eval_pow (T : InfinityType K) (j : ℕ) (a : K) : (InfinityType.pow T j).eval a = T.eval a ^ j := by
  simp only [InfinityType.eval, InfinityType.pow, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [mul_pow, zpow_mul, zpow_natCast, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem IsFiniteOrderType.degreeSum_pow (T : InfinityType K) (hT : IsFiniteOrderType T) (j : ℕ) :
    degreeSum (InfinityType.pow T j) = if Even j then 0 else degreeSum T := by
  have key : ∀ w, (InfinityType.pow T j).degree w = if Even j then 0 else T.degree w := by
    intro w
    by_cases hw : w.IsReal
    · simp only [InfinityType.degree, InfinityType.pow, hw, if_true, Int.natAbs_mul, Int.natAbs_natCast]
      split_ifs with hj
      · rw [Nat.mul_mod, Nat.even_iff.1 hj]; simp
      · rw [Nat.mul_mod, Nat.not_even_iff.1 hj]; simp
    · simp [InfinityType.degree, InfinityType.pow, hw, hT.2 w hw]
  simp only [degreeSum, key]
  split_ifs <;> simp

def InfinityType.shift (T : InfinityType K) (t : ℝ) : InfinityType K := ⟨T.k, fun w => T.t w - t⟩

theorem InfinityType.eval_shift (T : InfinityType K) (t : ℝ) (a : 𝓞 K) (ha : a ≠ 0) :
    (InfinityType.shift T t).eval (a : K) = T.eval (a : K) * (Ideal.absNorm (Ideal.span {a}) : ℂ) ^ (-(t * I)) := by
  have hN : Ideal.absNorm (Ideal.span {a}) ≠ 0 := by simp [ha]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hN), ← Complex.natCast_log, log_absNorm_span_singleton_eq_sum a ha]
  push_cast
  rw [Finset.sum_mul, Complex.exp_sum, InfinityType.eval, InfinityType.eval, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [mul_assoc ((w.embedding (a : K) / (w (a : K) : ℂ)) ^ T.k w), ← Complex.exp_add]
  simp only [InfinityType.shift]
  push_cast
  congr 2
  ring

theorem InfinityType.exists_isNormalized_shift (T : InfinityType K) : ∃ t : ℝ, (InfinityType.shift T t).IsNormalized := by
  refine ⟨(∑ w : InfinitePlace K, (w.mult : ℝ) * T.t w) / Module.finrank ℚ K, ?_⟩
  simp only [InfinityType.IsNormalized, InfinityType.shift, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq]
  rw [mul_div_cancel₀ _ (by exact_mod_cast Module.finrank_pos.ne'), sub_self]

theorem InfinityType.differentiable_inv_gammaFactor (T : InfinityType K) : Differentiable ℂ fun s => (T.gammaFactor s)⁻¹ := by
  simp only [InfinityType.gammaFactor, ← Finset.prod_inv_distrib]
  refine Differentiable.fun_finsetProd fun w _ => ?_
  split_ifs with h
  · exact differentiable_Gammaℝ_inv.comp (by fun_prop)
  · exact differentiable_Gammaℂ_inv.comp (by fun_prop)

theorem InfinityType.gammaFactor_ne_zero_of_re_pos (T : InfinityType K) (s : ℂ) (hs : 0 < s.re) : T.gammaFactor s ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun w _ => ?_
  have h : ∀ x : ℝ, 0 ≤ x → 0 < (s - I * T.t w + x).re := fun x hx => by simp; linarith
  split_ifs
  · have := h (T.degree w) (by positivity)
    exact Gammaℝ_ne_zero_of_re_pos (by simpa using this)
  · have := h (T.degree w / 2) (by positivity)
    push_cast at this
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by simp [Complex.cpow_eq_zero_iff, Real.pi_ne_zero]))
      (Gamma_ne_zero_of_re_pos this)

end HeckeCharacter
