import Gln.ForMathlib.NumberTheory.HeckeLFunction.Theta.Transformation
import Gln.ForMathlib.NumberTheory.NumberField.ClassRepresentatives

noncomputable section
namespace HeckeLFunction
open NumberField NumberField.Units MeasureTheory Complex Filter Asymptotics AlgebraicNumberTheory
open AnalyticNumberTheory HeckeCharacter
open scoped Classical Real nonZeroDivisors ComplexConjugate

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K]

theorem heckeTheta_unitLog_periodic (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥)
    (hψ : IsHeckeCharacter m T.eval ψ) (hT : T.IsNormalized) (J : Ideal (𝓞 K)) (s : ℝ) (i : Fin (Units.rank K))
    (v : Fin (Units.rank K) → ℝ) :
    heckeTheta m T ψ J (fun w => unitLog K (v + Pi.single i 1) w + s) * archTwist T (unitLog K (v + Pi.single i 1)) =
      heckeTheta m T ψ J (fun w => unitLog K v w + s) * archTwist T (unitLog K v) := by
  have e : ∀ v, archTwist T (fun w => unitLog K v w + s) = archTwist T (unitLog K v) := fun v => by
    rw [archTwist_add, archTwist_const T hT, mul_one]
  rw [← e, ← e, ← heckeTheta_unit_mul_archTwist m T ψ hm hψ J (fundSystem K i) (fun w => unitLog K v w + s)]
  simp only [unitLog_add, unitLog_single, add_right_comm]

theorem sqrt_level_mul_absNorm_pos (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (A : Ideal (𝓞 K)) (hA : A ≠ ⊥) :
    0 < √(level m : ℝ) * Ideal.absNorm A := by
  have h1 : (0 : ℝ) < level m := by exact_mod_cast level_pos m hm
  have h2 : 0 < Ideal.absNorm A := absNorm_pos_of_ne_bot hA
  have h3 : (0 : ℝ) < Ideal.absNorm A := by exact_mod_cast h2
  positivity

theorem continuous_thetaIntegrand (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥)
    (hψ : IsHeckeCharacter m T.eval ψ) (J : Ideal (𝓞 K)) : Continuous (Function.uncurry (thetaIntegrand m T ψ J)) := by
  refine ((continuous_heckeTheta m T ψ hm hψ J).comp (continuous_pi fun w => ?_)).mul
    ((continuous_archTwist T).comp (continuous_unitLog.comp continuous_snd))
  exact (((continuous_apply w).comp continuous_unitLog).comp continuous_snd).add continuous_fst

theorem continuousOn_thetaSum (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥)
    (hψ : IsHeckeCharacter m T.eval ψ) (rep : ClassGroup (𝓞 K) → Ideal (𝓞 K)) (hrep : IsClassRepresentatives m rep) :
    ContinuousOn (thetaSum m T ψ rep) (Set.Ioi 0) := by
  unfold thetaSum
  refine continuousOn_finsetSum _ fun c _ => continuousOn_const.mul ?_
  simp only [thetaAverage_eq]
  have hc := continuous_parametric_integral_of_continuous (μ := volume) (continuous_thetaIntegrand m T ψ hm hψ (rep c))
    (isCompact_Icc : IsCompact (unitCube K))
  refine hc.comp_continuousOn (((continuousOn_id.div_const _).log fun x hx => ?_).div_const _)
  exact (div_pos hx (sqrt_level_mul_absNorm_pos m hm _ (hrep.ne_bot c))).ne'

theorem norm_gaussianKernel_decay (k : InfinitePlace K → ℤ) (M s : ℝ) (hs : 0 ≤ s) (u : InfinitePlace K → ℝ)
    (hu : ∀ w, |u w - s| ≤ M) (x : 𝓞 K) (hx : x ≠ 0) :
    ‖gaussianKernel k u (x : K)‖ ≤ (∏ w : InfinitePlace K, Real.exp (2 * M) ^ (⟨k, 0⟩ : InfinityType K).degree w) *
      Real.exp (s * ∑ w : InfinitePlace K, ((⟨k, 0⟩ : InfinityType K).degree w : ℝ)) *
      Real.exp (-(π * Real.exp (-2 * M) * (Real.exp (2 * s) - 1))) * ‖gaussianKernel k (fun _ => -M) (x : K)‖ := by
  refine (norm_gaussianKernel_le k (s - M) (s + M) u (fun w => by linarith [(abs_le.mp (hu w)).1])
    (fun w => by linarith [(abs_le.mp (hu w)).2]) _).trans ?_
  rw [show s + M - (s - M) = 2 * M by ring, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set E := Real.exp (-2 * M)
  set F := Real.exp (2 * s)
  have hF : 1 ≤ F := Real.one_le_exp (by linarith)
  have e : ∀ w : InfinitePlace K, (w (x : K) * Real.exp (s - M)) ^ (⟨k, 0⟩ : InfinityType K).degree w *
      Real.exp (-(π * w.mult * (w (x : K)) ^ 2 * Real.exp (2 * (s - M)))) =
      (Real.exp (s * (⟨k, 0⟩ : InfinityType K).degree w) * Real.exp (-(π * E * (F - 1) * (w.mult * (w (x : K)) ^ 2)))) *
      ((w (x : K) * Real.exp (-M)) ^ (⟨k, 0⟩ : InfinityType K).degree w *
      Real.exp (-(π * w.mult * (w (x : K)) ^ 2 * Real.exp (2 * -M)))) := fun w => by
    rw [show 2 * (s - M) = 2 * s + -2 * M by ring, Real.exp_add, show 2 * -M = -2 * M by ring,
      sub_eq_add_neg s M, Real.exp_add s (-M), mul_comm s _, Real.exp_nat_mul, mul_pow, mul_pow, mul_pow]
    rw [show -(π * w.mult * (w (x : K)) ^ 2 * (F * E)) = -(π * E * (F - 1) * (w.mult * (w (x : K)) ^ 2)) +
      -(π * w.mult * (w (x : K)) ^ 2 * E) by ring, Real.exp_add]
    ring
  simp only [norm_gaussianKernel, e, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [← mul_assoc (Real.exp _)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (by positivity)) (by positivity)
  have := one_le_sum_mult_mul_sq x hx
  have h1 : 0 ≤ π * E * (F - 1) := by
    have := Real.pi_pos
    have := Real.exp_pos (-2 * M)
    have : 0 ≤ F - 1 := by linarith
    positivity
  nlinarith [mul_nonneg h1 (sub_nonneg.mpr this)]

theorem norm_thetaIntegrand_sub_le (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥)
    (hψ : IsHeckeCharacter m T.eval ψ) (J : Ideal (𝓞 K)) : ∃ C D a : ℝ, 0 < a ∧ ∀ s, 0 ≤ s → ∀ v ∈ unitCube K,
      ‖thetaIntegrand m T ψ J s v - finitePart m T.eval ψ 0 * gaussianKernel T.k 0 0 * archTwist T (unitLog K v)‖ ≤
        C * Real.exp (s * D) * Real.exp (-(a * (Real.exp (2 * s) - 1))) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (unitCube K)).exists_bound_of_continuousOn
    (continuous_unitLog (K := K)).continuousOn
  refine ⟨(∏ w : InfinitePlace K, Real.exp (2 * M) ^ T.degree w) * ∑' x : J, ‖gaussianKernel T.k (fun _ => -M) ((x : 𝓞 K) : K)‖,
    ∑ w : InfinitePlace K, (T.degree w : ℝ), π * Real.exp (-2 * M), by positivity, fun s hs v hv => ?_⟩
  set u : InfinitePlace K → ℝ := fun w => unitLog K v w + s with hu
  have hsum : Summable fun x : J => finitePart m T.eval ψ x * gaussianKernel T.k u ((x : 𝓞 K) : K) :=
    Summable.of_norm_bounded (summable_norm_gaussianKernel_ideal T.k u J) fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_finitePart_le_one hm T.isMulOffZero_eval hψ _)
  rw [thetaIntegrand, ← sub_mul, norm_mul, norm_archTwist, mul_one, heckeTheta, hsum.tsum_eq_add_tsum_ite 0]
  simp only [ZeroMemClass.coe_zero, map_zero, gaussianKernel_apply_zero, add_sub_cancel_left]
  calc _ ≤ ∑' x : J, (∏ w : InfinitePlace K, Real.exp (2 * M) ^ T.degree w) *
        Real.exp (s * ∑ w : InfinitePlace K, (T.degree w : ℝ)) *
        Real.exp (-(π * Real.exp (-2 * M) * (Real.exp (2 * s) - 1))) * ‖gaussianKernel T.k (fun _ => -M) ((x : 𝓞 K) : K)‖ := by
        refine tsum_of_norm_bounded (((summable_norm_gaussianKernel_ideal T.k (fun _ => -M) J).mul_left _).hasSum) fun x => ?_
        split_ifs with h
        · rw [norm_zero]; positivity
        · rw [norm_mul]
          refine (mul_le_of_le_one_left (norm_nonneg _) (norm_finitePart_le_one hm T.isMulOffZero_eval hψ _)).trans ?_
          refine norm_gaussianKernel_decay T.k M s hs u (fun w => ?_) x fun hx => h (Subtype.ext hx)
          simpa [hu] using (norm_le_pi_norm (unitLog K v) w).trans (hM v hv)
    _ = _ := by rw [tsum_mul_left]; ring

theorem thetaAverage_sub_isBigO (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥)
    (hψ : IsHeckeCharacter m T.eval ψ) (J : Ideal (𝓞 K)) (r : ℝ) :
    (fun x => thetaAverage m T ψ J x - finitePart m T.eval ψ 0 * gaussianKernel T.k 0 0 * ∫ v in unitCube K, archTwist T (unitLog K v)) =O[atTop]
      fun x : ℝ => x ^ r := by
  obtain ⟨C, D, a, ha, hb⟩ := norm_thetaIntegrand_sub_le m T ψ hm hψ J
  set n : ℝ := (Module.finrank ℚ K : ℝ) with hndef
  have hn : 0 < n := by rw [hndef]; exact_mod_cast Module.finrank_pos
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((D / n - r) / (2 / n)) a ha).comp
    (tendsto_rpow_atTop (show (0 : ℝ) < 2 / n by positivity))).eventually_le_const (show (0 : ℝ) < 1 by norm_num)
  have : IsFiniteMeasure (volume.restrict (unitCube K)) :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc : IsCompact (unitCube K)).measure_lt_top.ne
  refine IsBigO.of_bound (|C| * Real.exp a * volume.real (unitCube K)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlim] with x hx hy
  have hx0 : 0 < x := by linarith
  set s := Real.log x / n with hs
  have hs0 : 0 ≤ s := div_nonneg (Real.log_nonneg hx) hn.le
  have hc : Continuous (thetaIntegrand m T ψ J s) := Continuous.uncurry_left s (continuous_thetaIntegrand m T ψ hm hψ J)
  have hK : IsCompact (unitCube K) := isCompact_Icc
  have hI1 : IntegrableOn (thetaIntegrand m T ψ J s) (unitCube K) volume := hc.continuousOn.integrableOn_compact hK
  have hI2 : IntegrableOn (fun v => finitePart m T.eval ψ 0 * gaussianKernel T.k 0 0 * archTwist T (unitLog K v)) (unitCube K) volume :=
    (continuous_const.mul ((continuous_archTwist T).comp (continuous_unitLog (K := K)))).continuousOn.integrableOn_compact hK
  rw [thetaAverage_eq, ← integral_const_mul, ← integral_sub hI1 hI2]
  refine (norm_setIntegral_le_of_norm_le_const (isCompact_Icc : IsCompact (unitCube K)).measure_lt_top
    (fun v hv => hb s hs0 v hv)).trans ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 r)]
  have e1 : Real.exp (2 * s) = x ^ (2 / n) := by
    rw [Real.rpow_def_of_pos hx0, hs]; ring_nf
  have e2 : Real.exp (s * D) = x ^ r * (x ^ (2 / n)) ^ ((D / n - r) / (2 / n)) := by
    rw [← Real.rpow_mul hx0.le, ← Real.rpow_add hx0, Real.rpow_def_of_pos hx0, hs]
    congr 1
    field_simp
    ring
  have e3 : Real.exp (-(a * (Real.exp (2 * s) - 1))) = Real.exp a * Real.exp (-a * x ^ (2 / n)) := by
    rw [e1, ← Real.exp_add]; ring_nf
  rw [e2, e3]
  simp only [Function.comp_apply] at hy
  rw [show Set.Icc (0 : Fin (Units.rank K) → ℝ) 1 = unitCube K from rfl]
  have hv : 0 ≤ volume.real (unitCube K) := measureReal_nonneg
  have hp : 0 ≤ x ^ r := Real.rpow_nonneg hx0.le r
  have hq : 0 ≤ (x ^ (2 / n)) ^ ((D / n - r) / (2 / n)) * Real.exp (-a * x ^ (2 / n)) := by positivity
  calc _ ≤ |C| * (x ^ r * (x ^ (2 / n)) ^ ((D / n - r) / (2 / n))) *
        (Real.exp a * Real.exp (-a * x ^ (2 / n))) * volume.real (unitCube K) := by
        gcongr
        exact le_abs_self C
    _ = |C| * Real.exp a * volume.real (unitCube K) * x ^ r *
        ((x ^ (2 / n)) ^ ((D / n - r) / (2 / n)) * Real.exp (-a * x ^ (2 / n))) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hy

theorem thetaSum_sub_isBigO (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥)
    (hψ : IsHeckeCharacter m T.eval ψ) (rep : ClassGroup (𝓞 K) → Ideal (𝓞 K)) (hrep : IsClassRepresentatives m rep) (r : ℝ) :
    (fun x => thetaSum m T ψ rep x - thetaConstantTerm m T ψ rep) =O[atTop] fun x : ℝ => x ^ r := by
  simp only [thetaSum, thetaConstantTerm, ← Finset.sum_sub_distrib, ← mul_sub]
  refine IsBigO.fun_sum fun c _ => IsBigO.const_mul_left ?_ _
  have hk := sqrt_level_mul_absNorm_pos m hm _ (hrep.ne_bot c)
  refine ((thetaAverage_sub_isBigO m T ψ hm hψ (rep c) r).comp_tendsto (tendsto_id.atTop_div_const hk)).trans ?_
  refine IsBigO.of_bound ((√(level m : ℝ) * Ideal.absNorm (rep c)) ^ (-r)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, id, Real.norm_eq_abs]
  rw [abs_of_pos (Real.rpow_pos_of_pos (div_pos hx hk) r), abs_of_pos (Real.rpow_pos_of_pos hx r),
    Real.div_rpow hx.le hk.le, Real.rpow_neg hk.le, div_eq_inv_mul]

theorem sum_mult_mul_placeLog_div (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (β : K) (c : Ideal (𝓞 K)) (h : IsGaussSumData m β c)
    (A B : Ideal (𝓞 K)) (δ : 𝓞 K) (hδ : δ ≠ 0) (hAB : A * c * B = Ideal.span {δ}) :
    β ≠ 0 ∧ ∑ w : InfinitePlace K, (w.mult : ℝ) * placeLog (β / δ) w =
      -Real.log (level m * Ideal.absNorm A * Ideal.absNorm B) := by
  have hδK : (δ : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hδ
  have hc : (Ideal.absNorm c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun e => h.1 (Ideal.absNorm_eq_zero_iff.mp e)
  have e1 : |Algebra.norm ℚ β| * (level m : ℚ) = Ideal.absNorm c := by
    have := congrArg FractionalIdeal.absNorm h.2.2
    rw [map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
      FractionalIdeal.coeIdeal_absNorm, map_mul, NumberField.absNorm_differentIdeal (K := K)] at this
    rw [← this, level, mul_comm (NumberField.discr K).natAbs]
  have hβ : β ≠ 0 := by
    rintro rfl
    exact hc (by simpa using e1.symm)
  have e2 : |Algebra.norm ℚ (δ : K)| = (Ideal.absNorm A * Ideal.absNorm c * Ideal.absNorm B : ℚ) := by
    rw [← FractionalIdeal.absNorm_span_singleton (R := 𝓞 K)]
    show FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K δ)) = _
    rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_absNorm, ← hAB]
    simp
  refine ⟨hβ, ?_⟩
  have hN : ∑ w : InfinitePlace K, (w.mult : ℝ) * placeLog (β / δ) w = Real.log (|Algebra.norm ℚ (β / δ)| : ℚ) := by
    rw [← InfinitePlace.prod_eq_abs_norm, Real.log_prod]
    · simp [placeLog, Real.log_pow]
    · intro w _
      exact pow_ne_zero _ (InfinitePlace.pos_iff.mpr (div_ne_zero hβ hδK)).ne'
  have hdiv : Algebra.norm ℚ (β / δ) = Algebra.norm ℚ β / Algebra.norm ℚ (δ : K) := by
    rw [eq_div_iff (by simpa [Algebra.norm_eq_zero_iff] using hδK), ← map_mul, div_mul_cancel₀ β hδK]
  rw [hN, hdiv, abs_div, e2, ← Real.log_inv]
  congr 1
  have hA : (Ideal.absNorm A : ℚ) * Ideal.absNorm c * Ideal.absNorm B ≠ 0 := by
    rw [← e2]; simpa [Algebra.norm_eq_zero_iff] using hδK
  have hl : (level m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (level_pos m hm).ne'
  have e3 : |Algebra.norm ℚ β| = Ideal.absNorm c / (level m : ℚ) := by rw [← e1]; field_simp
  rw [e3]
  have hcR : (Ideal.absNorm c : ℝ) ≠ 0 := by exact_mod_cast hc
  push_cast
  field_simp

theorem finitePart_mul_conj_eval_div (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ)
    (β : K) (hβ : β ≠ 0) (A c B : Ideal (𝓞 K)) (δ : 𝓞 K) (hδ : δ ≠ 0) (hAB : A * c * B = Ideal.span {δ}) :
    finitePart m T.eval ψ δ * conj (T.eval (β / δ)) = ψ A * ψ c * ψ B / T.eval β := by
  have hδK : (δ : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hδ
  have hd : T.eval (δ : K) ≠ 0 := T.eval_ne_zero hδK
  rw [finitePart, if_neg hδ, ← hAB, map_mul, map_mul, InfinityType.conj_eval_div T _ _ hβ hδK]
  field_simp

theorem thetaIntegrand_one_div (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥)
    (hψ : IsHeckeCharacter m T.eval ψ) (hT : T.IsNormalized) (hp : IsConductor m T.eval ψ) (β : K) (c : Ideal (𝓞 K))
    (h : IsGaussSumData m β c) (A B : Ideal (𝓞 K)) (δ : 𝓞 K) (hδ : δ ≠ 0) (hA0 : A ≠ ⊥) (hB0 : B ≠ ⊥)
    (hA : IsCoprime A m) (hB : IsCoprime B m) (hAB : A * c * B = Ideal.span {δ}) (x : ℝ) (hx : 0 < x) :
    ∃ v0, ∀ v, thetaIntegrand m T ψ A (Real.log (1 / x / (√(level m : ℝ) * Ideal.absNorm A)) / Module.finrank ℚ K) v =
      ψ A * (heckeRootNumber m T ψ β c * x * ψ B) *
        thetaIntegrand m T.neg (conjChar ψ) B (Real.log (x / (√(level m : ℝ) * Ideal.absNorm B)) / Module.finrank ℚ K) (v0 - v) := by
  obtain ⟨hβ, hΛ⟩ := sum_mult_mul_placeLog_div m hm β c h A B δ hδ hAB
  set n : ℝ := (Module.finrank ℚ K : ℝ) with hn
  have hn0 : n ≠ 0 := by rw [hn]; exact_mod_cast Module.finrank_pos.ne'
  have hmult : ∑ w : InfinitePlace K, (w.mult : ℝ) = n := by
    rw [hn, ← InfinitePlace.sum_mult_eq]; push_cast; rfl
  set Λ := ∑ w : InfinitePlace K, (w.mult : ℝ) * placeLog (β / δ) w
  obtain ⟨v0, hv0, -⟩ := existsUnique_unitLog_eq (fun w => placeLog (β / δ) w - Λ / n) (by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmult, Λ]
    field_simp
    ring)
  refine ⟨v0, fun v => ?_⟩
  have hκA := sqrt_level_mul_absNorm_pos m hm A hA0
  have hκB := sqrt_level_mul_absNorm_pos m hm B hB0
  set x₁ := 1 / x / (√(level m : ℝ) * Ideal.absNorm A) with hx₁
  have hx₁0 : 0 < x₁ := by positivity
  set x₂ := x / (√(level m : ℝ) * Ideal.absNorm B) with hx₂
  have ht : Λ / n - Real.log x₁ / n = Real.log x₂ / n := by
    rw [← sub_div]
    congr 1
    have hl : (0 : ℝ) < level m := by exact_mod_cast level_pos m hm
    have hA' : (Ideal.absNorm A : ℝ) ≠ 0 := fun e => hκA.ne' (by rw [e, mul_zero])
    have hB' : (Ideal.absNorm B : ℝ) ≠ 0 := fun e => hκB.ne' (by rw [e, mul_zero])
    have hs : √(level m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hl).ne'
    rw [hΛ, hx₁, hx₂, Real.log_div (by positivity) hκA.ne', Real.log_div hx.ne' hκB.ne',
      Real.log_mul hs hA', Real.log_mul hs hB', Real.log_mul (mul_ne_zero hl.ne' hA') hB',
      Real.log_mul hl.ne' hA', one_div, Real.log_inv, Real.log_sqrt hl.le]
    ring
  have hE : Real.exp (-∑ w : InfinitePlace K, (w.mult : ℝ) * (unitLog K v w + Real.log x₁ / n)) /
      (√|(NumberField.discr K : ℝ)| * Ideal.absNorm A * Ideal.absNorm m) = x / √(Ideal.absNorm m : ℝ) := by
    simp only [mul_add, Finset.sum_add_distrib, sum_mult_mul_unitLog, ← Finset.sum_mul, hmult, zero_add]
    rw [mul_div_cancel₀ _ hn0, Real.exp_neg, Real.exp_log hx₁0, hx₁, level_cast_real, Real.sqrt_mul (abs_nonneg _)]
    have hm' : (0 : ℝ) < Ideal.absNorm m := by
      exact_mod_cast absNorm_pos_of_ne_bot hm
    have hd : 0 < √|(NumberField.discr K : ℝ)| := Real.sqrt_pos.mpr (abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero K))
    have hA' : (Ideal.absNorm A : ℝ) ≠ 0 := fun e => hκA.ne' (by rw [e, mul_zero])
    have := Real.sqrt_pos.mpr hm'
    field_simp
    rw [Real.sq_sqrt hm'.le]
  have hH4 := tsum_gaussianKernel_eq T.k (fun w => unitLog K v w + Real.log x₁ / n)
  have hfe := heckeTheta_transformation m T ψ hm hψ hp β c h A B δ hδ hA hB hAB (fun w => unitLog K v w + Real.log x₁ / n)
    hH4 (fun k u J x₀ => summable_gaussianKernel k u J x₀)
  have harg : (fun w => -(unitLog K v w + Real.log x₁ / n) + Real.log (w (β / δ))) =
      fun w => unitLog K (v0 - v) w + Real.log x₂ / n := by
    funext w
    rw [unitLog_sub, hv0, ← ht]
    simp only [placeLog]
    ring
  have htw : archTwist T (unitLog K v) = archTwist T (placeLog (β / δ)) * archTwist T.neg (unitLog K (v0 - v)) := by
    rw [archTwist_neg, ← archTwist_add]
    rw [show unitLog K v = fun w => (placeLog (β / δ) w + -unitLog K (v0 - v) w) + -(Λ / n) by
      funext w; rw [unitLog_sub, hv0]; ring]
    rw [archTwist_add, archTwist_const T hT, mul_one]
  have hphase : conj ((⟨T.k, 0⟩ : InfinityType K).eval (β / δ)) * archTwist T (placeLog (β / δ)) = conj (T.eval (β / δ)) := by
    rw [← eval_mul_archTwist_placeLog, map_mul, mul_assoc, conj_archTwist, ← archTwist_add]
    simp [archTwist_zero]
  rw [thetaIntegrand, thetaIntegrand, hfe, harg, hE, htw, heckeRootNumber]
  have key := finitePart_mul_conj_eval_div m T ψ β hβ A c B δ hδ hAB
  set Θ := heckeTheta m T.neg (conjChar ψ) B (fun w => unitLog K (v0 - v) w + Real.log x₂ / n)
  calc _ = (-I) ^ (∑ w : InfinitePlace K, T.degree w) * ((x / √(Ideal.absNorm m : ℝ) : ℝ) : ℂ) * heckeGaussSum m T ψ β *
        (finitePart m T.eval ψ δ * (conj ((⟨T.k, 0⟩ : InfinityType K).eval (β / δ)) * archTwist T (placeLog (β / δ)))) *
        (Θ * archTwist T.neg (unitLog K (v0 - v))) := by ring
    _ = _ := by rw [hphase, key]; push_cast; ring

theorem setIntegral_thetaIntegrand_sub (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥)
    (hψ : IsHeckeCharacter m T.eval ψ) (hT : T.IsNormalized) (B : Ideal (𝓞 K)) (t : ℝ) (v0 : Fin (Units.rank K) → ℝ) :
    ∫ v in Set.Icc (0 : Fin (Units.rank K) → ℝ) 1, thetaIntegrand m T ψ B t (v0 - v) =
      ∫ v in Set.Icc (0 : Fin (Units.rank K) → ℝ) 1, thetaIntegrand m T ψ B t v :=
  setIntegral_cube_comp_sub_left (F := thetaIntegrand m T ψ B t) (fun i v => heckeTheta_unitLog_periodic m T ψ hm hψ hT B t i v) v0

theorem thetaSum_one_div (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥)
    (hψ : IsHeckeCharacter m T.eval ψ) (hT : T.IsNormalized) (hp : IsConductor m T.eval ψ) (β : K) (c : Ideal (𝓞 K))
    (h : IsGaussSumData m β c) (rep : ClassGroup (𝓞 K) → Ideal (𝓞 K)) (hrep : IsClassRepresentatives m rep) (x : ℝ) (hx : 0 < x) :
    thetaSum m T ψ rep (1 / x) = heckeRootNumber m T ψ β c * x * thetaSum m T.neg (conjChar ψ) rep x := by
  have hc0 : c ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr h.1
  let γ := ClassGroup.mk0 ⟨c, hc0⟩
  let σ : ClassGroup (𝓞 K) ≃ ClassGroup (𝓞 K) := (Equiv.mulRight γ).trans (Equiv.inv _)
  have hψ' := isHeckeCharacter_conjChar hψ
  unfold thetaSum
  rw [Finset.mul_sum]
  refine Finset.sum_equiv σ (by simp) fun e _ => ?_
  obtain ⟨hA, hA1, hA2⟩ := hrep e
  obtain ⟨hB, hB1, hB2⟩ := hrep (σ e)
  have hA0 := hrep.ne_bot e
  have hB0 := hrep.ne_bot (σ e)
  set A := rep e
  set B := rep (σ e)
  have hprod : ClassGroup.mk0 (⟨A, hA1⟩ * ⟨c, hc0⟩ * ⟨B, hB1⟩) = 1 := by
    rw [map_mul, map_mul, hA2, hB2]
    simp [σ, γ]
  have hpr : (A * c * B).IsPrincipal :=
    (ClassGroup.mk0_eq_one_iff (mul_mem (mul_mem hA1 hc0) hB1)).mp hprod
  obtain ⟨δ, hδ⟩ := hpr.principal
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    have hne : A * c * B ≠ ⊥ := mul_ne_zero (mul_ne_zero hA0 h.1) hB0
    simp [hne] at hδ
  obtain ⟨v0, hv⟩ := thetaIntegrand_one_div m T ψ hm hψ hT hp β c h A B δ hδ0 hA0 hB0 hA hB hδ x hx
  simp only [thetaAverage_eq, unitCube]
  rw [setIntegral_congr_fun measurableSet_Icc fun v _ => hv v, integral_const_mul,
    setIntegral_thetaIntegrand_sub m T.neg (conjChar ψ) hm hψ' hT.neg B _ v0]
  have hψA : ψ A ≠ 0 := hψ.apply_ne_zero hm T.isMulOffZero_eval A hA0 hA
  have hψB : (conjChar ψ B)⁻¹ = ψ B := by
    show (conj (ψ B))⁻¹ = ψ B
    rw [Complex.inv_def, Complex.normSq_conj, Complex.normSq_eq_norm_sq, norm_apply_eq_one_of_isCoprime m T ψ hm hψ B hB0 hB]
    simp
  rw [hψB]
  field_simp

end HeckeLFunction
