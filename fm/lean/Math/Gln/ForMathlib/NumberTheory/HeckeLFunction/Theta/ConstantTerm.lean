import Gln.ForMathlib.NumberTheory.HeckeCharacter.Trivial
import Gln.ForMathlib.NumberTheory.HeckeLFunction.Theta.Defs
import Gln.ForMathlib.NumberTheory.NumberField.ClassRepresentatives

noncomputable section
namespace HeckeLFunction
open NumberField Complex MeasureTheory AlgebraicNumberTheory HeckeCharacter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def unitAngle (T : InfinityType K) (i : Fin (Units.rank K)) : ℝ :=
  ∑ w : InfinitePlace K, (w.mult : ℝ) * T.t w * Real.log (w ((Units.fundSystem K i : 𝓞 K) : K))

theorem sum_mul_unitLog_eq_sum_unitAngle (T : InfinityType K) (v : Fin (Units.rank K) → ℝ) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * T.t w * unitLog K v w = ∑ i, v i * unitAngle T i := by
  simp only [unitLog, unitAngle, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
  ring

theorem archTwist_unitLog (T : InfinityType K) (v : Fin (Units.rank K) → ℝ) :
    archTwist T (unitLog K v) = ∏ i, cexp (-(I * unitAngle T i) * v i) := by
  rw [archTwist, sum_mul_unitLog_eq_sum_unitAngle, ofReal_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  push_cast
  ring

theorem integral_archTwist_unitLog (T : InfinityType K) :
    ∫ v in unitCube K, archTwist T (unitLog K v) = ∏ i, ∫ x in Set.Icc (0 : ℝ) 1, cexp (-(I * unitAngle T i) * x) := by
  simp only [archTwist_unitLog]
  have : unitCube K = Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := (Set.pi_univ_Icc _ _).symm
  rw [this, volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (fun i (x : ℝ) => cexp (-(I * unitAngle T i) * x))

theorem integral_cexp_eq_zero_of_cexp_eq_one (θ : ℝ) (h : cexp (I * θ) = 1) (h0 : θ ≠ 0) :
    ∫ x in Set.Icc (0 : ℝ) 1, cexp (-(I * θ) * x) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_exp_mul_complex (by simp [h0])]
  simp [exp_neg, h]

theorem t_eq_zero_of_unitAngle_eq_zero (T : InfinityType K) (hT : T.IsNormalized) (h : ∀ i, unitAngle T i = 0) : T.t = 0 := by
  obtain ⟨v, hv, -⟩ := existsUnique_unitLog_eq T.t hT
  have e := sum_mul_unitLog_eq_sum_unitAngle T v
  rw [hv] at e
  simp only [h, mul_zero, Finset.sum_const_zero] at e
  funext w
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => ?_).1 e w (Finset.mem_univ w)
  · simpa [InfinitePlace.mult_coe_ne_zero] using h2
  · rw [mul_assoc]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)

theorem cexp_unitAngle_eq_one (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hψ : IsHeckeCharacter ⊤ T.eval ψ)
    (hk : ∀ w, T.degree w = 0) (i : Fin (Units.rank K)) : cexp (I * unitAngle T i) = 1 := by
  have hne : ((Units.fundSystem K i : 𝓞 K)) ≠ 0 := Units.ne_zero _
  rw [unitAngle, ← InfinityType.eval_eq_exp_of_degree_eq_zero T hk _ (RingOfIntegers.coe_ne_zero_iff.2 hne),
    ← hψ.principal _ hne Submodule.mem_top, Ideal.span_singleton_eq_top.2 (Units.isUnit _),
    ← Ideal.one_eq_top, map_one]

theorem thetaConstantTerm_of_isTrivialChar (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥) (hψ : IsHeckeCharacter m T.eval ψ) (hT : T.IsNormalized) (rep : ClassGroup (𝓞 K) → Ideal (𝓞 K)) (hrep : IsClassRepresentatives m rep) (h : IsTrivialChar ψ) : thetaConstantTerm m T ψ rep = Fintype.card (ClassGroup (𝓞 K)) ∧ m = ⊤ ∧ T.t = 0 ∧ ∀ w, T.degree w = 0 := by
  obtain ⟨rfl, ht, hk⟩ := IsTrivialChar.modulus_eq_top_and_t_and_degree_eq_zero m T ψ hm hψ h
  refine ⟨?_, rfl, ht, hk⟩
  have hk0 : ∀ w, (⟨T.k, 0⟩ : InfinityType K).degree w = 0 := hk
  have h1 : ∀ c, ψ (rep c) = 1 := fun c => by
    obtain ⟨-, hmem, -⟩ := hrep c
    exact h _ (nonZeroDivisors.ne_zero hmem)
  simp [thetaConstantTerm, finitePart, h1, gaussianKernel_zero_zero, hk0, archTwist, ht, unitCube, Real.volume_Icc_pi, MeasureTheory.measureReal_def]

theorem thetaConstantTerm_eq_zero (m : Ideal (𝓞 K)) (T : InfinityType K) (ψ : Ideal (𝓞 K) →*₀ ℂ) (hm : m ≠ ⊥) (hψ : IsHeckeCharacter m T.eval ψ) (hT : T.IsNormalized) (rep : ClassGroup (𝓞 K) → Ideal (𝓞 K)) (hrep : IsClassRepresentatives m rep) (h : ¬ IsTrivialChar ψ) : thetaConstantTerm m T ψ rep = 0 := by
  rw [thetaConstantTerm, ← Finset.sum_mul]
  by_cases hm1 : m = ⊤
  swap
  · simp [finitePart, hm1]
  subst hm1
  by_cases hk : ∀ w, T.degree w = 0
  swap
  · obtain ⟨w, hw⟩ := not_forall.1 hk
    have : gaussianKernel T.k 0 (0 : K) = 0 := by
      rw [gaussianKernel_zero_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ w) (zero_pow hw)
    simp [this]
  by_cases hθ : ∀ i, unitAngle T i = 0
  · rw [hrep.sum_inv_apply_eq_zero (apply_span_eq_one_of_t_and_degree_eq_zero T ψ hψ
      (t_eq_zero_of_unitAngle_eq_zero T hT hθ) hk) h, zero_mul]
  · obtain ⟨i, hi⟩ := not_forall.1 hθ
    rw [integral_archTwist_unitLog, Finset.prod_eq_zero (Finset.mem_univ i)
      (integral_cexp_eq_zero_of_cexp_eq_one _ (cexp_unitAngle_eq_one T ψ hψ hk i) hi)]
    simp

end HeckeLFunction
