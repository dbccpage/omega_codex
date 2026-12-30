import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.HomotopyOperators
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Finset Matrix Topology MeasureTheory
open scoped ContDiff ComplexConjugate

variable {n : ℕ} {x : Point n} (e : Bool) {b c : ℂ} {W : Forms n}

theorem dualP_apply (i) (x : Point n) : dualP i x = (len x.2.1 : ℂ)⁻¹ ^ 2 * conj (x.2.1 i) := by simp [dualP]

theorem sum_dualP_mul_eq_one (h : x.2.1 ≠ 0) : ∑ i, dualP i x * x.2.1 i = 1 := by
  have : (len x.2.1 : ℂ) ≠ 0 := by exact_mod_cast (len_pos h).ne'
  simp only [dualP_apply, mul_assoc, ← mul_sum, ← len_sq]; field_simp

theorem βC_of {s : Fin n → ℂ} (hx : x ∈ dom n) (h : x.2.2 = s ᵥ* .of x.1) (i) : βC i x = s i := by
  rw [βC_apply, h, vecMul_vecMul, Newton.mul_inv hx, vecMul_one]

def wedgeDy : FormOperator n := wedgeOp e (Sum.elim βC fun k => ∑ i, invEntryCoef k i * pC i)

def iY : FormOperator n := contractOp e (Sum.elim 0 (timesG dualP))

def discardDyTerms : FormOperator n := iY true * iY false * wedgeDy false * wedgeDy true

def invDetCoef : Coef n := .of (fun x => (detAt x)⁻¹) fun _ hx => contDiff_detAt.contDiffAt.inv hx.2

@[simp] theorem invDetCoef_apply : invDetCoef x = (detAt x)⁻¹ := rfl

theorem dyWedgeOperator_eq : (dyWedgeOperator e : FormOperator n) = mul (detCoef.bar e) * wedgeDy e :=
  FormOperator.ext fun W x _ => by simp [dyWedgeOperator, wedgeDy, wedgeOp_apply, smul_sum, mul_smul]

theorem wedgeDy_mul (h : Coef n) (W : Forms n) : wedgeDy e (mul h W) = mul h (wedgeDy e W) :=
  Forms.ext fun x _ => by simp [wedgeDy, wedgeOp_apply, smul_sum, smul_comm (h x)]

theorem dY_mem_ideal (W : Forms n) : wedgeDy e W ∈ ideal n b c := Submodule.subset_span ⟨_, mul (invDetCoef.bar e) W, .dy e,
  Forms.ext fun x hx => by simp [dyWedgeOperator_eq, wedgeDy_mul, hx.2]⟩

theorem ac_dY_iY (e') : ac (wedgeDy e) (iY e' : FormOperator n) = if e' = e then 1 else 0 := by
  rw [wedgeDy, iY, ac_wedgeOp_contractOp, mul_congr (k := 1), map_one]
  intro x hx
  have : ∑ k, (∑ i, (Matrix.of x.1)⁻¹ k i * x.2.1 i) * ∑ j, dualP j x * x.1 j k = 1 := by
    change ((Matrix.of x.1)⁻¹ *ᵥ x.2.1) ⬝ᵥ ((dualP · x) ᵥ* .of x.1) = 1
    rw [dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec, Newton.mul_inv hx, one_mulVec]
    exact sum_dualP_mul_eq_one hx.1
  simpa [timesG] using congrArg (tw e) this

theorem sub_discardDyTerms (W : Forms n) : W - discardDyTerms W ∈ ideal n b c := by
  have a (e e') (W : Forms n) : iY e' (wedgeDy e W) = (if e' = e then 1 else 0 : FormOperator n) W - wedgeDy e (iY e' W) := by
    rw [← ac_dY_iY]; simp [ac]
  have : W - discardDyTerms W = wedgeDy true (iY true W) - wedgeDy false (iY true (iY false (wedgeDy true W))) := by
    simp only [discardDyTerms, Module.End.mul_apply, a false, map_sub, ite_true, Module.End.one_apply, a true true]
    simp; abel
  exact this ▸ sub_mem (dY_mem_ideal _ _) (dY_mem_ideal _ _)

theorem dY_eq_zero (h : W x = 0) : wedgeDy e W x = 0 := by simp [wedgeDy, wedgeOp_apply, h]
theorem iY_eq_zero_of_eq_zero (h : W x = 0) : iY e W x = 0 := by simp [iY, contractOp_apply, h]

def value (x : Point n) : Forms n →ₗ[ℂ] ExteriorFockSpace (Idx n) where
  toFun W := wedgeDy false (wedgeDy true W) x
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem value_apply (x) (W : Forms n) : value x W = wedgeDy false (wedgeDy true W) x := rfl
theorem value_zero (h : W x = 0) : value x W = 0 := dY_eq_zero _ (dY_eq_zero _ h)

theorem value_of_mem (h : W ∈ ideal n (detAt x) 0) (y : yAt x = 0) : value x W = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (value x))).2 ?_ h
  rintro _ ⟨_, V, e | e | e, rfl⟩
  · exact value_zero (by simp)
  · exact value_zero (by simp [y])
  have s (e) (V : Forms n) : wedgeDy e (wedgeDy e V) = 0 := LinearMap.congr_fun (wedgeOp_sq e _) V
  have a (V : Forms n) : wedgeDy true (wedgeDy false V) = -wedgeDy false (wedgeDy true V) :=
    eq_neg_of_add_eq_zero_left (LinearMap.congr_fun (ac_wedgeOp true false _ _) V)
  cases e <;> simp [value_apply, dyWedgeOperator_eq, wedgeDy_mul, s, a]

def drop (x : Point n) : Point n := (x.1, x.2.1, fun k => x.2.2 k - yAt x * timesG dualP k x)

theorem drop_α (hx : x ∈ dom n) : (drop x).2.2 = (fun i => βC i x - yAt x * dualP i x) ᵥ* .of x.1 := by
  ext k; simp [drop, timesG, vecMul, dotProduct, sub_mul, sum_βC_mul hx, mul_assoc, mul_sum]

theorem βC_drop (hx : x ∈ dom n) (i) : βC i (drop x) = βC i x - yAt x * dualP i x := βC_of (x := drop x) hx (drop_α hx) i

theorem drop_dot (hx : x ∈ dom n) : ∑ i, (βC i x - yAt x * dualP i x) * x.2.1 i = 0 := by
  simp [sub_mul, mul_assoc, ← mul_sum, sum_dualP_mul_eq_one hx.1, ← yAt_eq]

theorem yAt_drop (hx : x ∈ dom n) : yAt (drop x) = 0 := by
  rw [yAt_eq]; simp only [βC_drop hx]; exact drop_dot hx

theorem drop_eq (y : yAt x = 0) : drop x = x := by simp [drop, y]
theorem smooth_yAt : Smooth (yAt (n := n)) := yC.smooth.congr (by simp)

theorem smooth_drop : Smooth (drop (n := n)) := fun x hx => contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
  (contDiffAt_pi.2 fun k => .sub (by fun_prop) ((smooth_yAt x hx).mul ((timesG dualP k).smooth x hx))))

variable [NeZero n]

theorem smooth_interval {F : Point n × ℂ → ExteriorFockSpace (Idx n)} (f : ∀ z : Point n × ℂ, z.1 ∈ dom n → ContDiffAt ℝ ∞ F z) :
    Smooth fun x => ∫ t in (0 : ℝ)..1, F (x, t) := by
  let k : Kernel n ℝ := ⟨volume, (Set.Ioc 0 1).indicator 1, fun t _ => t, inferInstance,
    continuous_const.integrableOn_Ioc.integrable_indicator measurableSet_Ioc, by fun_prop, 1, fun t h => by
      have m := Set.mem_of_indicator_ne_zero h
      simpa [abs_of_pos m.1] using m.2⟩
  refine Smooth.congr (fun x hx => k.contDiffAt_integral (F := fun z => F (z.1, z.2 (.inl 0))) isOpen_dom
    (fun z hz => ContDiffAt.comp (g := F) z (f _ hz) (by fun_prop)) hx) fun x _ => ?_
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
  congr 1; funext t
  by_cases h : t ∈ Set.Ioc (0 : ℝ) 1 <;> simp only [k, Set.indicator, h] <;> simp

theorem mem_of_vanishes (b0 : b ≠ 0) (h : ∀ x ∈ dom n, detAt x = b → yAt x = 0 → W x = 0) : W ∈ ideal n b 0 := by
  have p := norm_pos_iff.2 b0
  let ψ : ContDiffBump b := ⟨‖b‖ / 4, ‖b‖ / 2, by linarith, by linarith⟩
  have sψ : ContDiff ℝ ∞ fun x : Point n => ψ (detAt x) := ψ.contDiff.comp contDiff_detAt
  let V (x : Point n) := ψ (detAt x) • W x
  have sV {x : Point n} (hx : x.2.1 ≠ 0) : ContDiffAt ℝ ∞ V x := by
    by_cases d : detAt x = 0
    · have : ψ =ᶠ[𝓝 (detAt x)] 0 := notMem_tsupport_iff_eventuallyEq.1 (by rw [ψ.tsupport_eq, d]; simpa [ψ] using b0)
      exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq
        ((contDiff_detAt.continuous.continuousAt.eventually this).mono fun y z => by simp [V, z])
    · exact sψ.contDiffAt.smul (W.smooth x ⟨hx, d⟩)
  let u (a : Bool) (x : Point n) : Point n := (detAt x)⁻¹ •
    cond a (0, 0, fun k => timesG dualP k x) (fun i k => (pC i * timesG dualP k) x, 0, 0)
  let q (a : Bool) : Coef n := cond a (detCoef * yC - algebraMap ℂ _ 0) (detCoef - algebraMap ℂ _ b)
  have su (a) : Smooth (u a) := fun x hx => (invDetCoef.smooth x hx).smul (by
    cases a
    · exact (contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun k => Coef.smooth _ x hx).prodMk contDiffAt_const
    · exact contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_pi.2 fun k => Coef.smooth _ x hx)))
  let δ (x : Point n) := ∑ a, q a x • u a x
  have sδ : Smooth δ := fun x hx => .sum fun a _ => ((q a).smooth x hx).smul (su a x hx)
  have δp {x : Point n} (hx : x ∈ dom n) (t : ℂ) : (x + (t - 1) • δ x).2.1 ≠ 0 := by simpa [δ, u] using hx.1
  have z {x} (hx : x ∈ dom n) : W (x - δ x) = 0 := by
    have d0 := hx.2
    have g : Matrix.of (x - δ x).1 = (1 + vecMulVec ((b / detAt x - 1) • x.2.1) (dualP · x)) * .of x.1 := by
      rw [add_mul, one_mul, vecMulVec_mul]; ext i k
      simp [δ, u, q, vecMulVec_apply, timesG, vecMul, dotProduct]; field_simp; ring
    have d : detAt (x - δ x) = b := by
      rw [detAt, g, det_mul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, dotProduct,
        sum_dualP_mul_eq_one hx.1, ← detAt]
      simp [d0]
    have p : (x - δ x).2.1 = x.2.1 := by simp [δ, u]
    have m : x - δ x ∈ dom n := ⟨p ▸ hx.1, d ▸ b0⟩
    refine h _ m d ?_
    rw [yAt_eq, p, ← drop_dot hx]
    refine sum_congr rfl fun i _ => congrArg (· * _) (βC_of (s := fun i => βC i x - yAt x * dualP i x) m ?_ i)
    rw [g, ← vecMul_vecMul, vecMul_add, vecMul_vecMulVec, dotProduct_smul, dotProduct, drop_dot hx, smul_zero, zero_smul,
      add_zero, vecMul_one, ← drop_α hx]
    ext k; simp [δ, u, q, drop]; field_simp
  let F (a : Bool × Bool) (z : Point n × ℂ) := wirtingerDeriv a.2 V (z.1 + (z.2 - 1) • δ z.1) (u a.1 z.1)
  have sF (a) (z : Point n × ℂ) (hz : z.1 ∈ dom n) : ContDiffAt ℝ ∞ (F a) z := by
    have d : ContDiffAt ℝ ∞ (fun z : Point n × ℂ => fderiv ℝ V (z.1 + (z.2 - 1) • δ z.1)) z :=
      ContDiffAt.comp (g := fderiv ℝ V) z ((sV (δp hz _)).fderiv_right (by simp))
        (contDiffAt_fst.add ((contDiffAt_snd.sub contDiffAt_const).smul ((sδ _ hz).comp z contDiffAt_fst)))
    have v := (su a.1 _ hz).comp z contDiffAt_fst
    exact ((d.clm_apply v).sub ((d.clm_apply (v.const_smul Complex.I)).const_smul (tw a.2 Complex.I))).const_smul (2⁻¹ : ℂ)
  let r : Coef n := .of (fun x => ((1 - ψ (detAt x) : ℝ) : ℂ) * (detAt x - b)⁻¹) fun x _ => by
    by_cases d : detAt x = b
    · have : ψ =ᶠ[𝓝 (detAt x)] 1 := by rw [d]; exact ψ.eventuallyEq_one
      exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq
        ((contDiff_detAt.continuous.continuousAt.eventually this).mono fun y z => by simp [z])
    · exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub sψ)).contDiffAt.mul
        ((contDiff_detAt.sub contDiff_const).contDiffAt.inv (sub_ne_zero.2 d))
  have : W = mul ((q false).bar false) (mul r W) +
      ∑ a : Bool × Bool, mul ((q a.1).bar a.2) (.of _ (smooth_interval (sF a))) := Forms.ext fun x hx => by
    have c (a) : Continuous fun t : ℝ => F a (x, t) := continuous_iff_continuousAt.2 fun t =>
      ContinuousAt.comp (g := F a) (f := fun t : ℝ => (x, (t : ℂ))) (sF a (x, t) hx).continuousAt (by fun_prop)
    replace c (a) : Continuous fun t : ℝ => tw a.2 (q a.1 x) • F a (x, t) := (c a).const_smul (tw a.2 (q a.1 x))
    have d (t : ℝ) : HasDerivAt (fun t : ℝ => V (x + (t - 1 : ℂ) • δ x)) (∑ a : Bool × Bool, tw a.2 (q a.1 x) • F a (x, t)) t := by
      have := ((sV (δp hx t)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => x + (t - 1 : ℂ) • δ x) t
        ((((hasDerivAt_id t).ofReal_comp.sub_const 1).smul_const (δ x)).const_add x)
      refine this.congr_deriv ?_
      simp only [Complex.ofReal_one, one_smul, Fintype.sum_prod_type, F]
      rw [map_sum]
      exact sum_congr rfl fun a _ => by rw [fderiv_eq_wirtinger_add, Fintype.sum_bool, ← wirtinger_smul_right, ← wirtinger_smul_right, add_comm]
    have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => d t)
      ((continuous_finsetSum univ fun a _ => c a).intervalIntegrable _ _)
    rw [intervalIntegral.integral_finsetSum fun a _ => (c a).intervalIntegrable _ _] at i
    simp only [intervalIntegral.integral_smul] at i
    simp only [Forms.add_apply, Forms.sum_apply, Newton.mul_apply, Coef.bar_apply, Forms.of_apply hx, i, smul_smul]
    have : tw false (q false x) * r x = (1 - ψ (detAt x) : ℝ) := by
      by_cases d : detAt x = b
      · simp [r, d, ψ.one_of_mem_closedBall (Metric.mem_closedBall_self ψ.rIn_pos.le)]
      · have := sub_ne_zero.2 d; simp [q, r]; field_simp
    rw [this, Complex.coe_smul]
    simp [V, ← sub_eq_add_neg, z hx, sub_smul]
  rw [this]
  refine add_mem (Submodule.subset_span ⟨_, _, .det _, rfl⟩) (sum_mem fun a _ => Submodule.subset_span ⟨_, _, ?_, rfl⟩)
  obtain ⟨_ | _, e⟩ := a; exacts [.det e, .y e]

theorem mem_ideal (b0 : b ≠ 0) (h : ∀ x ∈ dom n, detAt x = b → yAt x = 0 → value x W = 0) : W ∈ ideal n b 0 := by
  simpa using add_mem (sub_discardDyTerms W) (mem_of_vanishes (W := discardDyTerms W) b0 fun x hx d y => iY_eq_zero_of_eq_zero _ (iY_eq_zero_of_eq_zero _ (h x hx d y)))

end FormsAsCovers.Infinity.Thom
