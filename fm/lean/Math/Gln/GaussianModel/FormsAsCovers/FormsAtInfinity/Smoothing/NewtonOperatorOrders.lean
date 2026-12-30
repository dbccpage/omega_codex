import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.DifferentialOrders

noncomputable section

namespace FormsAsCovers.Infinity.Tail

open Newton Finset MeasureTheory
open scoped ContDiff

variable {n : ℕ} {x : Point n} {c d k : ℤ} {A B : FormOperator n} {Ω : Type} [MeasurableSpace Ω]

def along (v : Flat n) : FormOperator n := flatDeriv false v + flatDeriv true v

lemma hasDerivAt_shift (W : Forms n) (m : x ∈ dom n) (v) (t : ℝ) :
    HasDerivAt (fun t : ℝ => W (shift (t • v) x)) (along v W (shift (t • v) x)) t := by
  have o := (shift_mem (t • v) x).2 m
  have e (t : ℝ) : shift (t • v) x = x + t • flatVectorField v x := by simp only [shift_eq, ← Complex.coe_smul, flatVectorField_smul]
  have : HasDerivAt (fun t : ℝ => shift (t • v) x) (flatVectorField v x) t := by
    simpa only [e, one_smul] using ((hasDerivAt_id' t).smul_const (flatVectorField v x)).const_add x
  refine (HasFDerivAt.comp_hasDerivAt (l := W) t (W.smooth.diff o).hasFDerivAt this).congr_deriv ?_
  simp [fderiv_eq_wirtinger_add, along, flatDeriv, wd_apply o]

lemma hasDerivAt_conj (b : B ∈ ops n) (W : Forms n) (m : x ∈ dom n) (v) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (move (t • -v) * B * move (t • v) : FormOperator n) W x)
      ((move (t • -v) * (B * along v - along v * B) * move (t • v) : FormOperator n) W x) t := by
  have zero (W : Forms n) {x} (m : x ∈ dom n) :
      HasDerivAt (fun t : ℝ => B (move (t • v) W) (shift (t • -v) x)) ((B * along v - along v * B) W x) 0 := by
    let κ : Kernel n ℝ := ⟨volume, (Set.Ioc 0 1).indicator fun _ => 1, (· • v), inferInstance,
      (integrable_indicator_iff measurableSet_Ioc).2 continuous_const.integrableOn_Ioc, by fun_prop, ‖v‖, fun s h => by
        have m := Set.mem_of_indicator_ne_zero h
        rw [norm_smul, Real.norm_of_nonneg m.1.le]; exact mul_le_of_le_one_left (norm_nonneg _) m.2⟩
    have e (t : ℝ) : move (t • v) W = W + (t : ℂ) • conv κ t (along v W) := Forms.ext fun x m => by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => hasDerivAt_shift W m v s)
        ((continuous_iff_continuousAt.2 fun s => (hasDerivAt_shift _ m v s).continuousAt).intervalIntegrable _ _)
      have s := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun s => along v W (shift (s • v) x)) t
      rw [mul_zero, mul_one, this, intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc] at s
      rw [Forms.add_apply, Forms.smul_apply, conv_apply _ _ _ m]; simp only [κ, smul_smul, Complex.coe_smul]
      simp only [Set.indicator_apply, ite_smul, one_smul, zero_smul] at s ⊢
      rw [s]; simp
    have f : ContDiff ℝ ∞ fun z : ℝ × Flat n => B (move (z.1 • z.2) (along v W)) (shift (z.1 • -v) x) := contDiff_iff_contDiffAt.2 fun z => by
      have := ((smoothFam_move (along v W) 1).op (ops_le b) (shift (z.1 • -v) x, z.1 • z.2) ((shift_mem ..).2 m)).comp z
        (f := fun z : ℝ × Flat n => (shift (z.1 • -v) x, z.1 • z.2)) (by simp only [shift_eq, ← Complex.coe_smul _ (-v), flatVectorField_smul]; simp only [Complex.coe_smul]; fun_prop)
      simpa only [Function.comp_def, one_smul] using this
    have h := (hasDerivAt_shift (B W) m (-v) 0).fun_add ((hasDerivAt_id' (0 : ℝ)).fun_smul
      (κ.deriv_integral isOpen_univ (fun _ _ => f.contDiffAt) (x := (0 : ℝ)) trivial).1.hasDerivAt)
    convert h using 1
    · ext1 t; simp only [e, map_add, map_smul, Forms.add_apply, Forms.smul_apply, op_conv _ _ (ops_le b) _ ((shift_mem ..).2 m)]; rfl
    have one : ∫ a, κ.φ a ∂κ.μ = 1 := by simp [κ]
    have neg : flatVectorField (-v) x = -flatVectorField v x := by simpa using flatVectorField_smul v x (-1)
    simp only [zero_smul, integral_smul_const, one]
    simp [along, flatDeriv, wd_apply m, neg, wirtinger_neg_right]; abel
  have := zero (move (t • v) W) ((shift_mem (t • -v) x).2 m)
  rw [← sub_self t] at this
  have h := this.comp_sub_const t t
  simp only [← Module.End.mul_apply (move ((_ - t) • v)), move_move, shift_shift, ← add_smul, sub_add_cancel, add_sub_cancel] at h
  simpa only [Module.End.mul_apply, move_apply] using h

inductive Pol (d : ℤ) : (Flat n → FormOperator n) → Prop
  | mono {j : ℕ} {q : Flat n → ℂ} {B : FormOperator n} : IsMono j q → Deg (d - j) B → Pol d fun v => q v • B
  | zero : Pol d 0
  | add {S T : Flat n → FormOperator n} : Pol d S → Pol d T → Pol d (S + T)

lemma Pol.integrate {T : Flat n → FormOperator n} (p : Pol (d - 1) T) (e a) : ∃ U, Pol d U ∧ U 0 = 0 ∧
    ∀ v W x (t : ℝ), HasDerivAt (fun t : ℝ => U (t • v) W x) (-tw e (v a) • T (t • v) W x) t := by
  induction p with
  | @mono j q B m b =>
    refine ⟨_, .mono (j := j + 1) (q := fun v => -tw e (v a) * q v / (j + 1)) ⟨by have := m.smooth; fun_prop, fun R v => by simp [m.smul]; ring⟩
      b.mono, by simp, fun v W x t => ?_⟩
    convert ((hasDerivAt_pow (j + 1) (t : ℂ)).comp_ofReal.mul_const (-tw e (v a) * q v / (j + 1))).smul_const (B W x) using 1
    · ext1 t; simp only [LinearMap.smul_apply, Forms.smul_apply]; congr 1; simp [m.smul]; ring
    · simp only [LinearMap.smul_apply, Forms.smul_apply, smul_smul]; congr 1
      have := Nat.cast_add_one_ne_zero (R := ℂ) j
      simp [m.smul]; field_simp
  | zero => exact ⟨0, .zero, rfl, fun _ _ _ _ => by simpa using hasDerivAt_const ..⟩
  | add _ _ f g =>
    obtain ⟨_, p, z, f⟩ := f; obtain ⟨_, q, y, g⟩ := g
    exact ⟨_, p.add q, by simp [z, y], fun v W x t => ((f v W x t).add (g v W x t)).congr_deriv (smul_add ..).symm⟩

theorem Deg.taylor (b : Deg d B) : ∃ T, Pol d T ∧ ∀ v, move (-v) * B * move v = T v := by
  induction b.nil generalizing d with
  | zero => exact ⟨0, .zero, by simp⟩
  | @step B _ h =>
  have y (e v) : Deg (-1) (flatDeriv (n := n) e v) := (differentialOrder_flat v).wd e
  choose T p k using fun q : Bool × Period n => h q.1 (Pi.single q.2 1) (d := d - 1) (((y _ _).mul b).sub (b.mul (y _ _)))
  choose U u z f using fun q => (p q).integrate q.1 q.2
  refine ⟨_, (Pol.mono isMono_one b.mono).add (sum_induction U (Pol d) (s := univ) (fun _ _ => .add) .zero fun q _ => u q),
    fun v => FormOperator.ext fun W x m => ?_⟩
  have s : along v = ∑ q : Bool × Period n, tw q.1 (v q.2) • flatDeriv q.1 (Pi.single q.2 1) := FormOperator.ext fun W x m => by
    simp [along, flatDeriv, wd_apply m, flatVectorField_eq_sum v, wirtinger_sum_right, wirtinger_smul_right, Fintype.sum_prod_type, -Fintype.sum_sum_type, add_comm]
  have D (t : ℝ) := ((hasDerivAt_conj b.mem W m v t).fun_sub (HasDerivAt.fun_sum (u := univ) fun q _ => f q v W x t)).congr_deriv (g' := 0) (by
    simp [← k, s, ad, smul_sub, sum_sub_distrib, sum_add_distrib]; abel)
  have := is_const_of_deriv_eq_zero (fun t => (D t).differentiableAt) (fun t => (D t).deriv) 1 0
  simpa [z, sub_eq_iff_eq_add] using this

inductive Soft (d : ℤ) : (ℝ → FormOperator n) → Prop
  | mono (j : ℕ) (φ : Bump n) {B : FormOperator n} : Deg (d - j) B → Soft d fun R => (R : ℂ) ^ j • (mollify φ R * B)
  | zero : Soft d 0
  | add {S T : ℝ → FormOperator n} : Soft d S → Soft d T → Soft d (S + T)

variable {S T U : ℝ → FormOperator n}

lemma Deg.pass (b : Deg d B) (κ : Kernel n Ω) (P : (ℝ → FormOperator n) → Prop) (zero : P 0) (add : ∀ S T, P S → P T → P (S + T))
    (mono : ∀ (j : ℕ) q (m : IsMono j q) A, Deg (d - j) A → P fun R => (R : ℂ) ^ j • (conv (κ.weight m.smooth.continuous) R * A)) :
    P fun R => B * conv κ R := by
  obtain ⟨T, p, e⟩ := b.taylor
  obtain ⟨S, s, k⟩ : ∃ S, P S ∧ ∀ (R : ℝ) W, ∀ x ∈ dom n, Integrable (fun a => κ.φ a • T (R • κ.pos a) W (shift (R • κ.pos a) x)) κ.μ ∧
      S R W x = ∫ a, κ.φ a • T (R • κ.pos a) W (shift (R • κ.pos a) x) ∂κ.μ := by
    clear e
    induction p with
    | @mono j q A m a =>
      refine ⟨_, mono j q m A a, fun R W x h => ?_⟩
      have (a : Ω) (y : Point n) : κ.φ a • (q (R • κ.pos a) • A) W y = (R : ℂ) ^ j • (κ.weight m.smooth.continuous).φ a • A W y := by
        simp only [LinearMap.smul_apply, Forms.smul_apply, m.smul, Kernel.weight]; module
      simp only [this, integral_smul]
      exact ⟨(conv_integrable (κ.weight m.smooth.continuous) R (A W) h).smul ((R : ℂ) ^ j), congrArg ((R : ℂ) ^ j • ·) (conv_apply _ R (A W) h)⟩
    | zero => exact ⟨0, zero, by simp⟩
    | add _ _ f g =>
      obtain ⟨_, p, f⟩ := f; obtain ⟨_, q, g⟩ := g
      refine ⟨_, add _ _ p q, fun R W x h => ?_⟩
      obtain ⟨i, f⟩ := f R W x h; obtain ⟨j, g⟩ := g R W x h
      simp only [Pi.add_apply, LinearMap.add_apply, Forms.add_apply, smul_add, f, g]
      exact ⟨i.add j, (integral_add i j).symm⟩
  convert s with R
  refine FormOperator.ext fun W x h => ?_
  rw [(k R W x h).2]; simpa [← e, shift_shift] using op_conv κ R (ops_le b.mem) W h

def Mild (d : ℤ) (T : ℝ → FormOperator n) : Prop := ∀ c k S, Soft c S → c + d ≤ k → Soft k (T * S) ∧ Soft k (S * T)

lemma Soft.le (s : Soft d S) (h : d ≤ k := by omega) : Soft k S := by
  induction s with
  | mono j φ b => exact .mono j φ b.mono
  | zero => exact .zero
  | add _ _ a b => exact a.add b

namespace Mild

lemma of (h : ∀ c (j : ℕ) φ B, Deg (c - j) B → (Soft (c + d) fun R => (R : ℂ) ^ j • (T R * mollify φ R * B)) ∧
    Soft (c + d) fun R => (R : ℂ) ^ j • (mollify φ R * (B * T R))) : Mild d T := fun c k S s l => by
  induction s with
  | mono j φ b => simpa only [Pi.mul_def, mul_smul_comm, smul_mul_assoc, mul_assoc] using (h c j φ _ b).imp (·.le l) (·.le l)
  | zero => simpa using Soft.zero
  | add _ _ a b => rw [mul_add, add_mul]; exact ⟨a.1.add b.1, a.2.add b.2⟩

lemma add (a : Mild d T) (b : Mild d U) : Mild d (T + U) := fun c k S s l => by
  rw [mul_add, add_mul]; exact ⟨(a c k S s l).1.add (b c k S s l).1, (a c k S s l).2.add (b c k S s l).2⟩

lemma left (a : Mild d T) (s : Soft c S) (h : c + d ≤ k := by omega) : Soft k (T * S) := (a c k S s h).1
lemma right (a : Mild d T) (s : Soft c S) (h : c + d ≤ k := by omega) : Soft k (S * T) := (a c k S s h).2

lemma mul (a : Mild d T) (b : Mild c U) (h : d + c ≤ k := by omega) : Mild k (T * U) := fun i _ _ s _ => by
  rw [mul_assoc, ← mul_assoc _ T]; exact ⟨a.left (b.left (k := i + c) s), b.right (a.right (k := i + d) s)⟩

end Mild

lemma Deg.mild (a : Deg d A) : Mild d fun _ => A := .of fun c j φ B b =>
  ⟨a.pass φ.kernel (fun T => Soft (c + d) fun R => (R : ℂ) ^ j • (T R * B)) (by simp; exact .zero)
    (fun _ _ s t => by simp only [Pi.add_apply, add_mul, smul_add]; exact s.add t) fun i q m A a => by
      convert Soft.mono (d := c + d) (j + i) (φ.weight m.smooth) (a.mul b) using 2
      simp only [smul_mul_assoc, pow_add, mul_smul, mul_assoc]; rfl, .mono j φ (b.mul a)⟩

lemma mild_conv (κ : Kernel n Ω) : Mild 0 (conv κ) := .of fun c j φ B b => by
  refine ⟨?_, b.pass κ (fun T => Soft (c + 0) fun R => (R : ℂ) ^ j • (mollify φ R * T R)) (by simp; exact .zero)
    (fun _ _ s t => by simp only [Pi.add_apply, mul_add, smul_add]; exact s.add t) fun i q m A a => ?_⟩
  · obtain ⟨ψ, e⟩ := conv_mollify κ φ; simp only [e]; exact .mono j ψ b.mono
  · obtain ⟨ψ, e⟩ := conv_mollify (κ.weight m.smooth.continuous) φ
    simp only [mul_smul_comm, smul_smul, ← pow_add, ← mul_assoc, e]; exact .mono _ ψ a.mono

lemma mild_pow (i : ℕ) : Mild i fun R : ℝ => ((R : ℂ) ^ i • 1 : FormOperator n) := .of fun c j φ B b => by
  simpa [smul_smul, pow_add] using Soft.mono (d := c + i) (j + i) φ b.mono

lemma Mild.sub (a : Mild d T) (b : Mild d U) : Mild d (T - U) := by
  convert a.add (Deg.one.neg.mild.mul b) using 1; ext1; simp [sub_eq_add_neg]

lemma Soft.sub (a : Soft d T) (b : Soft d U) : Soft d (T - U) := by
  convert a.add (Deg.one.neg.mild.left b) using 1; ext1; simp [sub_eq_add_neg]

lemma Soft.dilate (s : Soft d S) {r : ℝ} (h : r ≠ 0) : Soft d fun R => S (r * R) := by
  induction s with
  | mono j φ b =>
    obtain ⟨ψ, e⟩ := mollify_dilate φ h
    convert Soft.mono j ψ (b.smul ((r : ℂ) ^ j)) using 2
    simp only [e, mul_smul_comm]; push_cast; module
  | zero => exact .zero
  | add _ _ a b => exact a.add b

lemma Mild.double (t : Mild d T) : Mild d fun R => T (2 * R) := fun c k S s l => by
  simpa [Pi.mul_def] using (t c k _ (s.dilate (r := 2⁻¹) (by simp)) l).imp (·.dilate two_ne_zero) (·.dilate two_ne_zero)

lemma mild_K₀ : Mild 2 (K₀ (n := n)) := by
  convert (mild_pow 2).mul (k := 2) (((deg_gauge (n := n)).1.mild.mul (k := 0) (deg_lefschetz.mild.mul (k := 0) (mild_conv (green n)))).mul (k := 0) deg_gauge.2.mild) using 1
  ext1; simp only [K₀, Pi.mul_apply, smul_mul_assoc, one_mul]

lemma mild_step (i : ℕ) : Mild 0 fun R => (1 - hat (K₀ R) : FormOperator n) ^ i := by
  have p := (deg_d₁ (n := n)).mild; have q := (deg_d₂ (n := n)).mild; have r := mild_K₀ (n := n)
  have : Mild 0 fun R => (1 - hat (K₀ R) : FormOperator n) := Deg.one.mild.sub (((((p.mul (k := -2) q).mul r).sub ((p.mul (k := 1) r).mul q)).add
    ((q.mul (k := 1) r).mul p)).sub ((r.mul (k := 1) q).mul p))
  induction i with
  | zero => exact Deg.one.mild
  | succ i h => exact h.mul this

theorem soft_P : Soft 0 (P (n := n)) := by
  obtain ⟨φ, -, -, e⟩ := Newton.exists_step (n := n)
  have m : Soft 0 (mollify φ) := by simpa using Soft.mono (d := 0) 0 φ Deg.one
  have (i : ℕ) : Soft 0 fun R => (1 - hat (K₀ R)) ^ i - (1 - hat (K₀ R) - mollify φ R) ^ i := by
    induction i with
    | zero => simp only [pow_zero, sub_self]; exact .zero
    | succ i h =>
      convert ((mild_step i).left (k := 0) m).add (((mild_step 1).sub (U := mollify φ) (mild_conv φ.kernel)).right h) using 1
      ext1 R; simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, pow_succ _ i, pow_one]
      generalize (1 - hat (K₀ R) : FormOperator n) = A; generalize (A - mollify φ R) ^ i = B; noncomm_ring
  convert this (2 * n + 1) with R; rw [pow_of_raises (e R), sub_zero]; rfl

theorem soft_S : Soft 2 (Newton.S (n := n)) := by
  have s (j : ℕ) : Mild 0 fun R => ∑ i ∈ range (j + 1), (1 - hat (K₀ R) : FormOperator n) ^ i := by
    induction j with
    | zero => simpa using mild_step 0
    | succ j h => simp only [sum_range_succ _ (j + 1)]; exact h.add (mild_step (j + 1))
  have k : Mild 2 (K (n := n)) := by
    convert mild_K₀.mul (k := 2) (s (2 * n)) using 1; ext1; simp only [Pi.mul_apply, K]
  convert (k.double.right (k := 2) soft_P).sub (k.left (soft_P.dilate two_ne_zero)) using 1
  ext1; simp only [Pi.sub_apply, Pi.mul_apply, Newton.S]

end FormsAsCovers.Infinity.Tail
