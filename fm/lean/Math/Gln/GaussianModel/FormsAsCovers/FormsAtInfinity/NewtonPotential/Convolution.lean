import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.FlatTranslations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open MeasureTheory Topology Metric
open scoped ContDiff

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω]

structure Kernel (n : ℕ) (Ω : Type) [MeasurableSpace Ω] where
  μ : Measure Ω
  φ : Ω → ℂ
  pos : Ω → Flat n
  finite : SFinite μ
  integrable : Integrable φ μ
  measurable : Measurable pos
  bounded : ∃ r, ∀ a, φ a ≠ 0 → ‖pos a‖ ≤ r

namespace Kernel

variable (k : Kernel n Ω) {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma norm_smul_le {c : ℂ} {u : E} {C : ℝ} (h : c ≠ 0 → ‖u‖ ≤ C) : ‖c • u‖ ≤ ‖c‖ * C := by
  by_cases z : c = 0
  · simp [z]
  · rw [norm_smul]; gcongr; exact h z

lemma integrable_smul {F : Flat n → E} (f : Continuous F) :
    Integrable (fun a => k.φ a • F (k.pos a)) k.μ := by
  obtain ⟨r, b⟩ := k.bounded
  obtain ⟨C, c⟩ := (isCompact_closedBall (0 : Flat n) r).exists_bound_of_continuousOn f.continuousOn
  exact (k.integrable.norm.mul_const C).mono'
    (k.integrable.1.smul (f.comp_aestronglyMeasurable k.measurable.aestronglyMeasurable))
    (.of_forall fun a => norm_smul_le fun z => c _ (by simpa using b a z))

variable {U : Set X} {F : X × Flat n → E}

lemma deriv_integral (o : IsOpen U) (f : ∀ z : X × Flat n, z.1 ∈ U → ContDiffAt ℝ ∞ F z) {x} (hx : x ∈ U) :
    DifferentiableAt ℝ (fun y => ∫ a, k.φ a • F (y, k.pos a) ∂k.μ) x ∧ ∀ u,
      fderiv ℝ (fun y => ∫ a, k.φ a • F (y, k.pos a) ∂k.μ) x u =
        ∫ a, k.φ a • fderiv ℝ F (x, k.pos a) (u, 0) ∂k.μ := by
  let G z : X →L[ℝ] E := (fderiv ℝ F z).comp (.inl ℝ X (Flat n))
  have g (z : X × Flat n) (h : z.1 ∈ U) : ContinuousAt G z :=
    ((f z h).fderiv_right (m := ∞) (by simp)).continuousAt.clm_comp continuousAt_const
  have i {y} (h : y ∈ U) := k.integrable_smul (F := fun v => F (y, v))
    (continuous_iff_continuousAt.2 fun v => (f (y, v) h).continuousAt.comp (by fun_prop))
  have j := k.integrable_smul (F := fun v => G (x, v))
    (continuous_iff_continuousAt.2 fun v => (g (x, v) hx).comp (by fun_prop))
  obtain ⟨r, b⟩ := k.bounded
  obtain ⟨K, m, s, c⟩ := local_compact_nhds (o.mem_nhds hx)
  obtain ⟨C, c⟩ := (c.prod (isCompact_closedBall (0 : Flat n) r)).exists_bound_of_continuousOn
    fun z h => (g z (s h.1)).continuousWithinAt
  have d := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := k.μ)
    (F := fun y a => k.φ a • F (y, k.pos a)) (F' := fun y a => k.φ a • G (y, k.pos a))
    (bound := fun a => ‖k.φ a‖ * C) m (Filter.eventually_of_mem (o.mem_nhds hx) fun y h => (i h).1) (i hx) j.1
    (.of_forall fun a y h => norm_smul_le fun z => c _ ⟨h, by simpa using b a z⟩)
    (k.integrable.norm.mul_const C) (.of_forall fun a y h =>
      (((f (y, k.pos a) (s h)).differentiableAt (by simp)).hasFDerivAt.comp y
        (hasFDerivAt_prodMk_left y _)).const_smul (k.φ a))
  exact ⟨d.differentiableAt, fun u => by rw [d.fderiv, ContinuousLinearMap.integral_apply j]; rfl⟩

lemma contDiffAt_integral (o : IsOpen U) (f : ∀ z : X × Flat n, z.1 ∈ U → ContDiffAt ℝ ∞ F z) {x} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (fun y => ∫ a, k.φ a • F (y, k.pos a) ∂k.μ) x := by
  refine ContDiffOn.contDiffAt (contDiffOn_infty.2 fun m => ?_) (o.mem_nhds hx)
  induction m generalizing F with
  | zero => exact contDiffOn_zero.2 fun y h => (k.deriv_integral o f h).1.continuousAt.continuousWithinAt
  | succ m i =>
    rw [Nat.cast_succ]
    refine contDiffOn_succ_of_fderiv_apply (fun y h => (k.deriv_integral o f h).1.differentiableWithinAt)
      (by simp) fun u => (i (F := fun z => fderiv ℝ F z (u, 0)) fun z h =>
        ((f z h).fderiv_right (by simp)).clm_apply contDiffAt_const).congr fun y h => ?_
    rw [fderivWithin_of_isOpen o h, (k.deriv_integral o f h).2]

end Kernel

def diffOps (n : ℕ) : Subalgebra ℂ (FormOperator n) :=
  Algebra.adjoin ℂ {B | (∃ h, B = mul h) ∨ (∃ A, B = cliff A) ∨ ∃ e X, B = wd e X}

lemma mul_mem_diffOps (h : Coef n) : mul h ∈ diffOps n := Algebra.subset_adjoin (.inl ⟨h, rfl⟩)
lemma cliff_mem_diffOps (A) : cliff A ∈ diffOps n := Algebra.subset_adjoin (.inr (.inl ⟨A, rfl⟩))
lemma wd_mem_diffOps (e X) : wd e X ∈ diffOps n := Algebra.subset_adjoin (.inr (.inr ⟨e, X, rfl⟩))

lemma ops_le : ops n ≤ diffOps n := Algebra.adjoin_le fun B b => by
  cases b with
  | base | beta => exact mul_mem_diffOps _
  | der => exact wd_mem_diffOps _ _
  | wedge | contract => exact sum_mem fun _ _ => mul_mem (mul_mem_diffOps _) (cliff_mem_diffOps _)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def SmoothFam (V : P → Forms n) : Prop :=
  ∀ z : Point n × P, z.1 ∈ dom n → ContDiffAt ℝ ∞ (fun z : Point n × P => V z.2 z.1) z

namespace SmoothFam

variable {V : P → Forms n} {B : FormOperator n} {x : Point n}

lemma contDiff (s : SmoothFam V) (hx : x ∈ dom n) : ContDiff ℝ ∞ fun t => V t x :=
  contDiff_iff_contDiffAt.2 fun t => ContDiffAt.comp (g := fun z : Point n × P => V z.2 z.1)
    (f := fun t => (x, t)) t (s _ hx) (by fun_prop)

lemma fderiv_eq (s : SmoothFam V) (hx : x ∈ dom n) (t u) :
    fderiv ℝ (V t) x u = fderiv ℝ (fun z : Point n × P => V z.2 z.1) (x, t) (u, 0) :=
  congr($((((s (x, t) hx).differentiableAt (by simp)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)).fderiv) u)

lemma op (s : SmoothFam V) (b : B ∈ diffOps n) : SmoothFam fun t => B (V t) := by
  induction b using Algebra.adjoin_induction generalizing V with
  | algebraMap c => exact fun z h => (s z h).const_smul c
  | add A B _ _ a b => exact fun z h => (a s z h).add (b s z h)
  | mul A B _ _ a b => exact a (b s)
  | mem B b =>
    intro z h
    obtain ⟨c, rfl⟩ | ⟨A, rfl⟩ | ⟨e, X, rfl⟩ := b
    · exact ((c.smooth _ h).comp z contDiffAt_fst).smul (s z h)
    · exact (A.restrictScalars ℝ).contDiff.contDiffAt.comp z (s z h)
    have d := (s z h).fderiv_right (m := ∞) (by simp)
    have x : ContDiffAt ℝ ∞ (fun z : Point n × P => X z.1) z := (X.smooth _ h).comp z contDiffAt_fst
    refine (((d.clm_apply (x.prodMk (contDiffAt_const (c := (0 : P))))).sub
      ((d.clm_apply ((x.const_smul Complex.I).prodMk (contDiffAt_const (c := (0 : P))))).const_smul
        (tw e Complex.I))).const_smul (2⁻¹ : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_dom.preimage continuous_fst).mem_nhds h] with y (hy : y.1 ∈ dom n)
    simp only [wd_apply hy, wirtingerDeriv, s.fderiv_eq hy]

lemma op_integral {V : Flat n → Forms n} (s : SmoothFam V) (b : B ∈ diffOps n) (k : Kernel n Ω) {W : Forms n}
    (w : ∀ x ∈ dom n, W x = ∫ a, k.φ a • V (k.pos a) x ∂k.μ) :
    ∀ x ∈ dom n, B W x = ∫ a, k.φ a • B (V (k.pos a)) x ∂k.μ := by
  have i {V : Flat n → Forms n} (s : SmoothFam V) {x} (hx : x ∈ dom n) :=
    k.integrable_smul (s.contDiff hx).continuous
  induction b using Algebra.adjoin_induction generalizing V W with
  | algebraMap c => intro x hx; simp [w x hx, ← integral_smul, smul_comm c]
  | add A B p q a b =>
    intro x hx
    simp [a s w x hx, b s w x hx, integral_add (i (s.op p) hx) (i (s.op q) hx)]
  | mul A B _ q a b => exact a (s.op q) (b s w)
  | mem B b =>
    intro x hx
    obtain ⟨c, rfl⟩ | ⟨A, rfl⟩ | ⟨e, X, rfl⟩ := b
    · simp [w x hx, ← integral_smul, smul_comm (c x)]
    · simp [w x hx, ← A.integral_comp_comm (i s hx)]
    have j (u : Point n) := k.integrable_smul
      (F := fun v => fderiv ℝ (fun z : Point n × Flat n => V z.2 z.1) (x, v) (u, 0))
      (continuous_iff_continuousAt.2 fun v => (((s (x, v) hx).fderiv_right (m := ∞) (by simp)).continuousAt.comp
        (by fun_prop)).clm_apply continuousAt_const)
    simp only [wd_apply hx]
    rw [wirtinger_congr_dom w hx]
    simp only [wirtingerDeriv, (k.deriv_integral isOpen_dom s hx).2, s.fderiv_eq hx]
    rw [← integral_smul, ← integral_sub (j _) (by exact (j _).smul (tw e Complex.I)), ← integral_smul]
    congr 1; ext1 a; module

end SmoothFam

lemma smoothFam_move (W : Forms n) (R : ℝ) : SmoothFam fun v : Flat n => move (R • v) W := fun z h => by
  simp only [move_apply]
  exact (W.smooth _ ((shift_mem _ _).2 h)).comp z (ContDiffAt.comp (g := fun z : Point n × Flat n => shift z.2 z.1)
    (f := fun z : Point n × Flat n => (z.1, R • z.2)) z (contDiffAt_shift h) (by fun_prop))

def conv (k : Kernel n Ω) (R : ℝ) : FormOperator n :=
  .of (fun W x => ∫ a, k.φ a • move (R • k.pos a) W x ∂k.μ)
    (fun W _ hx => k.contDiffAt_integral isOpen_dom (smoothFam_move W R) hx)
    (fun W V x hx => by
      simp only [map_add, Forms.add_apply, smul_add]
      exact integral_add (k.integrable_smul ((smoothFam_move W R).contDiff hx).continuous)
        (k.integrable_smul ((smoothFam_move V R).contDiff hx).continuous))
    fun c W x _ => by simp [← integral_smul, smul_comm c]

variable (k : Kernel n Ω) (R : ℝ) {x : Point n}

lemma conv_apply (W : Forms n) (hx : x ∈ dom n) :
    conv k R W x = ∫ a, k.φ a • W (shift (R • k.pos a) x) ∂k.μ := by
  simp [conv, FormOperator.of_apply hx]

lemma conv_integrable (W : Forms n) (hx : x ∈ dom n) :
    Integrable (fun a => k.φ a • W (shift (R • k.pos a) x)) k.μ := by
  simpa using k.integrable_smul ((smoothFam_move W R).contDiff hx).continuous

lemma op_conv {B : FormOperator n} (b : B ∈ diffOps n) (W : Forms n) (hx : x ∈ dom n) :
    B (conv k R W) x = ∫ a, k.φ a • (B * move (R • k.pos a)) W x ∂k.μ :=
  (smoothFam_move W R).op_integral b k (fun _ h => FormOperator.of_apply h) x hx

lemma commute_conv {B : FormOperator n} (b : B ∈ diffOps n) (c : ∀ v, Commute B (move v)) : Commute B (conv k R) :=
  FormOperator.ext fun W x hx => by
    rw [Module.End.mul_apply, op_conv k R b W hx, Module.End.mul_apply, conv_apply k R _ hx]
    simp only [(c _).eq]; simp

end FormsAsCovers.Infinity.Newton
