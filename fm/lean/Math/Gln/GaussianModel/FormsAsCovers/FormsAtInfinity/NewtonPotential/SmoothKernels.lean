import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.Isometry

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open MeasureTheory Topology Metric
open scoped ContDiff

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω]

attribute [-simp] Fintype.sum_sum_type

structure Bump (n : ℕ) where
  toFun : Flat n → ℂ
  smooth : ContDiff ℝ ∞ toFun
  compact : HasCompactSupport toFun

instance : CoeFun (Bump n) fun _ => Flat n → ℂ := ⟨Bump.toFun⟩

namespace Bump

variable (φ : Bump n)

lemma bounded : ∃ r, ∀ v, φ v ≠ 0 → ‖v‖ ≤ r :=
  φ.compact.isCompact.isBounded.exists_norm_le.imp fun _ h v z => h v (subset_tsupport _ z)

def kernel : Kernel n (Flat n) :=
  ⟨volume, φ, id, inferInstance, φ.smooth.continuous.integrable_of_hasCompactSupport φ.compact, measurable_id, φ.bounded⟩

def fderivBump (u : Flat n) : Bump n :=
  ⟨fun v => fderiv ℝ φ v u, (φ.smooth.fderiv_right (by simp)).clm_apply contDiff_const, φ.compact.fderiv_apply ℝ u⟩

def der (e : Bool) (u : Flat n) : Bump n :=
  ⟨fun v => wirtingerDeriv e φ v u, contDiff_const.mul ((φ.fderivBump u).smooth.sub (contDiff_const.mul (φ.fderivBump _).smooth)),
    ((φ.fderivBump u).compact.sub (φ.fderivBump (Complex.I • u)).compact.mul_left).mul_left⟩

lemma integrable {F : Flat n → ExteriorFockSpace (Idx n)} (f : Continuous F) : Integrable fun v => φ v • F v :=
  φ.kernel.integrable_smul f

lemma parts {F : Flat n → ExteriorFockSpace (Idx n)} (f : ContDiff ℝ ∞ F) (e u) :
    ∫ v, φ v • wirtingerDeriv e F v u = -∫ v, φ.der e u v • F v := by
  have a (u) := φ.integrable ((f.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := u))).continuous
  have b (u) := (φ.fderivBump u).integrable f.continuous
  have k (u) : ∫ v, φ v • fderiv ℝ F v u = -∫ v, φ.fderivBump u v • F v :=
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (b u) (a u) (φ.integrable f.continuous)
      (fun v _ => φ.smooth.differentiable (by simp) v) fun v _ => f.differentiable (by simp) v
  have l {G H : Flat n → ExteriorFockSpace (Idx n)} (g : Integrable G) (h : Integrable H) (c d : ℂ) :
      ∫ v, c • (G v - d • H v) = c • ((∫ v, G v) - d • ∫ v, H v) := by
    rw [integral_smul, integral_sub g (by exact h.smul d), integral_smul]
  calc _ = ∫ v, (2⁻¹ : ℂ) • (φ v • fderiv ℝ F v u - tw e Complex.I • φ v • fderiv ℝ F v (Complex.I • u)) := by
        congr 1; ext1 v; unfold wirtingerDeriv; module
    _ = -∫ v, (2⁻¹ : ℂ) • (φ.fderivBump u v • F v - tw e Complex.I • φ.fderivBump (Complex.I • u) v • F v) := by
        rw [l (a _) (a _), l (b _) (b _), k, k]; module
    _ = _ := by congr 2; ext1 v; simp only [der, fderivBump, wirtingerDeriv, smul_eq_mul]; module

end Bump

def mollify (φ : Bump n) (R : ℝ) : FormOperator n := conv φ.kernel R

variable {x : Point n}

lemma mollify_apply (φ : Bump n) (R) (W : Forms n) (hx : x ∈ dom n) :
    mollify φ R W x = ∫ v, φ v • W (shift (R • v) x) := conv_apply _ R W hx

lemma contDiff_along (W : Forms n) (R : ℝ) (hx : x ∈ dom n) : ContDiff ℝ ∞ fun v => W (shift (R • v) x) := by
  simpa using (smoothFam_move W R).contDiff hx

theorem mollify_mul_flatDeriv (φ : Bump n) (R : ℝ) (e u) : (R : ℂ) • (mollify φ R * flatDeriv e u) = -mollify (φ.der e u) R :=
  FormOperator.ext fun W x hx => by
    simp only [LinearMap.smul_apply, Module.End.mul_apply, Forms.smul_apply, LinearMap.neg_apply,
      Forms.neg_apply, mollify_apply _ _ _ hx]
    rw [← φ.parts (contDiff_along W R hx), ← integral_smul]
    congr 1; ext1 v
    have s := (shift_mem (R • v) x).2 hx
    rw [smul_comm, flatDeriv, wd_apply s, ← tw_ofReal e R, ← wirtinger_smul_right]
    refine congrArg _ (wirtinger_eq_of_eq_on_line (W.smooth.diff s) ((contDiff_along W R hx).differentiable (by simp) v) (fun t => ?_) e)
    rw [flatVectorField_shift]
    simp only [shift_eq, ← Complex.coe_smul, flatVectorField_add, flatVectorField_smul]; congr 1; module

lemma Kernel.swap (k : Kernel n Ω) {H : Flat n × Flat n → ExteriorFockSpace (Idx n)} (h : Continuous H)
    (z : ∀ r, ∃ s, ∀ w u, ‖w‖ ≤ r → H (w, u) ≠ 0 → ‖u‖ ≤ s) :
    ∫ a, k.φ a • (∫ u, H (k.pos a, u)) ∂k.μ = ∫ u, ∫ a, k.φ a • H (k.pos a, u) ∂k.μ := by
  have := k.finite
  obtain ⟨r, b⟩ := k.bounded; obtain ⟨s, z⟩ := z r
  obtain ⟨C, c⟩ := ((isCompact_closedBall (0 : Flat n) r).prod
    (isCompact_closedBall (0 : Flat n) s)).exists_bound_of_continuousOn h.continuousOn
  have i : Integrable ((closedBall (0 : Flat n) s).indicator fun _ => C) :=
    (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const measure_closedBall_lt_top.ne)
  simp only [← integral_smul]
  refine integral_integral_swap ((k.integrable.norm.mul_prod i).mono' (k.integrable.1.comp_fst.smul
    (h.comp_aestronglyMeasurable (k.measurable.prodMap measurable_id).aestronglyMeasurable))
    (.of_forall fun a => Kernel.norm_smul_le fun p => ?_))
  by_cases m : a.2 ∈ closedBall 0 s
  · rw [Set.indicator_of_mem m]; exact c _ ⟨by simpa using b _ p, m⟩
  · rw [Set.indicator_of_notMem m, norm_le_zero_iff]; by_contra q; exact m (by simpa using z _ _ (b _ p) q)

lemma compact_of_bounded {φ : Flat n → ℂ} (r : ℝ) (h : ∀ v, r < ‖v‖ → φ v = 0) : HasCompactSupport φ :=
  .intro (isCompact_closedBall 0 r) fun v m => h v (by simpa using m)

theorem conv_mollify (k : Kernel n Ω) (φ : Bump n) : ∃ ψ : Bump n, ∀ R,
    conv k R * mollify φ R = mollify ψ R ∧ mollify φ R * conv k R = mollify ψ R := by
  obtain ⟨r, b⟩ := k.bounded; obtain ⟨s, c⟩ := φ.bounded
  have p := φ.smooth
  have t {r w u} (a : ‖w‖ ≤ r) (z : φ (u - w) ≠ 0) : ‖u‖ ≤ r + s := by linarith [c _ z, norm_sub_norm_le u w]
  refine ⟨⟨fun u => ∫ a, k.φ a • φ (u - k.pos a) ∂k.μ, contDiff_iff_contDiffAt.2 fun u =>
    k.contDiffAt_integral (F := fun z : Flat n × Flat n => φ (z.1 - z.2)) isOpen_univ
      (fun _ _ => (p.comp (by fun_prop)).contDiffAt) trivial,
    compact_of_bounded (r + s) fun u h => integral_eq_zero_of_ae (.of_forall fun a => ?_)⟩, fun R => ?_⟩
  · by_contra z
    exact h.not_ge (t (b a (left_ne_zero_of_mul z)) (right_ne_zero_of_mul z))
  have q := p.continuous
  suffices h : _ ∧ mollify φ R * conv k R = conv k R * mollify φ R from ⟨h.1, h.2.trans h.1⟩
  constructor <;> refine FormOperator.ext fun W x hx => ?_ <;> have f := (contDiff_along W R hx).continuous <;>
    simp only [Module.End.mul_apply, conv_apply _ _ _ hx, mollify_apply _ _ _ hx, shift_shift, ← smul_add,
      conv_apply _ _ _ ((shift_mem _ x).2 hx), mollify_apply _ _ _ ((shift_mem _ x).2 hx)]
  · convert k.swap (H := fun z => φ (z.2 - z.1) • W (shift (R • z.2) x))
      ((q.comp (by fun_prop)).smul (f.comp continuous_snd))
      fun r => ⟨r + s, fun w u a z => t a (left_ne_zero_of_smul z)⟩ using 3 with a u
    · symm; rw [← integral_add_left_eq_self _ (k.pos a)]; simp only [add_sub_cancel_left]
    · simp only [← integral_smul_const, smul_assoc]
  · symm
    convert k.swap (H := fun z => φ z.2 • W (shift (R • (z.1 + z.2)) x))
      ((q.comp continuous_snd).smul (f.comp continuous_add))
      fun r => ⟨s, fun w u _ z => c _ (left_ne_zero_of_smul z)⟩ using 3 with u
    simp only [← integral_smul, smul_comm (φ u), add_comm u]

theorem mollify_dilate (φ : Bump n) {c : ℝ} (h : c ≠ 0) : ∃ ψ : Bump n, ∀ R, mollify φ (c * R) = mollify ψ R := by
  refine ⟨⟨fun v => (|(c ^ Module.finrank ℝ (Flat n))⁻¹| : ℝ) * φ (c⁻¹ • v),
    contDiff_const.mul (φ.smooth.comp (by fun_prop)), (φ.compact.comp_smul (inv_ne_zero h)).mul_left⟩,
    fun R => FormOperator.ext fun W x hx => ?_⟩
  simp only [mollify_apply _ _ _ hx, mul_smul, Complex.coe_smul, integral_smul]
  rw [← Measure.integral_comp_smul]; simp only [inv_smul_smul₀ h, smul_comm c R]

def Kernel.IsRound (k : Kernel n Ω) : Prop := ∀ u : Flat n, (∀ a, ‖u a‖ = 1) →
  ∀ F : Flat n → ExteriorFockSpace (Idx n), Continuous F → ∫ a, k.φ a • F (u * k.pos a) ∂k.μ = ∫ a, k.φ a • F (k.pos a) ∂k.μ

lemma Bump.isRound (φ : Bump n) (h : ℝ → ℂ) (e : ∀ v, φ v = h (∑ a, ‖v a‖ ^ 2)) : φ.kernel.IsRound := by
  intro u o F _
  let r (a) := rotation ⟨u a, by simpa [Submonoid.unitSphere] using o a⟩
  have m : MeasurePreserving (MeasurableEquiv.piCongrRight fun a => (r a).toHomeomorph.toMeasurableEquiv) :=
    volume_preserving_pi fun a => (r a).measurePreserving
  refine Eq.trans (integral_congr_ae (.of_forall fun v => ?_)) (m.integral_comp' fun v => φ v • F v)
  show φ v • F (u * v) = φ (u * v) • F (u * v)
  simp [e, o]

lemma exists_radial (n) : ∃ φ ψ : Bump n, φ.kernel.IsRound ∧ ψ.kernel.IsRound ∧ ∫ v, φ v = 1 ∧
    ∀ e a v, ψ.der (!e) (Pi.single a 1) v = -(tw e (v a) * φ v) := by
  have s : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have d := s.differentiable (by simp)
  obtain ⟨c, m, k⟩ := exists_deriv_eq_slope expNegInvGlue one_pos d.continuous.continuousOn d.differentiableOn
  have p : 0 < deriv expNegInvGlue c := by simpa [k] using expNegInvGlue.pos_of_pos one_pos
  let q (v : Flat n) : ℝ := c - ∑ a, ‖v a‖ ^ 2
  have sq : ContDiff ℝ ∞ q := contDiff_const.sub (ContDiff.sum fun a _ => (contDiff_apply ℝ ℂ a).norm_sq ℝ)
  have neg (v : Flat n) (h : 1 < ‖v‖) : q v < 0 := by
    obtain ⟨a, h⟩ : ∃ a, 1 < ‖v a‖ := by simpa [pi_norm_le_iff_of_nonneg, -Sum.exists, -Sum.forall] using h.not_ge
    have := Finset.single_le_sum (f := fun a => ‖v a‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ a)
    simp only [q]; nlinarith [m.2]
  have z {t} (h : t < 0) : deriv expNegInvGlue t = 0 := IsLocalMin.deriv_eq_zero (.of_forall fun y => by
    simpa [expNegInvGlue.zero_of_nonpos h.le] using expNegInvGlue.nonneg y)
  have s' : ContDiff ℝ ∞ fun v => deriv expNegInvGlue (q v) := (contDiff_infty_iff_deriv.1 s).2.comp sq
  have pos : 0 < ∫ v, deriv expNegInvGlue (q v) :=
    s'.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
      (.intro (isCompact_closedBall 0 1) fun v m => z (neg v (by simpa using m)))
      (fun _ => expNegInvGlue.monotone.deriv_nonneg) (by simpa [q] using p.ne')
  set I := ∫ v, deriv expNegInvGlue (q v) with hI
  refine ⟨⟨fun v => (I : ℂ)⁻¹ * (deriv expNegInvGlue (q v) : ℝ), contDiff_const.mul (Complex.ofRealCLM.contDiff.comp s'),
      compact_of_bounded 1 fun v h => by simp [z (neg v h)]⟩,
    ⟨fun v => (I : ℂ)⁻¹ * (expNegInvGlue (q v) : ℝ), contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (s.comp sq)),
      compact_of_bounded 1 fun v h => by simp [expNegInvGlue.zero_of_nonpos (neg v h).le]⟩,
    Bump.isRound _ (fun t => (I : ℂ)⁻¹ * (deriv expNegInvGlue (c - t) : ℝ)) fun _ => rfl,
    Bump.isRound _ (fun t => (I : ℂ)⁻¹ * (expNegInvGlue (c - t) : ℝ)) fun _ => rfl, ?_, fun e a v => ?_⟩
  · simp only [integral_const_mul, integral_complex_ofReal, ← hI]; exact inv_mul_cancel₀ (by simpa using pos.ne')
  have h : HasFDerivAt q _ v := (HasFDerivAt.fun_sum fun a _ => (hasFDerivAt_apply (𝕜 := ℝ) a v).norm_sq).const_sub c
  have k : fderiv ℝ (fun v => (I : ℂ)⁻¹ * (expNegInvGlue (q v) : ℝ)) v = _ :=
    ((Complex.ofRealCLM.hasFDerivAt.comp v ((d _).hasDerivAt.comp_hasFDerivAt v h)).const_mul _).fderiv
  have u (t : ℂ) : ∑ b, 2 * inner ℝ (v b) ((t • Pi.single a 1 : Flat n) b) = 2 * inner ℝ (v a) t := by
    rw [Fintype.sum_eq_single a fun b h => by simp [h]]; simp
  have w (t : ℂ) : fderiv ℝ (fun v => (I : ℂ)⁻¹ * (expNegInvGlue (q v) : ℝ)) v (t • Pi.single a 1) =
      (I : ℂ)⁻¹ * (deriv expNegInvGlue (q v) * -(2 * inner ℝ (v a) t) : ℝ) := by
    rw [k, ← u]; simp [-Complex.inner]
  have o := w 1; rw [one_smul] at o
  simp only [Bump.der, wirtingerDeriv, w, o]
  conv_rhs => rw [← Complex.re_add_im (v a)]
  cases e <;> simp [-Complex.re_add_im] <;> ring

def lap : FormOperator n := ∑ a : Period n, flatDeriv false (Pi.single a 1) * flatDeriv true (Pi.single a 1)

theorem exists_green (n) : ∃ (G : Kernel n (ℝ × Flat n)) (φ : Bump n), G.IsRound ∧ φ.kernel.IsRound ∧
    ∫ v, φ v = 1 ∧ ∀ R : ℝ, (R : ℂ) ^ 2 • (conv G R * lap) = mollify φ R - 1 := by
  obtain ⟨φ, ψ, r', r, one, k⟩ := exists_radial n
  have i : Integrable ((Set.Ioc 0 1).indicator fun t : ℝ => (2 * t : ℂ)) :=
    (integrable_indicator_iff measurableSet_Ioc).2 (Continuous.integrableOn_Ioc (by fun_prop))
  let G : Kernel n (ℝ × Flat n) := ⟨.prod volume volume, _, fun z => z.1 • z.2, inferInstance,
    i.mul_prod (g := ψ) ψ.kernel.integrable, by fun_prop, ψ.bounded.imp fun s b z h => by
      have m := Set.mem_of_indicator_ne_zero (left_ne_zero_of_mul h)
      rw [norm_smul, Real.norm_of_nonneg m.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) m.2).trans (b _ (right_ne_zero_of_mul h))⟩
  have g {F : Flat n → ExteriorFockSpace (Idx n)} (f : Continuous F) :
      ∫ a, G.φ a • F (G.pos a) ∂G.μ = ∫ t in (0 : ℝ)..1, (2 * t : ℂ) • ∫ v, ψ v • F (t • v) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
    refine (integral_prod _ (G.integrable_smul f)).trans ?_
    simp only [G, Set.indicator_smul_apply_left, ← integral_smul, mul_smul (Set.indicator _ _ _)]
    congr 1; ext1 t; by_cases m : t ∈ Set.Ioc (0 : ℝ) 1 <;> simp only [Set.indicator_of_mem, Set.indicator_of_notMem, m, not_false_eq_true, zero_smul, integral_zero]
  refine ⟨G, φ, fun u o F f => ?_, r', one, fun R => FormOperator.ext fun W x hx => ?_⟩
  · rw [g f, g (F := fun v => F (u * v)) (by fun_prop)]
    congr 1; ext1 t; simp only [mul_smul_comm]
    exact congrArg _ (r u o (fun v => F (t • v)) (by fun_prop))
  have d (t : ℝ) : HasDerivAt (fun t => mollify φ t W x) ((2 * t : ℂ) • mollify ψ t (lap W) x) t := by
    have s : ContDiff ℝ ∞ fun z : ℝ × Flat n => W (shift (z.1 • z.2) x) := by
      simpa [Function.comp_def] using (contDiff_along W 1 hx).comp (contDiff_smul (𝕜 := ℝ) (𝕜' := ℝ))
    obtain ⟨d, e⟩ := φ.kernel.deriv_integral isOpen_univ (fun _ _ => s.contDiffAt) (x := t) trivial
    have a (v : Flat n) : φ v • fderiv ℝ (fun z : ℝ × Flat n => W (shift (z.1 • z.2) x)) (t, v) (1, 0) =
        -∑ a : Period n × Bool, ψ.der (!a.2) (Pi.single a.1 1) v • flatDeriv a.2 (Pi.single a.1 1) W (shift (t • v) x) := by
      have m := (shift_mem (t • v) x).2 hx
      have l : fderiv ℝ (fun z : ℝ × Flat n => W (shift (z.1 • z.2) x)) (t, v) (1, 0) =
          fderiv ℝ W (shift (t • v) x) (flatVectorField v x) := by
        rw [← (s.differentiable (by simp) _).lineDeriv_eq_fderiv, ← (W.smooth.diff m).lineDeriv_eq_fderiv]
        refine congrArg (deriv · 0) (funext fun c => ?_)
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, smul_eq_mul, mul_one]
        simp only [shift_eq, ← Complex.coe_smul, flatVectorField_smul]; congr 1; push_cast; module
      rw [l, fderiv_eq_wirtinger_add, flatVectorField_eq_sum]
      simp only [wirtinger_sum_right, wirtinger_smul_right, Fintype.sum_prod_type, k, flatDeriv, wd_apply m, flatVectorField_shift,
        Fintype.sum_bool, ← Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by module
    have b (e u) (V : Forms n) : mollify (ψ.der e u) t V x = -((t : ℂ) • mollify ψ t (flatDeriv e u V) x) :=
      (neg_eq_iff_eq_neg.2 congr($(mollify_mul_flatDeriv ψ t e u) V x)).symm
    convert d.hasFDerivAt.hasDerivAt using 1
    · exact funext fun t => mollify_apply φ t W hx
    refine Eq.trans ?_ ((e 1).trans (integral_congr_ae (μ := volume) (.of_forall a))).symm
    rw [integral_neg, integral_finsetSum _ fun a _ => Bump.integrable _ (contDiff_along _ t hx).continuous]
    have c (u : Flat n) : flatDeriv true u (flatDeriv false u W) = flatDeriv false u (flatDeriv true u W) :=
      congr($(flatDeriv_commute u u true false) W)
    simp only [← mollify_apply _ _ _ hx, b, Fintype.sum_prod_type, Fintype.sum_bool, Bool.not_true, Bool.not_false, c,
      lap, LinearMap.sum_apply, map_sum, Forms.sum_apply, Finset.smul_sum, ← Finset.sum_neg_distrib, Module.End.mul_apply]
    exact Finset.sum_congr rfl fun a _ => by module
  have c : Continuous fun t => mollify ψ t (lap W) x := by
    simp only [mollify_apply _ _ _ hx]
    have s : ContDiff ℝ ∞ fun z : ℝ × Flat n => lap W (shift (z.1 • z.2) x) := by
      simpa [Function.comp_def] using (contDiff_along (lap W) 1 hx).comp (contDiff_smul (𝕜 := ℝ) (𝕜' := ℝ))
    exact continuous_iff_continuousAt.2 fun t =>
      (ψ.kernel.contDiffAt_integral isOpen_univ (fun _ _ => s.contDiffAt) (x := t) trivial).continuousAt
  have f := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := R * 0) (b := R * 1) (fun t _ => d t)
    (Continuous.intervalIntegrable ((continuous_const.mul Complex.continuous_ofReal).smul c) _ _)
  rw [← intervalIntegral.smul_integral_comp_mul_left] at f
  simp only [LinearMap.smul_apply, Module.End.mul_apply, Forms.smul_apply, conv_apply _ _ _ hx]
  rw [g (contDiff_along (lap W) R hx).continuous]
  convert f using 1
  · simp only [← intervalIntegral.integral_smul, mollify_apply _ _ _ hx, mul_smul R]
    congr 1; ext1 t; rw [← Complex.coe_smul R]; push_cast; module
  · simp [mollify_apply φ 0 W hx, integral_smul_const, one]

end FormsAsCovers.Infinity.Newton
