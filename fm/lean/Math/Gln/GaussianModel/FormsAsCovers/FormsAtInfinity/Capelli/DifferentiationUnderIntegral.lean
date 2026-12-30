import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.DeterminantCentral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section

namespace FormsAsCovers.Infinity.Capelli

open Newton MeasureTheory Topology Filter Set
open scoped ContDiff

variable {n : ℕ} {Ω : Type} [TopologicalSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  (μ : Measure Ω) [IsFiniteMeasureOnCompacts μ] (pos : C(Ω, GL (Fin n) ℂ)) (c : C(Ω, ℂ))

def mat (g : GL (Fin n) ℂ) : Mat n := Matrix.of.symm g.1

@[fun_prop] lemma continuous_mat : Continuous (mat (n := n)) :=
  Units.continuous_val (M := Matrix (Fin n) (Fin n) ℂ)

lemma det_mat (g : GL (Fin n) ℂ) : (Matrix.of (mat g)).det ≠ 0 := g.det_ne_zero

@[fun_prop] lemma Weights.continuous_on (f : Weights n) : Continuous fun g => f.on g :=
  continuous_iff_continuousAt.2 fun g => (f.smooth (det_mat g)).continuousAt.comp (f := mat) continuous_mat.continuousAt

structure Integrand (H : Mat n × Mat n → ℂ) : Prop where
  smooth (g) : (Matrix.of g).det ≠ 0 → ∀ h, ContDiffAt ℝ ∞ H (g, mat h)
  support (g) : (Matrix.of g).det ≠ 0 → ∃ O, IsOpen O ∧ g ∈ O ∧ ∃ K, IsCompact K ∧
    ∀ᵐ a ∂μ, a ∉ K → ∀ x ∈ O, H (x, mat (pos a)) = 0

namespace Integrand

variable {μ pos} {H : Mat n × Mat n → ℂ} (h : Integrand μ pos H) {g : Mat n}
include h

omit [T2Space Ω] [OpensMeasurableSpace Ω] [IsFiniteMeasureOnCompacts μ] in
lemma slice (d : (Matrix.of g).det ≠ 0) (k) :
    HasFDerivAt (fun x => H (x, mat k)) (fderiv ℝ H (g, mat k) ∘L .inl ℝ _ _) g :=
  ((h.smooth g d k).differentiableAt (by simp)).hasFDerivAt.comp g (hasFDerivAt_prodMk_left g _)

omit [T2Space Ω] [OpensMeasurableSpace Ω] [IsFiniteMeasureOnCompacts μ] in
lemma vanishes {O : Set (Mat n)} (o : IsOpen O) {k} (z : ∀ x ∈ O, H (x, mat k) = 0) (m : g ∈ O)
    (d : (Matrix.of g).det ≠ 0) : fderiv ℝ H (g, mat k) ∘L .inl ℝ (Mat n) (Mat n) = 0 :=
  (h.slice d k).unique ((hasFDerivAt_const 0 g).congr_of_eventuallyEq (eventually_of_mem (o.mem_nhds m) z))

omit [T2Space Ω] [OpensMeasurableSpace Ω] [IsFiniteMeasureOnCompacts μ] in
lemma der (v : Mat n) : Integrand μ pos fun z => fderiv ℝ H z (v, 0) where
  smooth g d k := ((h.smooth g d k).fderiv_right (by simp)).clm_apply contDiffAt_const
  support g d := by
    obtain ⟨O, o, m, K, k, z⟩ := h.support g d
    exact ⟨_, o.inter isOpen_det, ⟨m, d⟩, K, k, z.mono fun a z out x m => congrArg (· v) (h.vanishes o (z out) m.1 m.2)⟩

lemma integrable (d : (Matrix.of g).det ≠ 0) : Integrable (fun a => c a * H (g, mat (pos a))) μ := by
  obtain ⟨O, -, m, K, k, z⟩ := h.support g d
  exact ((c.continuous.mul (continuous_iff_continuousAt.2 fun a => (h.smooth g d _).continuousAt.comp
    (f := fun a => (g, mat (pos a))) (by fun_prop))).continuousOn.integrableOn_compact k).integrable_of_ae_notMem_eq_zero
    (z.mono fun a z out => by simp [z out g m])

lemma deriv (d : (Matrix.of g).det ≠ 0) : DifferentiableAt ℝ (fun x => ∫ a, c a * H (x, mat (pos a)) ∂μ) g ∧
    ∀ v, fderiv ℝ (fun x => ∫ a, c a * H (x, mat (pos a)) ∂μ) g v = ∫ a, c a * fderiv ℝ H (g, mat (pos a)) (v, 0) ∂μ := by
  obtain ⟨O, o, m, K, k, z⟩ := h.support g d
  obtain ⟨V, v, sub, cv⟩ := local_compact_nhds ((o.inter isOpen_det).mem_nhds ⟨m, d⟩)
  let F (z : Mat n × Ω) : Mat n →L[ℝ] ℂ := c z.2 • fderiv ℝ H (z.1, mat (pos z.2)) ∘L .inl ℝ _ _
  have cont (z : Mat n × Ω) (d : (Matrix.of z.1).det ≠ 0) : ContinuousAt F z :=
    ContinuousAt.smul (f := fun z : Mat n × Ω => c z.2) (by fun_prop) (ContinuousAt.clm_comp
      (((h.smooth z.1 d (pos z.2)).fderiv_right (m := 0) (by simp)).continuousAt.comp
        (f := fun z : Mat n × Ω => (z.1, mat (pos z.2))) (by fun_prop)) continuousAt_const)
  obtain ⟨C, b⟩ := (cv.prod k).exists_bound_of_continuousOn fun z m => (cont z (sub m.1).2).continuousWithinAt
  have bd : ∀ᵐ a ∂μ, ∀ x ∈ V, ‖F (x, a)‖ ≤ K.indicator (fun _ => C) a := z.mono fun a z x m => by
    by_cases i : a ∈ K
    · simpa only [indicator_of_mem i] using b (x, a) ⟨m, i⟩
    · rw [indicator_of_notMem i, norm_le_zero_iff]
      ext v
      simp [F, h.vanishes o (z i) (sub m).1 (sub m).2]
  have i : Integrable (K.indicator fun _ => C) μ :=
    (continuous_const.continuousOn.integrableOn_compact k).integrable_indicator k.measurableSet
  have ms : AEStronglyMeasurable (fun a => F (g, a)) μ := Continuous.aestronglyMeasurable
    (continuous_iff_continuousAt.2 fun a => (cont (g, a) d).comp (by fun_prop))
  have := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x a => c a * H (x, mat (pos a)))
    (F' := fun x a => F (x, a)) v (eventually_of_mem v fun x m => (h.integrable c (sub m).2).1) (h.integrable c d) ms bd i
    (.of_forall fun a x m => (h.slice (sub m).2 _).const_mul (c a))
  exact ⟨this.differentiableAt, fun u => by
    rw [this.fderiv, ContinuousLinearMap.integral_apply (i.mono' ms (bd.mono fun a b => b g (mem_of_mem_nhds v)))]; rfl⟩

lemma contDiffOn (r : ℕ) :
    ContDiffOn ℝ r (fun x => ∫ a, c a * H (x, mat (pos a)) ∂μ) {g : Mat n | (Matrix.of g).det ≠ 0} := by
  induction r generalizing H with
  | zero => exact contDiffOn_zero.2 fun g d => (h.deriv c d).1.continuousAt.continuousWithinAt
  | succ r ih =>
    refine contDiffOn_succ_of_fderiv_apply (n := r) (fun g d => (h.deriv c d).1.differentiableWithinAt) (by simp)
      fun v => (ih (h.der v)).congr fun g d => ?_
    rw [fderivWithin_of_isOpen isOpen_det d, (h.deriv c d).2]

end Integrand

def IsMean (f : Weights n) (F : GL (Fin n) ℂ → Weights n) : Prop :=
  (∃ H, Integrand μ pos H ∧ ∀ h g, (Matrix.of g).det ≠ 0 → F h g = H (g, mat h)) ∧
    ∀ g, (Matrix.of g).det ≠ 0 → f g = ∫ a, c a * F (pos a) g ∂μ

variable {μ pos} {f : Weights n} {F : GL (Fin n) ℂ → Weights n}

theorem Integrand.exists_mean {H} (h : Integrand μ pos H) (e : ∀ k g, F k g = H (g, mat k)) :
    ∃ f, IsMean μ pos c f F :=
  ⟨.of _ fun _ d => (contDiffOn_infty.2 (h.contDiffOn c)).contDiffAt (isOpen_det.mem_nhds d), ⟨H, h, fun k g _ => e k g⟩,
    fun g d => by rw [Weights.of_apply d]; simp only [e]⟩

variable {c}

theorem IsMean.map {B} (b : B ∈ envelope n) (h : IsMean μ pos c f F) : IsMean μ pos c (B f) fun k => B (F k) := by
  induction b using Algebra.adjoin_induction generalizing f F with
  | mul _ _ _ _ a b => exact a (b h)
  | algebraMap t =>
    obtain ⟨⟨H, h, e⟩, i⟩ := h
    refine ⟨⟨fun z => t * H z, ⟨fun g d k => contDiffAt_const.mul (h.smooth g d k), fun g d => ?_⟩,
      fun k g d => by simp [e k g d]⟩, fun g d => by simp [i g d, mul_left_comm, integral_const_mul]⟩
    obtain ⟨O, o, m, K, k, z⟩ := h.support g d
    exact ⟨O, o, m, K, k, z.mono fun a z out x m => by simp [z out x m]⟩
  | add _ _ _ _ a b =>
    obtain ⟨⟨H, p, e⟩, i⟩ := a h
    obtain ⟨⟨H', p', e'⟩, i'⟩ := b h
    refine ⟨⟨H + H', ⟨fun g d k => (p.smooth g d k).add (p'.smooth g d k), fun g d => ?_⟩,
      fun k g d => congrArg₂ (· + ·) (e k g d) (e' k g d)⟩, fun g d => ?_⟩
    · obtain ⟨O, o, m, K, k, z⟩ := p.support g d
      obtain ⟨O', o', m', K', k', z'⟩ := p'.support g d
      exact ⟨_, o.inter o', ⟨m, m'⟩, _, k.union k', by
        filter_upwards [z, z'] with a z z' out x m
        simp [z (out ∘ .inl) x m.1, z' (out ∘ .inr) x m.2]⟩
    beta_reduce at e e'
    simp [i g d, i' g d, e _ g d, e' _ g d, mul_add, integral_add (p.integrable c d) (p'.integrable c d)]
  | mem B m =>
    obtain ⟨e, i, j, rfl⟩ := m
    obtain ⟨⟨H, h, eq⟩, int⟩ := h
    have near {u v : Mat n → ℂ} (k : ∀ g, (Matrix.of g).det ≠ 0 → u g = v g) {g} (d : (Matrix.of g).det ≠ 0) :
      fderiv ℝ u g = fderiv ℝ v g := EventuallyEq.fderiv_eq (eventually_of_mem (isOpen_det.mem_nhds d) k)
    let H' (z : Mat n × Mat n) : ℂ := 2⁻¹ * (fderiv ℝ H z (leftField i j z.1, 0) -
      tw e Complex.I * fderiv ℝ H z (Complex.I • leftField i j z.1, 0))
    have eq' (k g) (d : (Matrix.of g).det ≠ 0) : leftDer e i j (F k) g = H' (g, mat k) := by
      rw [leftDer_apply d, wirtingerDeriv, near (eq k) d, (h.slice d k).fderiv]; rfl
    refine ⟨⟨H', ⟨fun g d k => ?_, fun g d => ?_⟩, eq'⟩, fun g d => ?_⟩
    · have s : ContDiffAt ℝ ∞ (fderiv ℝ H) (g, mat k) := (h.smooth g d k).fderiv_right (by simp)
      have l : ContDiffAt ℝ ∞ (fun z : Mat n × Mat n => leftField i j z.1) (g, mat k) := by unfold leftField; fun_prop
      exact contDiffAt_const.mul ((s.clm_apply (l.prodMk contDiffAt_const)).sub
        (contDiffAt_const.mul (s.clm_apply ((l.const_smul Complex.I).prodMk contDiffAt_const))))
    · obtain ⟨O, o, m, K, k, z⟩ := h.support g d
      refine ⟨_, o.inter isOpen_det, ⟨m, d⟩, K, k, z.mono fun a z out x m => ?_⟩
      have (v : Mat n) : fderiv ℝ H (x, mat (pos a)) (v, 0) = 0 := congrArg (· v) (h.vanishes o (z out) m.1 m.2)
      simp [H', this]
    rw [leftDer_apply d, wirtingerDeriv, near (fun g d => (int g d).trans (by simp only [eq _ g d])
      : ∀ g, _ → f g = ∫ a, c a * H (g, mat (pos a)) ∂μ) d, (h.deriv c d).2, (h.deriv c d).2, smul_eq_mul, smul_eq_mul,
      ← integral_const_mul, ← integral_sub ((h.der _).integrable c d) (((h.der _).integrable c d).const_mul _),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun a => ?_)
    simp only [eq' _ g d, H']
    ring

def bumps (n : ℕ) : Submodule ℂ (Weights n) where
  carrier := {f | HasCompactSupport fun g => f.on g}
  zero_mem' := HasCompactSupport.zero
  add_mem' a b := a.add b
  smul_mem' t _ a := a.mul_left (f := fun _ => t)

lemma envelope_bumps : envelope n ≤ keeper _ (bumps n) := Algebra.adjoin_le <| by
  rintro _ ⟨e, i, j, rfl⟩ f (s : HasCompactSupport _)
  refine HasCompactSupport.intro s fun g out => (leftDer_apply (det_mat g) e i j f).trans ?_
  rw [wirtingerDeriv_congr (G := fun _ => 0), wirtingerDeriv_const]
  filter_upwards [(s.image continuous_mat).isClosed.compl_mem_nhds (x := mat g)
    fun ⟨h, m, e⟩ => out ((Units.ext e : h = g) ▸ m), isOpen_det.mem_nhds (det_mat g)] with x out d
  exact image_eq_zero_of_notMem_tsupport (f := fun g => f.on g) (x := .mkOfDetNeZero (.of x) d) fun m => out ⟨_, m, rfl⟩

end FormsAsCovers.Infinity.Capelli
