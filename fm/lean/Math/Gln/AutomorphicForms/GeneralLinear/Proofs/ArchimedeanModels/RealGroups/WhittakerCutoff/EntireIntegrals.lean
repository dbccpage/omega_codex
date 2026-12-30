import Mathlib

open Filter Complex MeasureTheory Set Metric
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation

variable {X : Type} [MeasurableSpace X]

structure Hyp (lam : Measure X) (w : X → ℂ) (K : X → ℂ → ℂ) (g : X → ℝ) (s₀ : ℂ) (r : ℝ) : Prop where
  d : ∀ x, Differentiable ℂ (K x)
  m : ∀ s, AEStronglyMeasurable (fun x => K x s) lam
  wm : AEStronglyMeasurable w lam
  b : ∀ x s, ‖s - s₀‖ ≤ r → ‖K x s‖ ≤ g x
  i : Integrable (fun x => ‖w x‖ * g x) lam
  r0 : 0 < r

variable {lam : Measure X} {w : X → ℂ} {K : X → ℂ → ℂ} {g : X → ℝ} {s₀ : ℂ} {r : ℝ}

lemma Hyp.int (h : Hyp lam w K g s₀ r) {s : ℂ} (hs : ‖s - s₀‖ ≤ r) : Integrable (fun x => w x * K x s) lam := by
  refine h.i.mono' (h.wm.mul (h.m s)) (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h.b x s hs) (norm_nonneg _)

lemma Hyp.der (h : Hyp lam w K g s₀ r) : Hyp lam w (fun x => deriv (K x)) (fun x => g x * (2 / r)) s₀ (r / 2) where
  d x := fun s => ((h.d x).analyticAt s).deriv.differentiableAt
  m s := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) x => (1 / ((n : ℂ) + 1))⁻¹ • (K x (s + 1 / ((n : ℂ) + 1)) - K x s)) (fun n => ?_) (Eventually.of_forall fun x => ?_)
    · exact ((h.m _).sub (h.m _)).const_smul ((1 / ((n : ℂ) + 1))⁻¹)
    · have h1 := hasDerivAt_iff_tendsto_slope_zero.1 ((h.d x s).hasDerivAt)
      refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => ?_⟩)
      have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      simpa using this
  wm := h.wm
  b x s hs := by
    have hr := h.r0
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := K x) (c := s) (R := r / 2) (C := g x) (by linarith)
      (h.d x).diffContOnCl (fun y hy => h.b x y (by
        have h1 : ‖y - s‖ = r / 2 := by simpa [dist_eq_norm] using hy
        calc ‖y - s₀‖ = ‖(y - s) + (s - s₀)‖ := by ring_nf
          _ ≤ ‖y - s‖ + ‖s - s₀‖ := norm_add_le _ _
          _ ≤ r := by linarith))
    calc ‖deriv (K x) s‖ ≤ g x / (r / 2) := this
      _ = g x * (2 / r) := by field_simp
  i := by
    have := h.i.mul_const (2 / r)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only; ring
  r0 := by have := h.r0; linarith

lemma Hyp.hd (h : Hyp lam w K g s₀ r) {s : ℂ} (hs : s ∈ ball s₀ (r / 2)) :
    HasDerivAt (fun s => ∫ x, w x * K x s ∂lam) (∫ x, w x * deriv (K x) s ∂lam) s := by
  have hr := h.r0
  have h' := h.der
  have hle : ∀ y ∈ ball s₀ (r / 2), ‖y - s₀‖ ≤ r / 2 := fun y hy => by
    have : ‖y - s₀‖ < r / 2 := by simpa [dist_eq_norm] using hy
    exact this.le
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := lam) (F := fun s x => w x * K x s) (F' := fun s x => w x * deriv (K x) s)
    (bound := fun x => ‖w x‖ * (g x * (2 / r))) (isOpen_ball.mem_nhds hs) (Eventually.of_forall fun y => h.wm.mul (h.m y))
    (h.int (by linarith [hle s hs])) (h.wm.mul (h'.m s)) (Eventually.of_forall fun x y hy => ?_) h'.i
    (Eventually.of_forall fun x y _ => ((h.d x y).hasDerivAt).const_mul (w x))).2
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h'.b x y (hle y hy)) (norm_nonneg _)

theorem iteratedDeriv_integral₂ (m : ℕ) : ∀ (K : X → ℂ → ℂ) (g : X → ℝ) (r : ℝ), Hyp lam w K g s₀ r →
    iteratedDeriv m (fun s => ∫ x, w x * K x s ∂lam) s₀ = ∫ x, w x * iteratedDeriv m (K x) s₀ ∂lam := by
  induction m with
  | zero => intro K g r _; simp
  | succ m ih =>
    intro K g r h
    have hr := h.r0
    rw [iteratedDeriv_succ']
    have e : deriv (fun s => ∫ x, w x * K x s ∂lam) =ᶠ[𝓝 s₀] fun s => ∫ x, w x * deriv (K x) s ∂lam := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := s₀) (ε := r / 2) (by linarith))] with s hs
      exact (h.hd hs).deriv
    rw [e.iteratedDeriv_eq, ih _ _ _ h.der]
    simp only [iteratedDeriv_succ']

end GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation
