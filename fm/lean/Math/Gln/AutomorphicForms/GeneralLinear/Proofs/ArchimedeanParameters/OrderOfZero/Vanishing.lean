import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.LocalRankinSelberg

open Filter Complex MeasureTheory Metric
open scoped Classical ENNReal Topology

namespace GeneralLinearForms.Proofs₂.OrderOfZeroVanishing
open GeneralLinearForms.ArchimedeanParameters

variable {X : Type} [MeasurableSpace X]

structure IsDominatedKernelFamily (l : Measure X) (w : X → ℂ) (s₁ : ℂ) (r : ℝ) (K : X → ℂ → ℂ) (g : X → ℝ) : Prop where
  pos : 0 < r
  dif : ∀ x, Differentiable ℂ (K x)
  mea : Measurable fun p : X × ℂ => K p.1 p.2
  bd : ∀ x s, ‖s - s₁‖ ≤ r → ‖K x s‖ ≤ g x
  int : Integrable (fun x => ‖w x‖ * g x) l

theorem cau {l : Measure X} {w : X → ℂ} {s₁ : ℂ} {r : ℝ} {K : X → ℂ → ℂ} {g : X → ℝ} (h : IsDominatedKernelFamily l w s₁ r K g) (x : X) (s : ℂ) (hs : ‖s - s₁‖ ≤ r / 2) :
    ‖deriv (K x) s‖ ≤ 2 / r * g x := by
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := s) (R := r / 2) (C := g x) (half_pos h.pos) (h.dif x).diffContOnCl fun z hz => by
    refine h.bd x z ?_
    have h1 : ‖z - s‖ = r / 2 := by rw [← dist_eq_norm]; exact hz
    calc ‖z - s₁‖ = ‖(z - s) + (s - s₁)‖ := by ring_nf
      _ ≤ ‖z - s‖ + ‖s - s₁‖ := norm_add_le _ _
      _ ≤ r := by linarith
  calc ‖deriv (K x) s‖ ≤ g x / (r / 2) := this
    _ = 2 / r * g x := by have := h.pos.ne'; field_simp

theorem der {l : Measure X} {w : X → ℂ} {s₁ : ℂ} {r : ℝ} {K : X → ℂ → ℂ} {g : X → ℝ} (h : IsDominatedKernelFamily l w s₁ r K g) : IsDominatedKernelFamily l w s₁ (r / 2) (fun x s => deriv (K x) s) fun x => 2 / r * g x := by
  refine ⟨half_pos h.pos, fun x => ((h.dif x).contDiff (n := 2)).differentiable_deriv_two, ?_, fun x s hs => cau h x s hs, ?_⟩
  · refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (p : X × ℂ) => ((n : ℂ) + 1) * (K p.1 (p.2 + ((n : ℂ) + 1)⁻¹) - K p.1 p.2)) (fun n => ?_) ?_
    · refine measurable_const.mul (Measurable.sub ?_ h.mea)
      exact h.mea.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))
    · rw [tendsto_pi_nhds]
      intro p
      have h1 := ((h.dif p.1) p.2).hasDerivAt.tendsto_slope_zero
      have h2 : Tendsto (fun n : ℕ => (((n : ℂ) + 1)⁻¹ : ℂ)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
        · have : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) := by
            simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          have h3 := (Complex.continuous_ofReal.tendsto 0).comp this
          rw [Complex.ofReal_zero] at h3
          refine h3.congr fun n => ?_
          simp only [Function.comp]; push_cast; rfl
        · exact inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
      refine (h1.comp h2).congr fun n => ?_
      simp [Function.comp, smul_eq_mul]
  · have : (fun x => ‖w x‖ * (2 / r * g x)) = fun x => 2 / r * (‖w x‖ * g x) := funext fun x => by ring
    rw [this]; exact h.int.const_mul _

theorem hd {l : Measure X} {w : X → ℂ} (hw : Measurable w) {s₁ : ℂ} {r : ℝ} {K : X → ℂ → ℂ} {g : X → ℝ} (h : IsDominatedKernelFamily l w s₁ r K g) (s₀ : ℂ) (hs₀ : s₀ ∈ ball s₁ (r / 2)) :
    HasDerivAt (fun s => ∫ x, w x * K x s ∂l) (∫ x, w x * deriv (K x) s₀ ∂l) s₀ := by
  have h' := der h
  have m1 : ∀ s, AEStronglyMeasurable (fun x => w x * K x s) l := fun s =>
    (hw.mul (h.mea.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  have m2 : AEStronglyMeasurable (fun x => w x * deriv (K x) s₀) l :=
    (hw.mul (h'.mea.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  have hs₀' : ‖s₀ - s₁‖ < r / 2 := by rw [← dist_eq_norm]; exact hs₀
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := l) (F := fun s x => w x * K x s) (F' := fun s x => w x * deriv (K x) s) (x₀ := s₀) (s := ball s₁ (r / 2))
    (bound := fun x => ‖w x‖ * (2 / r * g x)) (isOpen_ball.mem_nhds hs₀) (Eventually.of_forall m1) ?_ m2 ?_ h'.int ?_).2
  · refine h.int.mono' (m1 s₀) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h.bd x s₀ (by linarith [h.pos])) (norm_nonneg _)
  · refine Eventually.of_forall fun x s hs => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left (cau h x s ?_) (norm_nonneg _)
    rw [← dist_eq_norm]; exact (mem_ball.1 hs).le
  · exact Eventually.of_forall fun x s _ => ((h.dif x) s).hasDerivAt.const_mul _

theorem iteratedDeriv_integral_weight_mul {l : Measure X} {w : X → ℂ} (hw : Measurable w) {s₁ : ℂ} (j : ℕ) : ∀ (r : ℝ) (K : X → ℂ → ℂ) (g : X → ℝ), IsDominatedKernelFamily l w s₁ r K g →
    iteratedDeriv j (fun s => ∫ x, w x * K x s ∂l) s₁ = ∫ x, w x * iteratedDeriv j (K x) s₁ ∂l := by
  induction j with
  | zero => intro r K g _; simp only [iteratedDeriv_zero]
  | succ j ih =>
    intro r K g h
    have e : deriv (fun s => ∫ x, w x * K x s ∂l) =ᶠ[𝓝 s₁] fun s => ∫ x, w x * deriv (K x) s ∂l := by
      filter_upwards [ball_mem_nhds s₁ (half_pos h.pos)] with s hs
      exact (hd hw h s hs).deriv
    simp only [iteratedDeriv_succ']
    rw [e.iteratedDeriv_eq j]
    exact ih _ _ _ (der h)

theorem main : St_van := by
  intro X _ l w K g s₁ j hdf hm hw hb hi ho
  have h : IsDominatedKernelFamily l w s₁ 1 K g := ⟨one_pos, hdf, hm, hb, hi⟩
  have an : AnalyticAt ℂ (fun s => ∫ x, w x * K x s ∂l) s₁ := by
    have : DifferentiableOn ℂ (fun s => ∫ x, w x * K x s ∂l) (ball s₁ (1 / 2)) := fun s hs => (hd hw h s hs).differentiableAt.differentiableWithinAt
    exact this.analyticAt (ball_mem_nhds s₁ (by norm_num))
  have hle : ((j + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun s => ∫ x, w x * K x s ∂l) s₁ := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero an]
    intro i hij
    rw [iteratedDeriv_integral_weight_mul hw i 1 K g h]
    have : ∀ x, iteratedDeriv i (K x) s₁ = 0 := fun x => by
      have h1 : ((j + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (K x) s₁ := by
        rw [Nat.cast_add, Nat.cast_one]; exact Order.add_one_le_of_lt (ho x)
      exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ((hdf x).analyticAt s₁)).1 h1 i hij
    simp [this]
  refine lt_of_lt_of_le ?_ hle
  exact_mod_cast Nat.lt_succ_self j

end GeneralLinearForms.Proofs₂.OrderOfZeroVanishing
