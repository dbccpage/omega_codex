import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

namespace ArtinGaloisProofs.z6tri

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {α : Type} [MeasurableSpace α] {μ : Measure α}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem bound_swap {O : Set E} (hO : IsOpen O) (g : E → α → ℝ) (b : α → ℝ)
    (hc : ∀ᵐ a ∂μ, ContinuousOn (g · a) O) {x₀ : E} (hx₀ : x₀ ∈ O)
    (h : ∀ᶠ x in 𝓝 x₀, ∀ᵐ a ∂μ, g x a ≤ b a) :
    ∃ r > 0, ball x₀ r ⊆ O ∧ ∀ᵐ a ∂μ, ∀ x ∈ ball x₀ r, g x a ≤ b a := by
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (inter_mem (hO.mem_nhds hx₀) h)
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense E
  have hcount : (D ∩ ball x₀ r).Countable := hDc.mono inter_subset_left
  have hae : ∀ᵐ a ∂μ, ∀ d ∈ D ∩ ball x₀ r, g d a ≤ b a := by
    rw [ae_ball_iff hcount]
    intro d hd; exact (hrs hd.2).2
  refine ⟨r / 2, half_pos hr, fun x hx => (hrs (ball_subset_ball (half_le_self hr.le) hx)).1, ?_⟩
  filter_upwards [hae, hc] with a ha hca x hx
  have hsub : closedBall x₀ (r / 2) ⊆ O := fun y hy =>
    (hrs (closedBall_subset_ball (half_lt_self hr) hy)).1
  have hC : IsClosed (closedBall x₀ (r / 2) ∩ (g · a) ⁻¹' Iic (b a)) :=
    (hca.mono hsub).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
  have h1 : ball x₀ (r / 2) ∩ D ⊆ closedBall x₀ (r / 2) ∩ (g · a) ⁻¹' Iic (b a) := fun y hy =>
    ⟨ball_subset_closedBall hy.1, ha y ⟨hy.2, ball_subset_ball (half_le_self hr.le) hy.1⟩⟩
  have := closure_minimal h1 hC (hD.open_subset_closure_inter isOpen_ball hx)
  exact this.2

theorem aestronglyMeasurable_fderiv_apply {O : Set E} (hO : IsOpen O) (f : E → α → F)
    (hd : ∀ᵐ a ∂μ, DifferentiableOn ℝ (f · a) O)
    (hm : ∀ x ∈ O, AEStronglyMeasurable (f x) μ) {x₀ : E} (hx₀ : x₀ ∈ O) (v : E) :
    AEStronglyMeasurable (fun a => fderiv ℝ (f · a) x₀ v) μ := by
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO x₀ hx₀
  set δ : ℝ := r / (2 * (‖v‖ + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hmem : ∀ n : ℕ, x₀ + (δ / (n + 1)) • v ∈ O := by
    intro n; apply hrO
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have h1 : δ / (n + 1) ≤ δ := div_le_self hδ.le (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    have h2 : δ * ‖v‖ < r := by
      rw [hδdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    calc δ / (n + 1) * ‖v‖ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
      _ < r := h2
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (n : ℕ) a => (δ / (n + 1))⁻¹ • (f (x₀ + (δ / (n + 1)) • v) a - f x₀ a)) ?_ ?_
  · intro n; exact ((hm _ (hmem n)).sub (hm _ hx₀)).const_smul _
  · filter_upwards [hd] with a ha
    have hda : HasFDerivAt (f · a) (fderiv ℝ (f · a) x₀) x₀ :=
      (ha.differentiableAt (hO.mem_nhds hx₀)).hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ => x₀ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x₀
    have hline : HasDerivAt (fun t : ℝ => f (x₀ + t • v) a) (fderiv ℝ (f · a) x₀ v) 0 := by
      have h2 : HasFDerivAt (f · a) (fderiv ℝ (f · a) x₀) (x₀ + (0:ℝ) • v) := by simpa using hda
      exact h2.comp_hasDerivAt (x := (0:ℝ)) h1
    have ht := hasDerivAt_iff_tendsto_slope_zero.1 hline
    have hseq : Tendsto (fun n : ℕ => δ / (n + 1)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
        rw [mul_zero] at this
        exact this.congr fun n => by ring
      · exact (by positivity : (0:ℝ) < δ / (n + 1)).ne'
    exact (ht.comp hseq).congr fun n => by simp only [Function.comp_apply, zero_add, zero_smul, add_zero]

theorem aestronglyMeasurable_fderiv_param₂ {O : Set E} (hO : IsOpen O) (f : E → α → F)
    (hd : ∀ᵐ a ∂μ, DifferentiableOn ℝ (f · a) O)
    (hm : ∀ x ∈ O, AEStronglyMeasurable (f x) μ) {x₀ : E} (hx₀ : x₀ ∈ O) :
    AEStronglyMeasurable (fun a => fderiv ℝ (f · a) x₀) μ := by
  let b := Module.finBasis ℝ E
  let C : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  have hL : ∀ L : E →L[ℝ] F, L = ∑ i, (C i).smulRight (L (b i)) := by
    intro L; ext x
    have hx : L x = ∑ i, b.repr x i • L (b i) := by
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]; simp [map_smul]
    rw [hx]; simp [C]
  have : (fun a => fderiv ℝ (f · a) x₀) =
      fun a => ∑ i, ContinuousLinearMap.smulRightL ℝ E F (C i) (fderiv ℝ (f · a) x₀ (b i)) := by
    funext a; exact (hL _).trans (Finset.sum_congr rfl fun i _ => rfl)
  rw [this]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (ContinuousLinearMap.continuous _).comp_aestronglyMeasurable (aestronglyMeasurable_fderiv_apply hO f hd hm hx₀ (b i))

section step
variable [CompleteSpace F]

theorem dom_step {O : Set E} (hO : IsOpen O) (f : E → α → F)
    (hs : ∀ᵐ a ∂μ, ContDiffOn ℝ ∞ (f · a) O)
    (hm : ∀ x ∈ O, AEStronglyMeasurable (f x) μ)
    (hb : ∀ x₀ ∈ O, ∀ k : ℕ, ∃ b : α → ℝ, Integrable b μ ∧ ∀ᶠ x in 𝓝 x₀, ∀ᵐ a ∂μ,
      ‖iteratedFDeriv ℝ k (f · a) x‖ ≤ b a) (x₀ : E) (hx₀ : x₀ ∈ O) :
    Integrable (fun a => fderiv ℝ (f · a) x₀) μ ∧
    HasFDerivAt (fun x => ∫ a, f x a ∂μ) (∫ a, fderiv ℝ (f · a) x₀ ∂μ) x₀ := by
  have hd : ∀ᵐ a ∂μ, DifferentiableOn ℝ (f · a) O := hs.mono fun a h => h.differentiableOn (by simp)
  have hc : ∀ᵐ a ∂μ, ContinuousOn (fun x => ‖fderiv ℝ (f · a) x‖) O :=
    hs.mono fun a h => (h.continuousOn_fderiv_of_isOpen hO (by simp)).norm
  obtain ⟨b1, hb1i, hb1⟩ := hb x₀ hx₀ 1
  simp only [norm_iteratedFDeriv_one] at hb1
  obtain ⟨r, hr, hrO, hbd⟩ := bound_swap hO (fun x a => ‖fderiv ℝ (f · a) x‖) b1 hc hx₀ hb1
  obtain ⟨b0, hb0i, hb0⟩ := hb x₀ hx₀ 0
  have hint : Integrable (f x₀) μ := by
    refine hb0i.mono' (hm x₀ hx₀) ?_
    filter_upwards [hb0.self_of_nhds] with a ha
    simpa using ha
  have hmeas := aestronglyMeasurable_fderiv_param₂ hO f hd hm hx₀
  refine ⟨hb1i.mono' hmeas (hbd.mono fun a h => h x₀ (mem_ball_self hr)), ?_⟩
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball x₀ r) (bound := b1)
    (F' := fun x a => fderiv ℝ (f · a) x) (ball_mem_nhds x₀ hr)
    (Filter.mem_of_superset (hO.mem_nhds hx₀) hm) hint hmeas hbd hb1i
    (hd.mono fun a ha x hx => (ha.differentiableAt (hO.mem_nhds (hrO hx))).hasFDerivAt)

theorem dom_deriv_hyps {O : Set E} (hO : IsOpen O) (f : E → α → F)
    (hs : ∀ᵐ a ∂μ, ContDiffOn ℝ ∞ (f · a) O)
    (hm : ∀ x ∈ O, AEStronglyMeasurable (f x) μ)
    (hb : ∀ x₀ ∈ O, ∀ k : ℕ, ∃ b : α → ℝ, Integrable b μ ∧ ∀ᶠ x in 𝓝 x₀, ∀ᵐ a ∂μ,
      ‖iteratedFDeriv ℝ k (f · a) x‖ ≤ b a) :
    (∀ᵐ a ∂μ, ContDiffOn ℝ ∞ ((fun x a => fderiv ℝ (f · a) x) · a) O) ∧
    (∀ x ∈ O, AEStronglyMeasurable ((fun x a => fderiv ℝ (f · a) x) x) μ) ∧
    (∀ x₀ ∈ O, ∀ k : ℕ, ∃ b : α → ℝ, Integrable b μ ∧ ∀ᶠ x in 𝓝 x₀, ∀ᵐ a ∂μ,
      ‖iteratedFDeriv ℝ k ((fun x a => fderiv ℝ (f · a) x) · a) x‖ ≤ b a) := by
  have hd : ∀ᵐ a ∂μ, DifferentiableOn ℝ (f · a) O := hs.mono fun a h => h.differentiableOn (by simp)
  refine ⟨hs.mono fun a h => h.fderiv_of_isOpen hO (by simp), fun x hx => aestronglyMeasurable_fderiv_param₂ hO f hd hm hx,
    fun x₀ hx₀ k => ?_⟩
  obtain ⟨b, hbi, hbk⟩ := hb x₀ hx₀ (k + 1)
  refine ⟨b, hbi, hbk.mono fun x hx => hx.mono fun a ha => ?_⟩
  have : ‖iteratedFDeriv ℝ k (fderiv ℝ (f · a)) x‖ = ‖iteratedFDeriv ℝ (k + 1) (f · a) x‖ :=
    norm_iteratedFDeriv_fderiv
  simpa [this] using ha

end step

theorem dom_main {O : Set E} (hO : IsOpen O) : ∀ n : ℕ, ∀ (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : E → α → F),
    (∀ᵐ a ∂μ, ContDiffOn ℝ ∞ (f · a) O) → (∀ x ∈ O, AEStronglyMeasurable (f x) μ) →
    (∀ x₀ ∈ O, ∀ k : ℕ, ∃ b : α → ℝ, Integrable b μ ∧ ∀ᶠ x in 𝓝 x₀, ∀ᵐ a ∂μ,
      ‖iteratedFDeriv ℝ k (f · a) x‖ ≤ b a) →
    ContDiffOn ℝ n (fun x => ∫ a, f x a ∂μ) O := by
  intro n
  induction n with
  | zero =>
    intro F _ _ _ f hs hm hb
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (dom_step hO f hs hm hb x hx).2.continuousAt.continuousWithinAt
  | succ n ih =>
    intro F _ _ _ f hs hm hb
    have hn : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by norm_cast
    rw [hn, contDiffOn_succ_iff_fderiv_of_isOpen hO]
    refine ⟨fun x hx => (dom_step hO f hs hm hb x hx).2.differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    obtain ⟨h1, h2, h3⟩ := dom_deriv_hyps hO f hs hm hb
    exact (ih (E →L[ℝ] F) _ h1 h2 h3).congr fun x hx => (dom_step hO f hs hm hb x hx).2.fderiv

theorem dominatedParametricIntegralSmooth_core {O : Set E} (hO : IsOpen O) (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : E → α → F)
    (hs : ∀ᵐ a ∂μ, ContDiffOn ℝ ∞ (f · a) O) (hm : ∀ x ∈ O, AEStronglyMeasurable (f x) μ)
    (hb : ∀ x₀ ∈ O, ∀ k : ℕ, ∃ b : α → ℝ, Integrable b μ ∧ ∀ᶠ x in 𝓝 x₀, ∀ᵐ a ∂μ,
      ‖iteratedFDeriv ℝ k (f · a) x‖ ≤ b a) :
    ContDiffOn ℝ ∞ (fun x => ∫ a, f x a ∂μ) O ∧ ∀ x ∈ O, Integrable (fun a => fderiv ℝ (f · a) x) μ ∧
      fderiv ℝ (fun x => ∫ a, f x a ∂μ) x = ∫ a, fderiv ℝ (f · a) x ∂μ :=
  ⟨contDiffOn_infty.2 fun n => dom_main hO n F f hs hm hb, fun x hx =>
    ⟨(dom_step hO f hs hm hb x hx).1, (dom_step hO f hs hm hb x hx).2.fderiv⟩⟩

end ArtinGaloisProofs.z6tri
