import Mathlib
set_option autoImplicit false
open MeasureTheory Complex Filter Metric
noncomputable section
namespace ArtinGaloisProofs.LocalMomentDerivative

lemma norm_sum_mul_add_le {ι : Type} (F : Finset ι) (P : ι → ℂ → ℂ) (Q : ℂ → ℂ) (y : ι → ℂ) (K : ℝ)
    (hK : ∀ p, ‖y p‖ ≤ K) (z : ℂ) :
    ‖∑ p ∈ F, P p z * y p + Q z‖ ≤ ∑ p ∈ F, ‖P p z‖ * K + ‖Q z‖ := by
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)) le_rfl)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hK p) (norm_nonneg _)

theorem diff_int {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {ι : Type} (F : Finset ι)
    (P : ι → ℂ → ℂ) (Q : ℂ → ℂ) (Y : ι → X → ℂ) (K : ℝ)
    (hP : ∀ p, Differentiable ℂ (P p)) (hQ : Differentiable ℂ Q) (hY : ∀ p, Measurable (Y p))
    (hK : ∀ p x, ‖Y p x‖ ≤ K) :
    Differentiable ℂ (fun z => ∫ x, exp (∑ p ∈ F, P p z * Y p x + Q z) ∂μ) := by
  intro z0
  have cb := isCompact_closedBall z0 1
  have hc1 : Continuous (fun z => ∑ p ∈ F, ‖deriv (P p) z‖ * K + ‖deriv Q z‖) := by
    have : ∀ p, Continuous (deriv (P p)) := fun p => (hP p).deriv.continuous
    have h2 : Continuous (deriv Q) := hQ.deriv.continuous
    fun_prop
  have hc2 : Continuous (fun z => ∑ p ∈ F, ‖P p z‖ * K + ‖Q z‖) := by
    have : ∀ p, Continuous (P p) := fun p => (hP p).continuous
    have h2 : Continuous Q := hQ.continuous
    fun_prop
  obtain ⟨A, hA⟩ := cb.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨Bb, hB⟩ := cb.exists_bound_of_continuousOn hc2.continuousOn
  have hA' : ∀ z ∈ closedBall z0 1, ∑ p ∈ F, ‖deriv (P p) z‖ * K + ‖deriv Q z‖ ≤ A :=
    fun z hz => (Real.le_norm_self _).trans (hA z hz)
  have hB' : ∀ z ∈ closedBall z0 1, ∑ p ∈ F, ‖P p z‖ * K + ‖Q z‖ ≤ Bb :=
    fun z hz => (Real.le_norm_self _).trans (hB z hz)
  set S : ℂ → X → ℂ := fun z x => ∑ p ∈ F, P p z * Y p x + Q z with hSdef
  set S' : ℂ → X → ℂ := fun z x => ∑ p ∈ F, deriv (P p) z * Y p x + deriv Q z with hS'def
  have hSm : ∀ z, Measurable (S z) := by
    intro z
    have := hY
    simp only [hSdef]
    fun_prop
  have hS'm : ∀ z, Measurable (S' z) := by
    intro z
    have := hY
    simp only [hS'def]
    fun_prop
  have hder : ∀ x z, HasDerivAt (fun z => exp (S z x)) (exp (S z x) * S' z x) z := by
    intro x z
    have h1 : HasDerivAt (fun z => ∑ p ∈ F, P p z * Y p x) (∑ p ∈ F, deriv (P p) z * Y p x) z :=
      HasDerivAt.fun_sum fun p _ => ((hP p) z).hasDerivAt.mul_const (Y p x)
    exact (h1.add (hQ z).hasDerivAt).cexp
  have hexp : ∀ z ∈ closedBall z0 1, ∀ x, ‖exp (S z x)‖ ≤ Real.exp Bb := by
    intro z hz x
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 ((re_le_norm _).trans ((norm_sum_mul_add_le F P Q (fun p => Y p x) K (fun p => hK p x) z).trans (hB' z hz)))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun z x => exp (S z x))
    (x₀ := z0) (s := ball z0 1) (bound := fun _ => Real.exp Bb * A) (ball_mem_nhds z0 one_pos)
    (Eventually.of_forall fun z => ((Complex.measurable_exp.comp (hSm z)).aestronglyMeasurable))
    (Integrable.of_bound (Complex.measurable_exp.comp (hSm z0)).aestronglyMeasurable (Real.exp Bb)
      (Eventually.of_forall fun x => hexp z0 (mem_closedBall_self zero_le_one) x))
    (F' := fun z x => exp (S z x) * S' z x)
    ((Complex.measurable_exp.comp (hSm z0)).mul (hS'm z0)).aestronglyMeasurable
    (Eventually.of_forall fun x z hz => by
      have hz' := ball_subset_closedBall hz
      rw [norm_mul]
      exact mul_le_mul (hexp z hz' x) ((norm_sum_mul_add_le F (fun p => deriv (P p)) (deriv Q) (fun p => Y p x) K
        (fun p => hK p x) z).trans (hA' z hz')) (norm_nonneg _) (Real.exp_pos _).le)
    (integrable_const _)
    (Eventually.of_forall fun x z _ => hder x z)
  exact key.2.differentiableAt

end ArtinGaloisProofs.LocalMomentDerivative
