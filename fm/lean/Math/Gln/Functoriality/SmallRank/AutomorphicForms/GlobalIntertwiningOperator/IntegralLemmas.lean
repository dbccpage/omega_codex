import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinStatements
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GlobalIntertwining
open AdelicSymplecticBasics

theorem holo_int {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {G : ℂ → X → ℂ}
    (hd : ∀ x, Differentiable ℂ fun s => G s x) (hm : ∀ s, AEStronglyMeasurable (G s) μ)
    (hb : ∀ s₀, ∃ B : ℝ, ∀ᶠ s in 𝓝 s₀, ∀ x, ‖G s x‖ ≤ B) : Differentiable ℂ fun s => ∫ x, G s x ∂μ := by
  intro s₀
  obtain ⟨B, hB⟩ := hb s₀
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 hB
  have hm' : AEStronglyMeasurable (fun x => deriv (fun s => G s x) s₀) μ := by
    let t : ℕ → ℂ := fun k => 1 / ((k : ℂ) + 1)
    have ht : Tendsto t atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun k => ?_⟩
      exact one_div_ne_zero (by exact_mod_cast k.succ_ne_zero)
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun k x => (t k)⁻¹ • (G (s₀ + t k) x - G s₀ x))
      (fun k => ((hm (s₀ + t k)).sub (hm s₀)).const_smul (t k)⁻¹) (.of_forall fun x => ?_)
    exact (hd x s₀).hasDerivAt.tendsto_slope_zero.comp ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball s₀ (r / 2))
    (Metric.ball_mem_nhds _ (by positivity)) (.of_forall hm)
    (.of_bound (hm _) B (.of_forall (h (by simpa using hr)))) (F' := fun s x => deriv (fun s => G s x) s) hm'
    (bound := fun _ => B / (r / 4)) (.of_forall fun x s hs => ?_) (integrable_const _)
    (.of_forall fun x s _ => (hd x s).hasDerivAt)).2.differentiableAt
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) (hd x).diffContOnCl fun z hz => h ?_ x
  have := dist_triangle z s s₀
  rw [Metric.mem_sphere.1 hz] at this
  have := Metric.mem_ball.1 hs
  linarith
theorem meas_tsum {X ι : Type} [MeasurableSpace X] [Countable ι] {f : ι → X → ℂ} (hm : ∀ i, Measurable (f i))
    (hs : ∀ x, Summable fun i => f i x) : Measurable fun x => ∑' i, f i x :=
  measurable_of_tendsto_metrizable' (atTop : Filter (Finset ι)) (f := fun s x => ∑ i ∈ s, f i x)
    (fun s => Finset.measurable_sum s fun i _ => hm i) (tendsto_pi_nhds.2 fun x => (hs x).hasSum)
theorem shear {H T : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [AddCommGroup T] [MeasurableSpace T]
    [MeasurableAdd₂ T] [MeasurableNeg T] (ν : Measure H) [SFinite ν] [ν.IsMulLeftInvariant] (τ : Measure T)
    [SFinite τ] [τ.IsAddLeftInvariant] [τ.IsNegInvariant] {i : T → H} {π : H → T} (hi : Measurable i)
    (hπ : Measurable π) (h : ∀ t u, π (i t * u) = t + π u) {χ a : T → ℂ} {b : H → ℂ} (hχ : Measurable χ)
    (hχi : Integrable χ τ) (h1 : ∫ t, χ t ∂τ = 1) (hb : ∀ t u, b (i t * u) = b u)
    (hG : Integrable (fun u => a (π u) * b u) ν) :
    ∫ u, a (π u) * b u ∂ν = (∫ t, a t ∂τ) * ∫ u, χ (π u) * b u ∂ν := by
  have hΦ : Integrable (fun p : H × T => a (π p.1) * b p.1 * χ (π p.1 - p.2)) (ν.prod τ) := by
    refine (integrable_prod_iff (hG.1.comp_fst.mul
      (hχ.comp ((hπ.comp measurable_fst).sub measurable_snd)).aestronglyMeasurable)).2 ?_
    change (∀ᵐ u ∂ν, Integrable (fun t => a (π u) * b u * χ (π u - t)) τ) ∧
      Integrable (fun u => ∫ t, ‖a (π u) * b u * χ (π u - t)‖ ∂τ) ν
    refine ⟨.of_forall fun u => (hχi.comp_sub_left _).const_mul _, ?_⟩
    have : ∀ u, ∫ t, ‖a (π u) * b u * χ (π u - t)‖ ∂τ = ‖a (π u) * b u‖ * ∫ t, ‖χ t‖ ∂τ := fun u => by
      simp only [norm_mul (_ * _)]
      rw [integral_const_mul, integral_sub_left_eq_self (fun t => ‖χ t‖)]
    simp only [this]
    exact hG.norm.mul_const _
  have mp : MeasurePreserving (fun p : T × H => (p.1, i p.1 * p.2)) (τ.prod ν) (τ.prod ν) :=
    (MeasurePreserving.id τ).skew_product (g := fun t u => i t * u)
      ((hi.comp measurable_fst).mul measurable_snd) (.of_forall fun t => map_mul_left_eq_self ν _)
  have hΨ : Integrable (fun p : T × H => a (p.1 + π p.2) * b p.2 * χ (π p.2)) (τ.prod ν) := by
    have := (mp.integrable_comp hΦ.swap.1).2 hΦ.swap
    simpa [Function.comp_def, h, hb] using this
  calc ∫ u, a (π u) * b u ∂ν = ∫ u, ∫ t, a (π u) * b u * χ (π u - t) ∂τ ∂ν := by
        congr 1; ext u; rw [integral_const_mul, integral_sub_left_eq_self χ, h1, mul_one]
    _ = ∫ t, ∫ u, a (π u) * b u * χ (π u - t) ∂ν ∂τ := integral_integral_swap hΦ
    _ = ∫ t, ∫ u, a (t + π u) * b u * χ (π u) ∂ν ∂τ := by
        congr 1; ext t
        rw [← integral_mul_left_eq_self _ (i t)]; simp [h, hb]
    _ = ∫ u, ∫ t, a (t + π u) * b u * χ (π u) ∂τ ∂ν := integral_integral_swap hΨ
    _ = _ := by
        rw [← integral_const_mul]; congr 1; ext u
        simp only [mul_assoc]
        rw [integral_mul_const, integral_add_right_eq_self a, mul_comm (b u)]
end SymplecticTransfer.GlobalIntertwining
