import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedSphericalParameters.CutoffCapelli

open Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedSphericalParameters_loc
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.DixmierMalliavinGeneralLinear

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def CutoffPositiveDeterminantSet (n : ℕ) (𝕜 : Type) [RCLike 𝕜] : Set (GL (Fin n) 𝕜) := {g | vl g ∈ CutoffBall n 𝕜 ∧ 0 < Hh (vl g)}
theorem continuous_realDeterminantNorm : Continuous fun g : GL (Fin n) 𝕜 => Hh (vl g) := contDiff_Hh.continuous.comp ArchimedeanHaarMeasure.emb.continuous
theorem measurableSet_SS₃ : MeasurableSet (CutoffPositiveDeterminantSet n 𝕜) := by
  have := ArchimedeanHaarMeasure.borel₂ (𝕜 := 𝕜) (n := n)
  have k : IsClosed (CutoffBall n 𝕜) := Metric.isClosed_closedBall
  exact (k.preimage ArchimedeanHaarMeasure.emb.continuous).measurableSet.inter (isOpen_lt continuous_const continuous_realDeterminantNorm).measurableSet

theorem Gd.bd {f : GL (Fin n) 𝕜 → ℂ} (h : Gd f) : ∃ C, (∀ g, ‖f g‖ ≤ C) ∧ ∀ g, vl g ∉ CutoffBall n 𝕜 → f g = 0 := by
  obtain ⟨Φ, h, rfl⟩ := h
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨C, hC⟩ := h.1.continuous.bounded_above_of_compact_support ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) h.2)
  exact ⟨C, fun g => hC _, fun g hg => image_eq_zero_of_notMem_tsupport fun h' => hg (h.2 h')⟩

variable {ν : Measure (GL (Fin n) 𝕜)} {G : GL (Fin n) 𝕜 → ℂ}

theorem dom {ρ : ℝ → ℂ} {k : ℂ} (h : ContDiff ℝ ∞ ρ) (h0 : ∀ r, r < 1 → ρ r = 0) (h1 : ∀ r, 2 < r → ρ r = k) {f : GL (Fin n) 𝕜 → ℂ} (hf : Gd f)
    (hG : Continuous G) (hi : IntegrableOn G (CutoffPositiveDeterminantSet n 𝕜) ν) : (∀ t, 0 < t → Integrable (fun g => ct ρ t g * f g * G g) ν) ∧
      Tendsto (fun t => ∫ g, ct ρ t g * f g * G g ∂ν) atTop (𝓝 (k * ∫ g in CutoffPositiveDeterminantSet n 𝕜, f g * G g ∂ν)) := by
  have := ArchimedeanHaarMeasure.borel₂ (𝕜 := 𝕜) (n := n)
  obtain ⟨C, c1, c2⟩ := hf.bd
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.continuous.continuousOn (s := Icc (1 : ℝ) 2))
  have hb : ∀ r, ‖ρ r‖ ≤ max A ‖k‖ := fun r => by
    rcases lt_or_ge r 1 with a | a
    · rw [h0 r a]; simp
    rcases lt_or_ge 2 r with b | b
    · rw [h1 r b]; simp
    · exact (hA r ⟨a, b⟩).trans (le_max_left _ _)
  have z : ∀ t, 0 < t → ∀ g ∉ CutoffPositiveDeterminantSet n 𝕜, ct ρ t g * f g * G g = 0 := fun t ht g hg => by
    rcases not_and_or.1 hg with a | a
    · simp [c2 g a]
    · rw [ct, h0 _ (by nlinarith [not_lt.1 a])]; simp
  have m : ∀ t, AEStronglyMeasurable (fun g => ct ρ t g * f g * G g) ν := fun t =>
    (((RealCapelliEigenvalues.continuous_of_smoothGL (smooth_cutoff₂ h t)).mul (RealCapelliEigenvalues.continuous_of_smoothGL hf.sm)).mul hG).aestronglyMeasurable
  have bi : Integrable ((CutoffPositiveDeterminantSet n 𝕜).indicator fun g => max A ‖k‖ * C * ‖G g‖) ν := (integrable_indicator_iff measurableSet_SS₃).2 (hi.norm.const_mul _)
  have b : ∀ t, 0 < t → ∀ᵐ g ∂ν, ‖ct ρ t g * f g * G g‖ ≤ (CutoffPositiveDeterminantSet n 𝕜).indicator (fun g => max A ‖k‖ * C * ‖G g‖) g := fun t ht => Eventually.of_forall fun g => by
    by_cases hg : g ∈ CutoffPositiveDeterminantSet n 𝕜
    · rw [indicator_of_mem hg, norm_mul, norm_mul]
      have := c1 g
      have := hb (t * Hh (vl g))
      unfold ct
      gcongr
    · rw [z t ht g hg, indicator_of_notMem hg, norm_zero]
  refine ⟨fun t ht => bi.mono' (m t) (b t ht), ?_⟩
  rw [← integral_const_mul, ← integral_indicator measurableSet_SS₃]
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall m) ((eventually_gt_atTop 0).mono b) bi (Eventually.of_forall fun g => ?_)
  refine tendsto_const_nhds.congr' ?_
  by_cases hg : g ∈ CutoffPositiveDeterminantSet n 𝕜
  · filter_upwards [eventually_gt_atTop (2 / Hh (vl g))] with t ht
    rw [indicator_of_mem hg, ct, h1 _ ((div_lt_iff₀ hg.2).1 ht), mul_assoc]
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [z t ht g hg, indicator_of_notMem hg]

theorem IsErrorTerm.lim {F : ℝ → GL (Fin n) 𝕜 → ℂ} (h : IsErrorTerm F) (hG : Continuous G) (hi : IntegrableOn G (CutoffPositiveDeterminantSet n 𝕜) ν) :
    (∀ t, 0 < t → Integrable (fun g => F t g * G g) ν) ∧ Tendsto (fun t => ∫ g, F t g * G g ∂ν) atTop (𝓝 0) := by
  induction h with
  | base h1 h2 => simpa using dom h1.1 (fun r hr => h1.2 r (Or.inl hr)) (fun r hr => h1.2 r (Or.inr hr)) h2 hG hi
  | add _ _ h1 h2 =>
    simp only [add_mul]
    refine ⟨fun t ht => (h1.1 t ht).add (h2.1 t ht), ?_⟩
    have := h1.2.add h2.2
    rw [add_zero] at this
    exact this.congr' ((eventually_gt_atTop 0).mono fun t ht => (integral_add (h1.1 t ht) (h2.1 t ht)).symm)

def Bc (n : ℕ) (B : ℝ → ℂ) : Prop := ContDiff ℝ ∞ B ∧ ∀ r, (n : ℝ) + 1 ≤ r → B r = 0

theorem mem_cutoffBall_of_le {x : Mx n 𝕜} (h : NN x ≤ n + 1) : x ∈ CutoffBall n 𝕜 := by
  have p : (0 : ℝ) ≤ n + 1 := by positivity
  rw [CutoffBall, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg p]
  intro a
  rw [pi_norm_le_iff_of_nonneg p]
  intro b
  have h1 : ‖x a b‖ ^ 2 ≤ NN x := (Finset.single_le_sum (f := fun b => ‖x a b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖x a b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ a))
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith [norm_nonneg (x a b)]

theorem good_rad {B : ℝ → ℂ} (h : Bc n B) : Good (CutoffBall n 𝕜) fun x => B (NN x) :=
  ⟨h.1.comp contDiff_NN, closure_minimal (fun _ hx => mem_cutoffBall_of_le (le_of_not_ge fun h' => hx (h.2 _ h'))) Metric.isClosed_closedBall⟩

theorem prim (m : ℕ) {b : ℝ → ℂ} (h : Bc n b) : ∃ B, Bc n B ∧ deriv^[m] B = b := by
  induction m generalizing b with
  | zero => exact ⟨b, h, rfl⟩
  | succ m ih =>
    have hc := h.1.continuous
    have e : deriv (fun r => ∫ t in ((n : ℝ) + 1)..r, b t) = b := funext fun r => hc.deriv_integral _ _ _
    obtain ⟨B, h1, h2⟩ := ih (b := fun r => ∫ t in ((n : ℝ) + 1)..r, b t) ⟨contDiff_infty_iff_deriv.2
      ⟨fun r => (hc.integral_hasStrictDerivAt _ _).hasDerivAt.differentiableAt, by rw [e]; exact h.1⟩, fun r hr => by
        beta_reduce
        rw [intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => h.2 t (by rw [uIcc_of_le hr] at ht; exact ht.1)]; simp⟩
    exact ⟨B, h1, by rw [Function.iterate_succ', Function.comp_apply, h2, e]⟩

theorem cutoff_isTestFunction {ρ B : ℝ → ℂ} (h : ContDiff ℝ ∞ ρ) (h0 : ∀ r, r < 1 → ρ r = 0) (hB : Bc n B) (t : ℝ) : DeterminantOperators.TFl fun x : Mx n 𝕜 => ρ (t * Hh x) * B (NN x) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have g := good_rad (𝕜 := 𝕜) hB
  have s : ContDiff ℝ ∞ fun x : Mx n 𝕜 => ρ (t * Hh x) * B (NN x) := (h.comp (contDiff_const.mul contDiff_Hh)).mul g.1
  refine ⟨⟨s.continuous, HasCompactSupport.mul_left ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) g.2),
    (closure_minimal (s := Function.support fun x : Mx n 𝕜 => ρ (t * Hh x) * B (NN x)) (t := {x | 1 ≤ t * Hh x}) (fun x hx => show 1 ≤ t * Hh x from le_of_not_gt fun h' => hx (by simp [h0 _ h'])) (isClosed_le continuous_const (continuous_const.mul contDiff_Hh.continuous))).trans fun x hx => ?_⟩, s⟩
  refine (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun e => ?_)
  simp [Hh, e] at hx
  linarith

end GeneralLinearForms.Proofs₂.TemperedSphericalParameters_loc
