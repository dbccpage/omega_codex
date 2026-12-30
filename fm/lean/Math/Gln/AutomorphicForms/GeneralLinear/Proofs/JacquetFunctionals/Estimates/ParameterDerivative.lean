import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Estimates.TaylorBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetTaylorDividedDifference
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : ℂ → GL (Fin n) 𝕜 → ℂ}

theorem differentiable_wordDeriv_parameter (hH : Hol H) (w : List (Fin n × Fin n × Bool)) (g : GL (Fin n) 𝕜) : Differentiable ℂ (ph H w g) := (hH w).1 g
theorem wordDeriv_parameter_zero (h0 : H 0 = 0) (w : List (Fin n × Fin n × Bool)) (g : GL (Fin n) 𝕜) : ph H w g 0 = 0 := by
  unfold ph; rw [h0, wordDeriv_zero]; rfl

theorem sum_conv (y : GL (Fin n) 𝕜) (Φ : Fin n × Fin n × Bool → ℂ) :
    ∑ a, ∑ b, ((RCLike.re ((y.val - 1) a b) : ℝ) * Φ (a, b, false) + (RCLike.im ((y.val - 1) a b) : ℝ) * Φ (a, b, true)) = ∑ p, coef y p * Φ p := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_bool]
  simp only [coef, if_true, Bool.false_eq_true, if_false]
  rw [add_comm]

theorem Sm_Gw_and_fld_Gw_eq_cons (k1b : LieDerivativeRules) (k1d : InducedSpaceStability) (k2 : St_k2) (k6 : FirstOrderTaylorSmoothNorm) (smo : SmoothOfTaylorClosedFamily) (lst : ExponentListShiftRules) {L : List CharacterEntry} {v : Fin n → ℂ}
    (hH : Hol H) (hII : ∀ s, H s ∈ NormalisedPrincipalSeries (auxiliaryItem₄ L (s • v))) (h0 : H 0 = 0) (s : ℂ) :
    ∀ w, Sm (WordDerivativeSlope H w s) ∧ ∀ p, fld p (WordDerivativeSlope H w s) = WordDerivativeSlope H (p :: w) s := by
  refine smo 𝕜 n (List (Fin n × Fin n × Bool)) (fun w => WordDerivativeSlope H w s) (fun w p => p :: w) ?_ ?_
  · intro hI w a b
    funext g
    show dslope (ph H ((a, b, true) :: w) g) 0 s = 0
    have : ph H ((a, b, true) :: w) g = fun _ => 0 := by
      funext σ
      show fld (a, b, true) (wordDerivative w (H σ)) g = 0
      unfold fld
      simp only [if_true, hI, Matrix.single_zero]
      exact congrFun (lie_zero' _) g
    rw [this, dslope_zero_fun]
  · intro w g
    obtain ⟨C, δ, hδ, ht⟩ := taylor k1b k1d k2 k6 lst hH hII w g (‖s‖ + 1)
    refine ⟨C, δ, hδ, fun y hy => ?_⟩
    rw [sum_conv y (fun p => WordDerivativeSlope H (p :: w) s g)]
    have e := dslope_sub_sub_sum_mul (ph H w (g * y)) (ph H w g) (coef y) (fun p => ph H (p :: w) g) (differentiable_wordDeriv_parameter hH _ _) (differentiable_wordDeriv_parameter hH _ _) (fun p => differentiable_wordDeriv_parameter hH _ _) s
    have hd : Differentiable ℂ (fun σ => ph H w (g * y) σ - ph H w g σ - ∑ p, coef y p * ph H (p :: w) g σ) :=
      ((differentiable_wordDeriv_parameter hH _ _).sub (differentiable_wordDeriv_parameter hH _ _)).sub (Differentiable.fun_sum fun p _ => (differentiable_wordDeriv_parameter hH _ _).const_mul _)
    have hz : (fun σ => ph H w (g * y) σ - ph H w g σ - ∑ p, coef y p * ph H (p :: w) g σ) 0 = 0 := by
      simp [wordDeriv_parameter_zero h0]
    have hs := schwarz _ hd hz (‖s‖ + 1) _ (ht y hy) s (by linarith)
    rw [e] at hs
    have hK : 0 ≤ C * (∑ a, ∑ b, ‖(y.val - 1) a b‖) ^ 2 := (norm_nonneg _).trans (ht y hy 0 (by simp; positivity))
    exact hs.trans (div_le_self hK (by linarith [norm_nonneg s]))

theorem wordDeriv_family_nil_eq_family_word (hs : ∀ s w, Sm (WordDerivativeSlope H w s) ∧ ∀ p, fld p (WordDerivativeSlope H w s) = WordDerivativeSlope H (p :: w) s) (s : ℂ) (w : List (Fin n × Fin n × Bool)) :
    wordDerivative w (WordDerivativeSlope H [] s) = WordDerivativeSlope H w s := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    show fld p (wordDerivative w (WordDerivativeSlope H [] s)) = _
    rw [ih, (hs s w).2 p]

theorem loc_bd (hH : Hol H) (h0 : H 0 = 0) (w : List (Fin n × Fin n × Bool)) (s₀ : ℂ) (x₀ : GL (Fin n) 𝕜) :
    ∃ M : ℝ, ∀ᶠ p : ℂ × GL (Fin n) 𝕜 in 𝓝 (s₀, x₀), ‖WordDerivativeSlope H w p.1 p.2‖ ≤ M := by
  have hc := (hH w).2
  obtain ⟨K0, hK0⟩ := ((isCompact_closedBall (0 : ℂ) (‖s₀‖ + 2)).prod (isCompact_singleton (x := x₀))).exists_bound_of_continuousOn hc.continuousOn
  have hopen : IsOpen {p : ℂ × GL (Fin n) 𝕜 | ‖wordDerivative w (H p.1) p.2‖ < K0 + 1} := isOpen_lt hc.norm continuous_const
  obtain ⟨u, vv, _, hv, hsu, htv, huv⟩ := generalized_tube_lemma (isCompact_closedBall (0 : ℂ) (‖s₀‖ + 2)) (isCompact_singleton (x := x₀)) hopen
    (fun p hp => by have := hK0 p hp; show ‖wordDerivative w (H p.1) p.2‖ < K0 + 1; linarith)
  refine ⟨(K0 + 1) / (‖s₀‖ + 2), ?_⟩
  have hm : Metric.ball s₀ 1 ×ˢ vv ∈ 𝓝 (s₀, x₀) := prod_mem_nhds (Metric.ball_mem_nhds _ one_pos) (hv.mem_nhds (htv rfl))
  filter_upwards [hm] with p hp
  refine schwarz (ph H w p.2) (differentiable_wordDeriv_parameter hH _ _) (wordDeriv_parameter_zero h0 _ _) _ _ (fun σ hσ => ?_) p.1 ?_
  · have : (σ, p.2) ∈ u ×ˢ vv := ⟨hsu (by simpa using hσ), hp.2⟩
    exact (huv this).le
  · have h1 : dist p.1 s₀ < 1 := hp.1
    have h2 : ‖p.1‖ ≤ ‖s₀‖ + dist p.1 s₀ := by
      rw [dist_eq_norm]; have := norm_add_le s₀ (p.1 - s₀); simpa using this
    linarith

theorem main : LieDerivativeRules → InducedSpaceStability → St_k2 → SmoothNormPolynomialGrowth → FirstOrderTaylorSmoothNorm → SmoothOfTaylorClosedFamily → JointContinuityOfEntireFamily → ExponentListShiftRules → HolomorphicFamilyDivisionByParameter := by
  intro k1b k1d k2 _ k6 smo jc lst 𝕜 _ n L v H hHS hII h0
  have hH := hHS.1
  have hs := fun s => Sm_Gw_and_fld_Gw_eq_cons k1b k1d k2 k6 smo lst hH hII h0 s
  refine ⟨fun s => WordDerivativeSlope H [] s, ⟨fun w => ?_, fun s => (hs s []).1⟩, fun s => ⟨(hs s []).1, ?_⟩, fun s => ?_⟩
  · simp only [wordDeriv_family_nil_eq_family_word hs]
    refine ⟨fun x => differentiable_dslope_zero _ (differentiable_wordDeriv_parameter hH w x), ?_⟩
    exact jc _ (fun s x => WordDerivativeSlope H w s x) (fun x => differentiable_dslope_zero _ (differentiable_wordDeriv_parameter hH w x)) (fun s => continuous_of_smooth_generalLinearGroup (hs s w).1) (loc_bd hH h0 w)
  · intro y t g hy
    have hc1 : Continuous fun s => WordDerivativeSlope H [] s (y * dg t * g) := (differentiable_dslope_zero _ (differentiable_wordDeriv_parameter hH [] _)).continuous
    have hc2 : Continuous fun s => shiftedTorusCharacter L v t s * WordDerivativeSlope H [] s g := (continuous_chs lst L v t).mul (differentiable_dslope_zero _ (differentiable_wordDeriv_parameter hH [] _)).continuous
    have := Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hc1 hc2 (fun s hs0 => by
      have hs0 : s ≠ 0 := hs0
      simp only [WordDerivativeSlope, dslope_of_ne _ hs0, slope_def_field, wordDeriv_parameter_zero h0, sub_zero]
      have : ph H [] (y * dg t * g) s = shiftedTorusCharacter L v t s * ph H [] g s := (hII s).2 y t g hy
      rw [this]; ring)
    exact congrFun this s
  · funext g
    have := sub_smul_dslope (ph H [] g) 0 s
    rw [wordDeriv_parameter_zero h0, sub_zero, sub_zero] at this
    exact this.symm

end GeneralLinearForms.Proofs₂.JacquetTaylorDividedDifference
