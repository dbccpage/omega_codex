import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedSphericalParameters.IntegralRecurrence

open Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedSphericalParameters_loc
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.DixmierMalliavinGeneralLinear

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem continuous_uu₅ : Continuous (uu : GL (Fin n) 𝕜 → ℝ) := (Continuous.matrix_det (Units.continuous_val : Continuous fun y : GL (Fin n) 𝕜 => y.val)).norm.pow _
theorem continuous_NN_vl : Continuous fun g : GL (Fin n) 𝕜 => NN (vl g) := contDiff_NN.continuous.comp ArchimedeanHaarMeasure.emb.continuous

variable {ν : Measure (GL (Fin n) 𝕜)} {c : GL (Fin n) 𝕜 → ℂ}

theorem near (hc : Continuous c) (h1 : c 1 ≠ 0) (hK : SphericalVectors.FxK (MonoidHom.id _) c) (s : ℂ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ ∀ g, NN (vl g) < n + η → 1 - η < uu g → 0 ≤ Hh (vl g) → 0 < (TwistedCoefficientIntegrand c s g / c 1).re := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have k0 : IsCompact (vl ⁻¹' (CutoffBall n 𝕜 ∩ {x | 1 / 2 ≤ ‖(of x).det‖ ^ 2}) : Set (GL (Fin n) 𝕜)) :=
    ArchimedeanHaarMeasure.emb.isInducing.isCompact_preimage' ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (dsm.continuous.norm.pow 2))) fun x hx =>
      exists_toMatrix_eq_of_mem fun e => by have := hx.2; simp [e] at this; linarith
  have k1 : IsCompact {g : GL (Fin n) 𝕜 | NN (vl g) ≤ n + 1 ∧ 1 / 2 ≤ uu g ∧ 0 ≤ Hh (vl g) ∧ (TwistedCoefficientIntegrand c s g / c 1).re ≤ 0} :=
    k0.of_isClosed_subset ((isClosed_le continuous_NN_vl continuous_const).inter ((isClosed_le continuous_const continuous_uu₅).inter ((isClosed_le continuous_const continuous_realDeterminantNorm).inter
      (isClosed_le (continuous_re.comp ((continuous_Ws hc s).div_const _)) continuous_const)))) fun g hg => ⟨mem_cutoffBall_of_le hg.1, hg.2.1⟩
  obtain ⟨η, e1, e2⟩ := k1.exists_forall_le' (f := fun g => max (NN (vl g) - n) (1 - uu g)) ((continuous_NN_vl.sub continuous_const).max (continuous_const.sub continuous_uu₅)).continuousOn
    (a := 0) fun g hg => by
      by_contra hn
      rw [not_lt, max_le_iff] at hn
      obtain ⟨a, b⟩ := unitary_of_norm_le_of_one_le_det g.val (by linarith [hn.1, show NN (g.val : Mx n 𝕜) = NN (vl g) from rfl]) (by linarith [hn.2, show uu g = ‖g.val.det‖ ^ 2 from rfl])
      have e := hK g a (fun hd => by
        rcases (RealOrComplexCharacters.main 𝕜).2.2.2 with ⟨-, h2⟩ | ⟨h2, -⟩
        · have p : 0 ≤ RCLike.re g.val.det := by have := hg.2.2.1; rwa [Hh, if_pos hd] at this
          rw [RCLike.norm_sq_eq_def, h2] at b
          exact RCLike.ext (by rw [RCLike.one_re]; nlinarith) (by rw [h2, h2])
        · omega) 1
      have := hg.2.2.2
      rw [Ws_eq_of_norm_det_eq_one c s g (by nlinarith [norm_nonneg g.val.det]), show c g = c 1 by simpa using e, div_self h1] at this
      norm_num at this
  refine ⟨min η (1 / 2), by positivity, min_le_right _ _, fun g a b d => lt_of_not_ge fun h => ?_⟩
  have m1 := min_le_left η (1 / 2)
  have m2 := min_le_right η (1 / 2)
  rcases le_max_iff.1 (e2 g ⟨by linarith, by linarith, d, h⟩) with h | h <;> linarith

theorem fin [ν.IsHaarMeasure] (hc : Continuous c) (h1 : c 1 ≠ 0) (hK : SphericalVectors.FxK (MonoidHom.id _) c) (s : ℂ) (hi : IntegrableOn (TwistedCoefficientIntegrand c s) (CutoffPositiveDeterminantSet n 𝕜) ν)
    (h : ∀ (j : ℕ) b, Bc n b → ∫ g in CutoffPositiveDeterminantSet n 𝕜, b (NN (vl g)) * ((uu g : ℂ) ^ j * TwistedCoefficientIntegrand c s g) ∂ν = 0) : False := by
  have := ArchimedeanHaarMeasure.borel₂ (𝕜 := 𝕜) (n := n)
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨η, e1, e2, e3⟩ := near hc h1 hK s
  let b : ℝ → ℂ := fun r => (expNegInvGlue (n + η - r) : ℝ)
  have hb : Bc n b := ⟨ofRealCLM.contDiff.comp (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)), fun r hr => by
    simp only [b]; rw [expNegInvGlue.zero_of_nonpos (by linarith)]; simp⟩
  have g1 : Gd fun g : GL (Fin n) 𝕜 => b (NN (vl g)) := ⟨_, good_rad hb, rfl⟩
  obtain ⟨A, a1, a2⟩ := g1.bd
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Mx n 𝕜) (n + 1)).exists_bound_of_continuousOn (dsm.continuous.norm.pow 2).continuousOn
  have gc := RealCapelliEigenvalues.continuous_of_smoothGL g1.sm
  have pc : Continuous fun r : ℝ => max 0 (r - (1 - η)) := by fun_prop
  obtain ⟨w1, w2⟩ := integral_comp_mul_eq_zero_of_moments_eq_zero (ν.restrict (CutoffPositiveDeterminantSet n 𝕜)) uu (fun g => b (NN (vl g)) * TwistedCoefficientIntegrand c s g) C continuous_uu₅.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_SS₃).mono fun g hg => ⟨sq_nonneg _, (le_abs_self _).trans (hC _ hg.1)⟩)
    (Integrable.bdd_mul hi gc.aestronglyMeasurable (Eventually.of_forall a1)) (fun j => by simpa only [mul_left_comm] using h j b hb) _ pc
  let F : GL (Fin n) 𝕜 → ℝ := fun g => ((max 0 (uu g - (1 - η)) : ℝ) * (b (NN (vl g)) * TwistedCoefficientIntegrand c s g) / c 1 : ℂ).re
  have fe : ∀ g, F g = max 0 (uu g - (1 - η)) * (expNegInvGlue (n + η - NN (vl g)) * (TwistedCoefficientIntegrand c s g / c 1).re) := fun g => by
    simp only [F, b, mul_div_assoc, re_ofReal_mul]
  have fc : Continuous F := continuous_re.comp (((continuous_ofReal.comp (pc.comp continuous_uu₅)).mul (gc.mul (continuous_Ws hc s))).div_const _)
  have fi : IntegrableOn F (CutoffPositiveDeterminantSet n 𝕜) ν := (w1.div_const (c 1)).re
  have f0 : ∫ g in CutoffPositiveDeterminantSet n 𝕜, F g ∂ν = 0 := by
    have := integral_re (w1.div_const (c 1))
    rw [integral_div, w2] at this
    simpa using this
  have fp : ∀ g ∈ CutoffPositiveDeterminantSet n 𝕜, 0 ≤ F g := fun g hg => by
    rw [fe]
    rcases le_or_gt (uu g) (1 - η) with a | a
    · rw [max_eq_left (by linarith), zero_mul]
    rcases le_or_gt (n + η) (NN (vl g)) with d | d
    · rw [expNegInvGlue.zero_of_nonpos (by linarith)]; simp
    · exact mul_nonneg (le_max_left _ _) (mul_nonneg (expNegInvGlue.nonneg _) (e3 g d a hg.2.le).le)
  refine ((setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_mem measurableSet_SS₃).mono fp) fi).2 ?_).ne' f0
  refine (((isOpen_lt continuous_const fc).inter (isOpen_lt continuous_const continuous_realDeterminantNorm)).measure_pos ν ⟨1, ?_, ?_⟩).trans_le (measure_mono fun g hg => ⟨ne_of_gt hg.1, ?_, hg.2⟩)
  · have n1 : NN (vl (1 : GL (Fin n) 𝕜)) = n := by simp [NN, vl, one_apply, apply_ite]
    show 0 < F 1
    rw [fe, n1, Ws_eq_of_norm_det_eq_one c s 1 (by simp), div_self h1]
    have := expNegInvGlue.pos_of_pos (x := n + η - n) (by linarith)
    have : 0 < max 0 (uu (1 : GL (Fin n) 𝕜) - (1 - η)) := by simp [uu, e1]
    simp only [one_re]; positivity
  · show 0 < Hh (vl (1 : GL (Fin n) 𝕜))
    rw [Hh, show (of (vl (1 : GL (Fin n) 𝕜))).det = 1 from det_one]; simp
  · by_contra hn
    have : 0 < F g := hg.1
    simp [F, a2 g hn] at this

end GeneralLinearForms.Proofs₂.TemperedSphericalParameters_loc
