import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LipschitzBounds.TranslationInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.SquareNormLipschitzBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem key (hr1 : ConverseTheoremPreliminaries.St_r1) (hslz : ConverseTheoremPreliminaries.SliceMeasureIntegration) {n : ℕ} (hn : 0 < n) {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]
    (j : GL (Fin n) ℝ →* G k n) (hj : Continuous j) (u : G k n → ℂ) (B δ : ℝ) (h : GL (Fin n) ℝ) (hS : HasBoundedAutomorphicDerivatives j u)
    (hB : ∀ p, n2 (wj j [p] u) ≤ B) (hδ : n * δ ≤ 1 / 4) (hh : ∀ a b, |(h.val - 1) a b| ≤ δ) :
    n2 (fun g => u (g * j h) - u g) ≤ 4 * (n : ℝ) ^ 6 * δ ^ 2 * B := by
  have : IsFiniteMeasure (mu0 k n) := (hslz k n hn).1
  obtain ⟨A, hA⟩ : ∃ A, A = h.val - 1 := ⟨_, rfl⟩
  rw [← hA] at hh
  have hu : IsBoundedAutomorphicScalarFixed u := by have := hS.2 []; rwa [wordDerivative_empty] at this
  have hz := continuous_zz₃ A hh hδ
  have hjz : Continuous fun t => j (clampedLinearPath A t) := hj.comp hz
  have hB0 : 0 ≤ B := le_trans (integral_nonneg fun g => by positivity) (hB (⟨0, hn⟩, ⟨0, hn⟩))
  have hmc : ∀ p : Fin n × Fin n, Continuous fun t => ((clampedLinearPath A t).inv * A) p.1 p.2 := fun p =>
    (((Units.continuous_iff.1 hz).2.matrix_mul continuous_const).matrix_elem p.1 p.2)
  have hc := core (mu0 k n) (fun g t => u (g * j (clampedLinearPath A t))) (fun (p : Fin n × Fin n) t => ((clampedLinearPath A t).inv * A) p.1 p.2)
    (fun p t g => wj j [p] u (g * j (clampedLinearPath A t))) (2 * n * δ) B
    (fun g t ht => by
      have := (hr1 n _ (smooth_translate_of_smoothAt₂ j u hS.1 g)).2.2.2.2 (clampedLinearPath A) A t (eventually_zz_val_eq_add_smul A hh hδ ht)
      rw [Fintype.sum_prod_type]
      simpa only [wd_left] using this)
    (fun g => (continuous_finsetSum _ fun p _ => (continuous_ofReal.comp (hmc p)).mul
      ((hS.2 [p]).1.comp (continuous_const.mul hjz))).continuousOn)
    (fun p t _ => abs_zz_inv_mul_apply_le A hh hδ t p.1 p.2)
    (fun p => ((hS.2 [p]).1.comp (continuous_fst.mul (hjz.comp continuous_snd))).measurable)
    (fun p t _ => by
      rw [trE hslz hn _ (hS.2 [p]), n2E _ (hS.2 [p])]
      exact ENNReal.ofReal_le_ofReal (hB p))
  simp only [zz_zero_eq_one_of_abs_le A hh hδ, zz_one_eq_of_eq_sub_one A hh hδ h hA, map_one, mul_one] at hc
  have hcm : Continuous fun g : G k n => ‖u (g * j h) - u g‖ ^ 2 :=
    ((hu.1.comp (continuous_id.mul continuous_const)).sub hu.1).norm.pow 2
  show ∫ g, ‖u (g * j h) - u g‖ ^ 2 ∂mu0 k n ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun g => by positivity) hcm.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hc.trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

theorem main : ConverseTheoremPreliminaries.St_r1 → ConverseTheoremPreliminaries.SliceMeasureIntegration → ConverseTheoremPreliminaries.ConvolutionPairingAdjoint → RealPlaceAdelicEmbedding → TranslationLipschitzSquareNorm := by
  intro hr1 hslz _ hg n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨4 * (n : ℝ) ^ 6, 1 / (4 * n), by positivity, by positivity, ?_⟩
  intro k _ _ _ _ τ e u B δ h hS hB hδ hh
  refine key hr1 hslz hn _ (j_cont hg τ e) u B δ h hS hB ?_ hh
  calc (n : ℝ) * δ ≤ n * (1 / (4 * n)) := mul_le_mul_of_nonneg_left hδ hn'.le
    _ = 1 / 4 := by field_simp

end GeneralLinearForms.GodementJacquet.SquareNormLipschitzBound
