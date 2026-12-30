import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InductiveStep.LowerRankIntegrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InductiveStep.ModulusPower
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.FourierAnalysis.Inversion

open Filter Complex Matrix MeasureTheory
open scoped Classical ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergColumnUnfolding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.KernelMeasurableIntegrable

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

theorem col_inv (x : Fin r → 𝕜) : (RankinSelbergDefinitions.col r x : GL (Fin n) 𝕜)⁻¹ = RankinSelbergDefinitions.col r (-x) := by
  rw [inv_eq_iff_mul_eq_one, ← ((hM 𝕜 n).col r x (-x)).2.1, add_neg_cancel, GeneralLinearForms.Proofs₂.FiniteVanishingOrderStep.col_zero]

theorem col_le (x : Fin r → 𝕜) (a b : Fin n) : ‖(RankinSelbergDefinitions.col r x : GL (Fin n) 𝕜).val a b‖ ≤ 1 + ‖x‖ := by
  unfold RankinSelbergDefinitions.col
  rw [GeneralLinearForms.Proofs₂.MirabolicExpansionPart1.uni_apply, GeneralLinearForms.Proofs₂.MirabolicExpansionPart1.blk_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs <;> simp
  · split_ifs
    · exact norm_le_pi_norm x _
    · simp
    · simp

theorem entryBound_col (x : Fin r → 𝕜) : HasEntriesBoundedBy (1 + ‖x‖) (RankinSelbergDefinitions.col r x : GL (Fin n) 𝕜) := fun a b => by
  refine ⟨col_le x a b, ?_⟩
  have : (RankinSelbergDefinitions.col r x : GL (Fin n) 𝕜).inv = ((RankinSelbergDefinitions.col r x : GL (Fin n) 𝕜)⁻¹).val := rfl
  rw [this, col_inv]
  simpa using col_le (n := n) (-x) a b

theorem entryBound_one : HasEntriesBoundedBy 1 (1 : GL (Fin r) 𝕜) := fun a b => by
  have : (1 : GL (Fin r) 𝕜).inv = 1 := rfl
  rw [this, Units.val_one, Matrix.one_apply]
  split_ifs <;> simp

theorem pow_bd (t : ℝ) (ht : 0 ≤ t) (M : ℕ) : (1 + t) ^ M ≤ 2 ^ M * (1 + t ^ M) := by
  rcases le_total t 1 with h | h
  · calc (1 + t) ^ M ≤ 2 ^ M := pow_le_pow_left₀ (by linarith) (by linarith) M
      _ ≤ 2 ^ M * (1 + t ^ M) := le_mul_of_one_le_right (by positivity) (by have := pow_nonneg ht M; linarith)
  · calc (1 + t) ^ M ≤ (2 * t) ^ M := pow_le_pow_left₀ (by linarith) (by linarith) M
      _ = 2 ^ M * t ^ M := mul_pow _ _ _
      _ ≤ 2 ^ M * (1 + t ^ M) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem schwartz_integrable_norm_mul_one_add_pow (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (φ : 𝓢(Fin r → 𝕜, ℂ)) (M : ℕ) :
    Integrable (fun y => ‖φ y‖ * (1 + ‖y‖) ^ M) (Measure.pi fun _ : Fin r => μ) := by
  have h0 := φ.integrable_pow_mul (Measure.pi fun _ : Fin r => μ) 0
  have h1 := φ.integrable_pow_mul (Measure.pi fun _ : Fin r => μ) M
  refine ((h0.add h1).const_mul (2 ^ M)).mono' ((φ.continuous.norm.mul ((continuous_const.add continuous_norm).pow M)).aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have := mul_le_mul_of_nonneg_left (pow_bd ‖y‖ (norm_nonneg y) M) (norm_nonneg (φ y))
  simp only [Pi.add_apply, pow_zero, one_mul]
  nlinarith

theorem swap (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (ν : Measure (GL (Fin r) 𝕜)) [IsProbabilityMeasure ν] (hae : ∀ᵐ o ∂ν, IsUnitaryGL o)
    (Φ₀ : GL (Fin n) 𝕜 × GL (Fin r) 𝕜 → ℂ) (hΦ₀ : Continuous Φ₀) (φ : 𝓢(Fin r → 𝕜, ℂ)) (G : Og 𝕜 r → ℝ) (M : ℕ)
    (hG : Integrable G (ν.prod (Measure.pi fun _ => μ)))
    (hb : ∀ (y : Fin r → 𝕜) (p : Og 𝕜 r), IsUnitaryGL p.1 → ‖J0 Φ₀ (RankinSelbergDefinitions.col r (-y)) p‖ ≤ (1 + ‖y‖) ^ M * G p) :
    Integrable (fun z : (Fin r → 𝕜) × Og 𝕜 r => φ z.1 * J0 Φ₀ (RankinSelbergDefinitions.col r (-z.1)) z.2) ((Measure.pi fun _ : Fin r => μ).prod (ν.prod (Measure.pi fun _ => μ))) ∧
    ∀ y, Integrable (J0 Φ₀ (RankinSelbergDefinitions.col r (-y))) (ν.prod (Measure.pi fun _ => μ)) := by
  have hc : Continuous fun y : Fin r → 𝕜 => (RankinSelbergDefinitions.col r (-y) : GL (Fin n) 𝕜) := (GeneralLinearForms.Proofs₂.MirabolicExpansionPart1.cont_col (A := 𝕜) (n := n) (l := r)).comp continuous_neg
  have hae' : ∀ᵐ p ∂(ν.prod (Measure.pi fun _ : Fin r => μ)), IsUnitaryGL p.1 := Measure.quasiMeasurePreserving_fst.ae hae
  refine ⟨?_, fun y => ?_⟩
  · refine ((schwartz_integrable_norm_mul_one_add_pow μ φ M).mul_prod hG).mono' ?_ ((Measure.quasiMeasurePreserving_snd.ae hae').mono fun z hz => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      exact (φ.continuous.measurable.comp measurable_fst).mul ((J0_meas Φ₀ hΦ₀).comp ((hc.measurable.comp measurable_fst).prodMk measurable_snd))
    · rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb _ _ hz) (norm_nonneg _)
  · refine (hG.const_mul ((1 + ‖y‖) ^ M)).mono' ?_ (hae'.mono fun p hp => hb y p hp)
    exact ((J0_meas Φ₀ hΦ₀).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

end GeneralLinearForms.Proofs₂.RankinSelbergColumnUnfolding
