import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.Main
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Majorants
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.FactoredVectors

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerIntegralConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.LastRowIntegrationFormula

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}

lemma norm_inner_integrand_mul_le (A B : GL (Fin m) 𝕜 → ℂ) (C : ℝ) (hB : ∀ x, ‖B x‖ ≤ C) (o : GL (Fin m) 𝕜) (t : Fin m → 𝕜) :
    ‖inI (fun x => A x * B x) o t‖ ≤ C * ‖inI A o t‖ := by
  unfold inI
  split_ifs with h
  · rw [norm_mul, norm_mul, norm_mul]
    calc _ = ‖B (dg (fun i => Units.mk0 _ (h i)) * o)‖ * (‖A (dg (fun i => Units.mk0 _ (h i)) * o)‖ * ‖∏ i : Fin m, mp (t i) (2 * i.val - m)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hB _) (by positivity)
  · simp

lemma bn1 : HasEntriesBoundedBy 1 (1 : GL (Fin m) 𝕜) := by
  intro a b
  have : ‖(1 : Matrix (Fin m) (Fin m) 𝕜) a b‖ ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  exact ⟨this, this⟩

lemma cont_up (h : m ≤ n) : Continuous (up h : GL (Fin m) 𝕜 → GL (Fin n) 𝕜) := by
  unfold up
  refine Continuous.units_map _ ?_
  show Continuous fun g : Matrix (Fin m) (Fin m) 𝕜 => (1 + inc 𝕜 n m * (g - 1) * (inc 𝕜 n m)ᵀ : Matrix (Fin n) (Fin n) 𝕜)
  exact continuous_const.add ((continuous_const.matrix_mul (continuous_id.sub continuous_const)).matrix_mul continuous_const)

lemma continuous_last_row : Continuous (ArchimedeanWhittaker.lastRow₃ : GL (Fin m) 𝕜 → Fin m → 𝕜) := by
  unfold ArchimedeanWhittaker.lastRow₃
  refine continuous_pi fun b => continuous_finsetSum _ fun a _ => ?_
  split_ifs
  · exact Units.continuous_val.matrix_elem a b
  · exact continuous_const

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma measurable_archZetaIntegrand_mul_last_row (hc : Continuous (md : 𝕜 → ℝ)) (h : m ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin m) 𝕜 → ℂ) (Φ : (Fin m → 𝕜) → ℂ)
    (hW : Continuous W) (hW' : Continuous W') (hΦ : Continuous Φ) (s : ℂ) : Measurable fun x => archZetaIntegrand h W W' s x * Φ (ArchimedeanWhittaker.lastRow₃ x) := by
  unfold archZetaIntegrand mp
  refine (((hW.comp (cont_up h)).measurable.mul hW'.measurable).mul ?_).mul (hΦ.comp continuous_last_row).measurable
  exact Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp (Real.measurable_log.comp (measurable_md_det hc))))

theorem dom (hch : ModulusCharacterKernelRules) (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (ν : Measure (GL (Fin m) 𝕜)) (hν : NuK ν) (F : GL (Fin m) 𝕜 → ℂ) (hF : Measurable F)
    (G : GL (Fin m) 𝕜 × (Fin m → 𝕜) → ℝ) (hG : Integrable G (ν.prod (Measure.pi fun _ => μ)))
    (h : ∀ p, IsUnitaryGL p.1 → (∀ i, p.2 i ≠ 0) → ‖inI F p.1 p.2‖ ≤ G p) : INi μ ν F := by
  obtain ⟨-, hpos, hcont, -⟩ := hch 𝕜
  have := hν.1
  have a1 : (fun p : GL (Fin m) 𝕜 × (Fin m → 𝕜) => inI F p.1 p.2) =ᵐ[ν.prod (Measure.pi fun _ => μ)] fun p => w1 p • F (φ1 p) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_ne μ m)] with p hp
    exact inner_integrand_eq_weight_smul hpos F p.1 hp
  unfold INi
  refine hG.mono' (AEStronglyMeasurable.congr ((meas_w1 hcont).smul (hF.comp meas_φ1)).aestronglyMeasurable a1.symm) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hν.2.1, Measure.quasiMeasurePreserving_snd.ae (ae_ne μ m)] with p h1 h2
  exact h p h1 h2

theorem caseLt (hmj : ZetaMajorantFarRight) (hch : ModulusCharacterKernelRules) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (h : m < n) (ν : Measure (GL (Fin m) 𝕜)) (hν : NuK ν)
    (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin m) 𝕜 → ℂ) (Φ : (Fin m → 𝕜) → ℂ) (hW : IsWhittakerTypeWithGauges 1 W) (hW' : IsWhittakerTypeWithGauges (-1) W') (hΦ : Continuous Φ)
    (C : ℝ) (hC : ∀ y, ‖Φ y‖ ≤ C) : ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → INi μ ν fun x => archZetaIntegrand h.le W W' s x * Φ (ArchimedeanWhittaker.lastRow₃ x) := by
  obtain ⟨hWc, hWe, r₀, B₀, M₀, hWg⟩ := hW
  obtain ⟨hWc', hWe', r₁, B₁, M₁, hWg'⟩ := hW'
  obtain ⟨σ, H⟩ := hmj 𝕜 μ hμ n m h ν hν r₀ r₁ B₀ B₁ M₀ M₁
  refine ⟨σ, fun s hs => ?_⟩
  obtain ⟨G, M, hG, hb⟩ := H 1 s.re s.re hs
  have hb' := hb W W' ⟨hWc, hWe, hWg⟩ ⟨hWc', hWe', hWg'⟩ 1 1 1 s le_rfl bn1 bn1 le_rfl le_rfl
  simp only [mul_one, one_pow, one_mul] at hb'
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine dom hch μ ν hν _ (measurable_archZetaIntegrand_mul_last_row (hch 𝕜).2.2.1 h.le W W' Φ hWc hWc' hΦ s) (fun p => C * G p) (hG.const_mul C) fun p hp _ => ?_
  exact (norm_inner_integrand_mul_le _ _ C (fun x => hC _) p.1 p.2).trans (mul_le_mul_of_nonneg_left (hb' p hp) C0)

end GeneralLinearForms.Proofs₂.WhittakerIntegralConvergence
