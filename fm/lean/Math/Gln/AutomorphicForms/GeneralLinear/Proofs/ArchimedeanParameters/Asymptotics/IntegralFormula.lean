import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Asymptotics.Exponent

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTorusAsymptotics
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.ModulusPowerProductNorm GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma continuous_of_continuous_uncurry₂ {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X] (Φ : Y → X → ℂ) (h : Continuous (Function.uncurry Φ)) (y : Y) :
    Continuous (Φ y) := h.comp (continuous_const.prodMk continuous_id)

lemma sup00 : sup 0 (nN (sc (n := n) (0 : 𝕜) 0)) = 0 := by
  unfold sup
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with h
  · have hab : a < b := by rw [Fin.lt_def]; omega
    rw [nN_val]; unfold UpperUnitriangularMatrix₂
    rw [if_neg hab.ne, dif_pos hab]
    simp [sc]
  · rfl

def gg (c : 𝕜) (v : {p : Fin n × Fin n // p.1 < p.2} → 𝕜) : ℂ := ek (-(c * sup 0 (nN (sc 0 v))))

lemma continuous_gg₂ (c : 𝕜) : Continuous (gg (n := n) c) := by
  unfold gg
  refine continuous_addChar.comp (continuous_const.mul (sup_cont.comp (nN_cont.comp ?_))).neg
  unfold sc
  exact continuous_pi fun p => continuous_const.mul (continuous_apply p)

lemma gg0 (c : 𝕜) : gg (n := n) c 0 = 1 := by
  unfold gg; rw [sup00]; simp [ek]

lemma exists_gg_pos_of_norm_lt (c : 𝕜) : ∃ δ : ℝ, 0 < δ ∧ ∀ v, ‖v‖ < δ → 0 < (gg (n := n) c v).re := by
  have h : ∀ᶠ v in 𝓝 (0 : {p : Fin n × Fin n // p.1 < p.2} → 𝕜), 0 < (gg (n := n) c v).re :=
    ContinuousAt.eventually_lt continuousAt_const (Complex.continuous_re.comp (continuous_gg₂ c)).continuousAt (by simp [gg0])
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨δ, hδ, fun v hv => H (by simpa using hv)⟩

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem form (hsc : St_sc) (hch : ModulusCharacterKernelRules) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (m : ℕ) (c : 𝕜) (L : List CharacterEntry)
    (hl : IsLam (n := m + 1) μ c (lam μ c)) (f : GL (Fin (m + 1)) 𝕜 → ℂ) (hf : f ∈ NormalisedPrincipalSeries L) (t : 𝕜ˣ) (η : GL (Fin (m + 1)) 𝕜)
    (K : Set ({p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2} → 𝕜)) (hK : IsCompact K) (h0 : ∀ v ∉ K, f (wl (m + 1) * nN v * η) = 0) :
    ‖Wf μ c L f (blockScalarDiagonal 1 t * η)‖ = md t.val ^ ((L.getD m 0).2.re + (((m + 1 : ℕ) : ℝ) - 1) / 2) *
      ‖∫ v, ScaledJacquetIntegrand c f (t.val, η) v ∂(Measure.pi fun _ => μ)‖ := by
  have := hμ
  have fc := f_cont f hf.1
  have Hc : Continuous (ScaledJacquetIntegrand c f (t.val, η)) := continuous_of_continuous_uncurry₂ (ScaledJacquetIntegrand c f) (continuous_uncurry_Ph c f fc) _
  have Hi : Integrable (ScaledJacquetIntegrand c f (t.val, η)) (Measure.pi fun _ => μ) :=
    Hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun v hv => by unfold ScaledJacquetIntegrand; rw [h0 v hv, zero_mul])
  obtain ⟨Hi2, i2⟩ := chg hsc μ hμ (cf (n := m + 1) (T1 t)) (cf0 _) _ Hc Hi
  have key : (fun u => (fun y => f (y * (blockScalarDiagonal 1 t * η))) (wl (m + 1) * nN u) * ek (-(c * sup 0 (nN u)))) =
      fun u => PP (n := m + 1) L (T1 t) * ScaledJacquetIntegrand c f (t.val, η) (fun p => cf (T1 t) p * u p) := funext fun u => pt c L f hf t η u
  have h := hl.int L _ (GeneralLinearForms.Proofs₂.ParameterOrderOfZero.right_translate_mem_induced hf (blockScalarDiagonal 1 t * η)) (by rw [key]; exact Hi2.const_mul _)
  have h' : UnipotentIntegral₂ μ (fun y => (fun y => f (y * (blockScalarDiagonal 1 t * η))) (wl (m + 1) * y) * ek (-(c * sup 0 y))) =
      ∫ u, PP (n := m + 1) L (T1 t) * ScaledJacquetIntegrand c f (t.val, η) (fun p => cf (T1 t) p * u p) ∂(Measure.pi fun _ => μ) :=
    congrArg (fun F : ({p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2} → 𝕜) → ℂ => ∫ u, F u ∂(Measure.pi fun _ => μ)) key
  have h2 : Wf μ c L f (blockScalarDiagonal 1 t * η) = _ := h.trans h'
  rw [h2, integral_const_mul, i2, norm_mul, norm_smul, ← mul_assoc, Real.norm_of_nonneg ENNReal.toReal_nonneg, expo hch]

end GeneralLinearForms.Proofs₂.WhittakerTorusAsymptotics
