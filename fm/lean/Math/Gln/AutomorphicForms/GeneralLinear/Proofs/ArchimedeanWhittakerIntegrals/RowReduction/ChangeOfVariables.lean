import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.RowReduction.ExtensionByZero

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.RowReductionRightSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}

def RowChangeOfVariables (q : 𝕜 × 𝕜 × (Fin l → 𝕜)) : Fin (l + 2) → 𝕜 := Fin.cons q.2.1 (Fin.cons (q.2.1 * q.1) q.2.2 : Fin (l + 1) → 𝕜)

theorem c_cons {n : ℕ} : Continuous fun p : 𝕜 × (Fin n → 𝕜) => (Fin.cons p.1 p.2 : Fin (n + 1) → 𝕜) := by
  refine continuous_pi fun a => ?_
  refine Fin.cases ?_ (fun i => ?_) a
  · simp only [Fin.cons_zero]; exact continuous_fst
  · simp only [Fin.cons_succ]; exact (continuous_apply i).comp continuous_snd

theorem c_Xi : Continuous (RowChangeOfVariables : 𝕜 × 𝕜 × (Fin l → 𝕜) → Fin (l + 2) → 𝕜) := by
  unfold RowChangeOfVariables
  exact c_cons.comp ((continuous_fst.comp continuous_snd).prodMk
    (c_cons.comp (((continuous_fst.comp continuous_snd).mul continuous_fst).prodMk (continuous_snd.comp continuous_snd))))

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem lintegral_pi_succ_eq_cons (μ : Measure 𝕜) [SigmaFinite μ] (n : ℕ) (f : (Fin (n + 1) → 𝕜) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂(Measure.pi fun _ : Fin (n + 1) => μ) = ∫⁻ t, ∫⁻ c, f (Fin.cons t c) ∂(Measure.pi fun _ : Fin n => μ) ∂μ := by
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  rw [← mp.lintegral_comp hf, lintegral_prod (fun a => f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => 𝕜) 0).symm a)) (hf.comp mp.measurable).aemeasurable]
  refine lintegral_congr fun t => lintegral_congr fun c => ?_
  congr 1
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

theorem mapXi (hsc : St_sc) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (l : ℕ) :
    Measure.map RowChangeOfVariables ((μ.prod (μ.prod (Measure.pi fun _ : Fin l => μ))).withDensity fun q => ENNReal.ofReal (md q.2.1)) = Measure.pi fun _ : Fin (l + 2) => μ := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have cmd : Continuous (md : 𝕜 → ℝ) := by unfold md; exact continuous_norm.pow _
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have mX : Measurable (RowChangeOfVariables : 𝕜 × 𝕜 × (Fin l → 𝕜) → Fin (l + 2) → 𝕜) := c_Xi.measurable
  have mρ : Measurable fun q : 𝕜 × 𝕜 × (Fin l → 𝕜) => ENNReal.ofReal (md q.2.1) :=
    ENNReal.measurable_ofReal.comp (cmd.measurable.comp (measurable_fst.comp measurable_snd))
  rw [lintegral_map hf mX, lintegral_withDensity_eq_lintegral_mul _ mρ (show Measurable fun a => f (RowChangeOfVariables a) from hf.comp mX)]
  have mI : Measurable fun q : 𝕜 × 𝕜 × (Fin l → 𝕜) => ((fun q : 𝕜 × 𝕜 × (Fin l → 𝕜) => ENNReal.ofReal (md q.2.1)) * (fun a => f (RowChangeOfVariables a))) q := mρ.mul (hf.comp mX)
  rw [lintegral_prod _ mI.aemeasurable]
  have s1 : ∀ r : 𝕜, ∫⁻ p : 𝕜 × (Fin l → 𝕜), ((fun q : 𝕜 × 𝕜 × (Fin l → 𝕜) => ENNReal.ofReal (md q.2.1)) * (fun a => f (RowChangeOfVariables a))) (r, p) ∂μ.prod (Measure.pi fun _ : Fin l => μ) =
      ∫⁻ t, ENNReal.ofReal (md t) * ∫⁻ y, f (RowChangeOfVariables (r, t, y)) ∂(Measure.pi fun _ : Fin l => μ) ∂μ := fun r => by
    have m1 : Measurable fun p : 𝕜 × (Fin l → 𝕜) => ((fun q : 𝕜 × 𝕜 × (Fin l → 𝕜) => ENNReal.ofReal (md q.2.1)) * (fun a => f (RowChangeOfVariables a))) (r, p) :=
      mI.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ m1.aemeasurable]
    refine lintegral_congr fun t => ?_
    simp only [Pi.mul_apply]
    have m2 : Measurable fun y : Fin l → 𝕜 => f (RowChangeOfVariables (r, t, y)) := hf.comp (mX.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    rw [lintegral_const_mul _ m2]
  simp_rw [s1]
  let g : 𝕜 × 𝕜 → ℝ≥0∞ := fun p => ∫⁻ y, f (Fin.cons p.1 (Fin.cons p.2 y : Fin (l + 1) → 𝕜)) ∂(Measure.pi fun _ : Fin l => μ)
  have mg : Measurable g := by
    have : Measurable fun w : (𝕜 × 𝕜) × (Fin l → 𝕜) => f (Fin.cons w.1.1 (Fin.cons w.1.2 w.2 : Fin (l + 1) → 𝕜)) :=
      hf.comp (c_cons.comp ((continuous_fst.comp continuous_fst).prodMk (c_cons.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))).measurable
    exact this.lintegral_prod_right'
  have s2 : ∀ r t : 𝕜, ∫⁻ y, f (RowChangeOfVariables (r, t, y)) ∂(Measure.pi fun _ : Fin l => μ) = g (t, t * r) := fun r t => rfl
  simp_rw [s2]
  have mh : Measurable fun p : 𝕜 × 𝕜 => ENNReal.ofReal (md p.2) * g (p.2, p.2 * p.1) :=
    (ENNReal.measurable_ofReal.comp (cmd.measurable.comp measurable_snd)).mul (mg.comp (measurable_snd.prodMk (measurable_snd.mul measurable_fst)))
  rw [lintegral_lintegral_swap mh.aemeasurable, lintegral_pi_succ_eq_cons μ (l + 1) f hf]
  have ne0 : ∀ᵐ t ∂μ, t ≠ 0 := compl_mem_ae_iff.2 (measure_singleton (0 : 𝕜))
  refine lintegral_congr_ae ?_
  filter_upwards [ne0] with t ht
  have m3 : Measurable fun x : 𝕜 => g (t, t * x) := mg.comp (measurable_const.prodMk (measurable_const.mul measurable_id))
  have m4 : Measurable fun c : Fin (l + 1) → 𝕜 => f (Fin.cons t c) := hf.comp (c_cons.comp (continuous_const.prodMk continuous_id)).measurable
  rw [lintegral_const_mul _ m3, lintegral_pi_succ_eq_cons μ l _ m4]
  have h := hsc 𝕜 μ hμ t ht
  have mgt : Measurable fun z : 𝕜 => g (t, z) := mg.comp (measurable_const.prodMk measurable_id)
  have e1 : ∫⁻ r, g (t, t * r) ∂μ = ENNReal.ofReal (md t)⁻¹ * ∫⁻ z, g (t, z) ∂μ := by
    rw [← lintegral_map mgt (show Measurable fun r : 𝕜 => t * r from measurable_const.mul measurable_id), h, lintegral_smul_measure]; rfl
  have pt : 0 < md t := by unfold md; exact pow_pos (norm_pos_iff.2 ht) _
  rw [e1, ← mul_assoc, ← ENNReal.ofReal_mul pt.le, mul_inv_cancel₀ pt.ne', ENNReal.ofReal_one, one_mul]

end GeneralLinearForms.Proofs₂.RowReductionRightSide
