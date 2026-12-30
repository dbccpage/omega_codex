import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.FirstRow.ProductMeasureMap

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.FirstRowChangeOfVariables₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem integral_block_change_of_variables {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure] (m : ℕ)
    (L1 : ∀ g : Matrix (Fin m) (Fin m) K, g.det ≠ 0 → (Measure.pi fun _ : Fin m => μ).map (g *ᵥ ·) = ENNReal.ofReal ‖g.det‖⁻¹ • Measure.pi fun _ => μ)
    (L2 : ∀ᵐ x ∂muM μ m m, IsUnit (of x))
    (h1 : MeasurePreserving (fun p : (K × (Fin m → K)) × ((Fin m → K) × Mx m K) => bk p.1.1 p.1.2 p.2.1 p.2.2)
      ((μ.prod (Measure.pi fun _ => μ)).prod ((Measure.pi fun _ => μ).prod (muM μ m m))) (muM μ (m + 1) (m + 1)))
    (F : Mx (m + 1) K → ℂ) (hF : Integrable F (muM μ (m + 1) (m + 1))) :
    Integrable (fun p : (K × Mx m K) × ((Fin m → K) × (Fin m → K)) =>
      (‖(of p.1.2).det‖ : ℂ) * F (bk (p.1.1 + p.2.2 ⬝ᵥ p.2.1) p.2.2 (of p.1.2 *ᵥ p.2.1) p.1.2)) ((μ.prod (muM μ m m)).prod ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ))) ∧
    ∫ x, F x ∂muM μ (m + 1) (m + 1) = ∫ p : (K × Mx m K) × ((Fin m → K) × (Fin m → K)),
      (‖(of p.1.2).det‖ : ℂ) * F (bk (p.1.1 + p.2.2 ⬝ᵥ p.2.1) p.2.2 (of p.1.2 *ᵥ p.2.1) p.1.2) ∂((μ.prod (muM μ m m)).prod ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ))) := by
  haveI : SigmaFinite (muM μ m m) := by unfold muM; infer_instance
  have c1 : Continuous fun x : Mx m K => (of x).det := Continuous.matrix_det (A := fun x : Mx m K => of x) continuous_id
  have hdn : Measurable fun x : Mx m K => ‖(of x).det‖₊ := (continuous_nnnorm.comp c1).measurable
  have c2 : Continuous fun p : Mx m K × (Fin m → K) => of p.1 *ᵥ p.2 := Continuous.matrix_mulVec (A := fun p : Mx m K × (Fin m → K) => of p.1) continuous_fst continuous_snd
  have hT : Measurable fun p : Mx m K × (Fin m → K) => of p.1 *ᵥ p.2 := c2.measurable
  have hφ : Measurable fun p : (Fin m → K) × (Fin m → K) => p.2 ⬝ᵥ p.1 := (Continuous.dotProduct continuous_snd continuous_fst).measurable
  have h : ∀ᵐ x ∂muM μ m m, ∀ g : (Fin m → K) → ℝ≥0∞, Measurable g →
      ∫⁻ w, g w ∂(Measure.pi fun _ : Fin m => μ) = (‖(of x).det‖₊ : ℝ≥0∞) * ∫⁻ w, g (of x *ᵥ w) ∂(Measure.pi fun _ : Fin m => μ) := by
    filter_upwards [L2] with x hx g hg
    have hdet : (of x).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hx).ne_zero
    have e := L1 (of x) hdet
    have mT : Measurable fun w : Fin m → K => of x *ᵥ w := hT.comp (measurable_const.prodMk measurable_id)
    have e2 : ∫⁻ w, g (of x *ᵥ w) ∂(Measure.pi fun _ : Fin m => μ) = ENNReal.ofReal ‖(of x).det‖⁻¹ * ∫⁻ w, g w ∂(Measure.pi fun _ : Fin m => μ) := by
      rw [← lintegral_map hg mT, e, lintegral_smul_measure]; rfl
    have e3 : (‖(of x).det‖₊ : ℝ≥0∞) * ENNReal.ofReal ‖(of x).det‖⁻¹ = 1 := by
      rw [ENNReal.ofReal_inv_of_pos (norm_pos_iff.2 hdet), ofReal_norm_eq_enorm, enorm_eq_nnnorm]
      exact ENNReal.mul_inv_cancel (by simpa using hdet) ENNReal.coe_ne_top
    rw [e2, ← mul_assoc, e3, one_mul]
  obtain ⟨hΦ, hmap⟩ := comb μ (muM μ m m) (Measure.pi fun _ : Fin m => μ) (Measure.pi fun _ : Fin m => μ) h1 (fun x => (‖(of x).det‖₊ : ℝ≥0∞)) hdn.coe_nnreal_ennreal
    (fun x u => of x *ᵥ u) hT h (fun u r => r ⬝ᵥ u) hφ
  have hdn' : Measurable fun p : (K × Mx m K) × ((Fin m → K) × (Fin m → K)) => ‖(of p.1.2).det‖₊ := hdn.comp (measurable_snd.comp measurable_fst)
  have hF' := hF
  rw [← hmap] at hF'
  have i1 := (integrable_map_measure hF'.aestronglyMeasurable hΦ.aemeasurable).1 hF'
  have i2 := (integrable_withDensity_iff_integrable_smul hdn').1 i1
  have es : ∀ p : (K × Mx m K) × ((Fin m → K) × (Fin m → K)),
      ‖(of p.1.2).det‖₊ • (F ∘ fun p : (K × Mx m K) × ((Fin m → K) × (Fin m → K)) => bk (p.1.1 + p.2.2 ⬝ᵥ p.2.1) p.2.2 (of p.1.2 *ᵥ p.2.1) p.1.2) p =
        (‖(of p.1.2).det‖ : ℂ) * F (bk (p.1.1 + p.2.2 ⬝ᵥ p.2.1) p.2.2 (of p.1.2 *ᵥ p.2.1) p.1.2) := by
    intro p
    rw [NNReal.smul_def, coe_nnnorm, Complex.real_smul]; rfl
  refine ⟨(integrable_congr (Filter.Eventually.of_forall es)).1 i2, ?_⟩
  conv_lhs => rw [← hmap]
  rw [integral_map hΦ.aemeasurable hF'.aestronglyMeasurable, integral_withDensity_eq_integral_smul hdn']
  exact integral_congr_ae (Filter.Eventually.of_forall es)

theorem main : GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → BlockDecompositionMeasurePreserving → FirstRowChangeOfVariables := by
  intro hlc hl2 hlin h1 k _ _ v μ _ m F hF
  haveI : ProperSpace (v.adicCompletion k) := (hlc k v).1
  have L := hlin (v.adicCompletion k) μ (KO v) (TsF _) (hl2 k v μ inferInstance)
  exact integral_block_change_of_variables μ m (fun g hg => by convert L.1 (Fin m) g (by convert hg)) (L.2 m m).1 (h1 k v μ m) F hF

end GeneralLinearForms.Proofs₂.FirstRowChangeOfVariables₂
