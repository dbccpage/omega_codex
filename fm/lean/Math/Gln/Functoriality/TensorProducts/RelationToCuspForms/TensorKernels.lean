import Gln.Functoriality.TensorProducts.RelationToCuspForms.TensorBumps
import Gln.Functoriality.TensorProducts.RelationToCuspForms.Statement
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.QuotientMeasures
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.TensorBumps
theorem integral_prod_eq_const_mul_prod_integral {L₁ L₂ ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [Group L₁] [Group L₂] [TopologicalSpace L₁] [TopologicalSpace L₂]
    [IsTopologicalGroup L₁] [IsTopologicalGroup L₂] [LocallyCompactSpace L₁] [LocallyCompactSpace L₂]
    [SecondCountableTopology L₁] [SecondCountableTopology L₂] [MeasurableSpace L₁] [MeasurableSpace L₂] [BorelSpace L₁] [BorelSpace L₂]
    (μ₁ : Measure L₁) (μ₂ : Measure L₂) [μ₁.IsHaarMeasure] [μ₂.IsHaarMeasure]
    {mm : MeasurableSpace ((ι₁ → L₁) × (ι₂ → L₂))} (hb : @BorelSpace _ _ mm) (ν : @Measure _ mm) (hν : @Measure.IsHaarMeasure _ _ _ mm ν) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (F : ι₁ → L₁ → ℂ) (F' : ι₂ → L₂ → ℂ),
      ∫ x, (∏ w, F w (x.1 w)) * ∏ w, F' w (x.2 w) ∂ν = c * ((∏ w, ∫ y, F w y ∂μ₁) * ∏ w, ∫ y, F' w y ∂μ₂) := by
  obtain rfl := ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.QuotientMeasureComparison.borel_eq (A := ι₁ → L₁) (B := ι₂ → L₂) (mA := MeasurableSpace.pi) (mB := MeasurableSpace.pi) hb
  have e := Measure.isMulLeftInvariant_eq_smul ν ((Measure.pi fun _ : ι₁ => μ₁).prod (Measure.pi fun _ : ι₂ => μ₂))
  have pos := Measure.haarScalarFactor_pos_of_isHaarMeasure ν ((Measure.pi fun _ : ι₁ => μ₁).prod (Measure.pi fun _ : ι₂ => μ₂))
  generalize Measure.haarScalarFactor ν ((Measure.pi fun _ : ι₁ => μ₁).prod (Measure.pi fun _ : ι₂ => μ₂)) = c at e pos
  refine ⟨((c : ℝ) : ℂ), by exact_mod_cast pos.ne', fun F F' => ?_⟩
  rw [e, integral_smul_nnreal_measure, integral_prod_mul (fun y : ι₁ → L₁ => ∏ w, F w (y w)) (fun y : ι₂ → L₂ => ∏ w, F' w (y w)),
    integral_fintype_prod_eq_prod, integral_fintype_prod_eq_prod, NNReal.smul_def, Complex.real_smul]
end FontaineMazurTheory.Z.TensorBumps
namespace FontaineMazurTheory.Z
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections RankinSelbergTheory
set_option synthInstance.maxHeartbeats 200000 in
theorem tensorKernelsAndBumps_holds : TensorKernelsAndBumps := by
  intro K _ _ m ν hν
  refine ⟨?_, fun E x h h' x0 a b => TensorBumps.exists_tensorBump_integral_ne_zero ν E x h h' x0 a b⟩
  have h1 : (μG ℝ m).IsHaarMeasure := by unfold μG; infer_instance
  have h2 : (μG ℂ m).IsHaarMeasure := by unfold μG; infer_instance
  obtain ⟨c, c0, hc⟩ := TensorBumps.integral_prod_eq_const_mul_prod_integral (ι₁ := RP K) (ι₂ := CP K) (μG ℝ m) (μG ℂ m) RankinSelbergTheory.giBorel ν hν
  refine ⟨c, c0, fun κ F κ' F' g _ _ => ?_⟩
  refine Eq.trans ?_ (hc (fun w y => κ w y * F w (g.1 w * y)) fun w y => κ' w y * F' w (g.2 w * y))
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [archimedeanPureTensor, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, Finset.prod_mul_distrib]
  ring
end FontaineMazurTheory.Z
