import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.Convergence.CompactSetBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.TorusIntegral.BoxBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MatrixZetaIntegrals
open GeneralLinearForms.Proofs₂.ReductionIntegrability (box_mul box_mono one_box realIdele_mem_box logNorm_inv_eq_neg)
open GeneralLinearForms.Proofs₂.ReductionTorusIntegral (box_meas)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem measure_affine_preimage_box (B : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) [(muA k).IsAddHaarMeasure]
    (hsc : ∀ a : (Ad k)ˣ, (muA k).map (a.val * ·) = ENNReal.ofReal (Real.exp (-ln a)) • muA k) (s : (Ad k)ˣ) (a : Ad k) :
    muA k {x | (s⁻¹).val * (x - a) ∈ box 1} = ENNReal.ofReal (Real.exp (ln s)) * muA k (box 1) := by
  have e : {x : Ad k | (s⁻¹).val * (x - a) ∈ box 1} = (fun x => x + -a) ⁻¹' (((s⁻¹).val * ·) ⁻¹' box 1) := by
    ext x; simp [sub_eq_add_neg]
  rw [e, measure_preimage_add_right, ← Measure.map_apply (measurable_const_mul _) (box_meas B 1), hsc, logNorm_inv_eq_neg hl, neg_neg]
  rfl

theorem box_pos (B : AdeleComponentProperties k) [(muA k).IsAddHaarMeasure] : 0 < muA k (box 1) := by
  have ho : IsOpen ({x : Ad k | ‖pinf x‖ < 1} ∩ {x | IsIntegralAdele₂ x}) :=
    (isOpen_lt B.cont.1.norm continuous_const).inter B.opn.isOpen
  refine (ho.measure_pos (muA k) ⟨0, by simp, fun v => by simp⟩).trans_le (measure_mono fun x hx => ⟨le_of_lt hx.1, hx.2⟩)

theorem measurable_decayFunction (B : AdeleComponentProperties k) (N : ℕ) (M : (Ad k)ˣ) : Measurable (gz N M) := by
  unfold gz
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (B.opn.isOpen.preimage (continuous_const.mul continuous_id)).measurableSet
  · exact (((continuous_const.add B.cont.1.norm).pow N).measurable).inv

theorem exists_lintegral_decayFunction_lt_top (B : AdeleComponentProperties k) (hmu : ∃ c : ℝ, 0 < c ∧
    ((muA k).restrict {x | IsIntegralAdele₂ x}).map pinf = ENNReal.ofReal c • (volume : Measure (EE k))) :
    ∃ N : ℕ, ∫⁻ a, ENNReal.ofReal (gz N 1 a) ∂muA k < ⊤ := by
  obtain ⟨c, -, hc⟩ := hmu
  refine ⟨Module.finrank ℝ (EE k) + 1, ?_⟩
  set N := Module.finrank ℝ (EE k) + 1 with hN
  have hI : MeasurableSet {x : Ad k | IsIntegralAdele₂ x} := B.opn.isOpen.measurableSet
  have hF : Measurable fun y : EE k => ENNReal.ofReal ((1 + ‖y‖) ^ N)⁻¹ :=
    ((continuous_const.add continuous_norm).pow N).measurable.inv.ennreal_ofReal
  have e1 : ∫⁻ a, ENNReal.ofReal (gz N 1 a) ∂muA k = ∫⁻ a in {x | IsIntegralAdele₂ x}, ENNReal.ofReal ((1 + ‖pinf a‖) ^ N)⁻¹ ∂muA k := by
    rw [← lintegral_indicator hI]
    refine lintegral_congr fun a => ?_
    by_cases h : IsIntegralAdele₂ a
    · rw [Set.indicator_of_mem (show a ∈ {x | IsIntegralAdele₂ x} from h)]; simp [gz, h]
    · rw [Set.indicator_of_notMem (show a ∉ {x | IsIntegralAdele₂ x} from h)]; simp [gz, h]
  have e2 : ∫⁻ a in {x | IsIntegralAdele₂ x}, ENNReal.ofReal ((1 + ‖pinf a‖) ^ N)⁻¹ ∂muA k =
      ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ N)⁻¹ ∂(((muA k).restrict {x | IsIntegralAdele₂ x}).map pinf) :=
    (lintegral_map hF B.cont.1.measurable).symm
  rw [e1, e2, hc, lintegral_smul_measure]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have h3 := (integrable_one_add_norm (E := EE k) (μ := volume) (r := N) (by rw [hN]; push_cast; linarith)).lintegral_lt_top
  refine lt_of_le_of_lt (le_of_eq ?_) h3
  refine lintegral_congr fun y => ?_
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

end GeneralLinearForms.Proofs₂.MatrixZetaConvergence
