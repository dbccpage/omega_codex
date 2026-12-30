import Gln.AutomorphicForms.GeneralLinear.TwistsAndSmoothing.BoxMeans

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothingBoxMeans
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.TwistsAndSmoothing

variable {k : Type} [Field k] [NumberField k]

abbrev J (k : Type) [Field k] [NumberField k] : Type := Module.Free.ChooseBasisIndex ℤ (𝓞 k)

def co (k : Type) [Field k] [NumberField k] : EE k ≃L[ℝ] (J k → ℝ) :=
  (mixedEmbedding.latticeBasis k).equivFun.toContinuousLinearEquiv

theorem pt_co (z : EE k) : pt (co k z) = z := by
  show ∑ j, ((mixedEmbedding.latticeBasis k).equivFun z) j • mixedEmbedding.latticeBasis k j = z
  exact (mixedEmbedding.latticeBasis k).sum_equivFun z

theorem pt_smul (c : ℝ) (t : J k → ℝ) : pt (c • t) = c • pt t := by
  simp only [pt, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem pt_cont : Continuous (pt (k := k)) := by
  unfold pt
  fun_prop

theorem fd_eq : ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis k) =
    co k ⁻¹' (Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1) := by
  ext z
  simp only [ZSpan.mem_fundamentalDomain, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff]
  rfl

theorem vol_co : ∃ a : ℝ≥0∞, (volume : Measure (EE k)).map (co k) = a • (volume : Measure (J k → ℝ)) := by
  have : ((volume : Measure (EE k)).map (co k)).IsAddHaarMeasure :=
    (co k).isAddHaarMeasure_map _
  refine ⟨(volume : Measure (EE k)).map (co k) (TopologicalSpace.PositiveCompacts.piIcc01 (J k)), ?_⟩
  rw [← addHaarMeasure_eq_volume_pi]
  exact Measure.addHaarMeasure_unique _ _

theorem map_restrict_coordinates_eq_volume_Icc [AdeleTopologyProperties k] (B : AdeleComponentProperties k) (hmu : muA k (D0 k) = 1) (c : ℝ)
    (hc : ((muA k).restrict {x | IsIntegralAdele₂ x}).map pinf = ENNReal.ofReal c • (volume : Measure (EE k))) :
    ((muA k).restrict (D0 k)).map (fun x => co k (pinf x)) = (volume : Measure (J k → ℝ)).restrict (Set.Icc 0 1) := by
  have hpm : Measurable (pinf (k := k)) := B.cont.1.measurable
  have hcm : Measurable (co k) := (co k).continuous.measurable
  have hm : Measurable (fun x : Ad k => co k (pinf x)) := hcm.comp hpm
  set P : Set (J k → ℝ) := Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1 with hP
  have hPm : MeasurableSet P := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  obtain ⟨a, ha⟩ := vol_co (k := k)
  have hD : D0 k = (fun x => co k (pinf x)) ⁻¹' P ∩ {x | IsIntegralAdele₂ x} := by
    ext x
    simp only [D0, fd_eq, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    rfl
  have h1 : ((muA k).restrict (D0 k)).map (fun x => co k (pinf x)) = (ENNReal.ofReal c * a) • (volume : Measure (J k → ℝ)).restrict P := by
    rw [hD, ← Measure.restrict_restrict (hm hPm), ← Measure.restrict_map hm hPm]
    have : ((muA k).restrict {x | IsIntegralAdele₂ x}).map (fun x => co k (pinf x)) = (ENNReal.ofReal c * a) • volume := by
      rw [show (fun x : Ad k => co k (pinf x)) = co k ∘ pinf from rfl, ← Measure.map_map hcm hpm, hc, Measure.map_smul _ hcm.aemeasurable, ha, smul_smul]
    rw [this, Measure.restrict_smul]
  have hvP : (volume : Measure (J k → ℝ)) P = 1 := by
    rw [hP, volume_pi_pi]; simp
  have h2 : ENNReal.ofReal c * a = 1 := by
    have := congrArg (fun μ : Measure (J k → ℝ) => μ Set.univ) h1
    simp only [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hvP, smul_eq_mul, mul_one] at this
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, hmu] at this
    exact this.symm
  rw [h1, h2, one_smul]
  apply Measure.restrict_congr_set
  rw [volume_pi]
  exact Measure.univ_pi_Ico_ae_eq_Icc

end GeneralLinearForms.Proofs₂.SmoothingBoxMeans
