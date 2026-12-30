import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.SwanIntegrand

open MeasureTheory Set
open QuaternionForms QuaternionForms.Ram QuaternionForms.Local QuaternionForms.Local.Fields

namespace GeneralLinearForms.EpsilonFactors₂

theorem herbrandIntegralFormula_holds : HerbrandIntegralFormula := fun p J f hJ hf => by
  have h := isFiltration_ram p
  refine ⟨fun w s => ?_, fun z => ?_⟩
  · have c : Continuous (MulAut.conj w).toMonoidHom := show Continuous (w * · * w⁻¹) by fun_prop
    have e := map_prob (h.compact s) _ c
    rw [show (WeilGroup.ramificationGroup p s).map (MulAut.conj w).toMonoidHom = WeilGroup.ramificationGroup p s from (normal_ram s).conj_smul_eq_self w] at e
    exact (lintegral_map hf c.measurable).symm.trans (by rw [e])
  set R := WeilGroup.ramificationGroup p with hR
  have mono := h.psi_strictMono hJ.1
  have c := (h.continuous_psi hJ.1).measurable
  have sl := h.slope_mono hJ.1
  have e : MeasurePreserving (psi R J) (volume.withDensity fun r => .ofReal ((R r ⊔ J).relIndex (R 0))) volume := ⟨c, .symm (Measure.ext_of_Ioc _ _ fun a b l => by
    obtain ⟨a, rfl⟩ := h.psi_surjective hJ.1 a
    obtain ⟨b, rfl⟩ := h.psi_surjective hJ.1 b
    rw [Measure.map_apply c measurableSet_Ioc, show psi R J ⁻¹' Ioc _ _ = Ioc a b from Set.ext fun _ => and_congr mono.lt_iff_lt mono.le_iff_le,
      withDensity_apply _ measurableSet_Ioc, Real.volume_Ioc, h.psi_sub hJ.1, intervalIntegral.integral_of_le (mono.lt_iff_lt.1 l).le,
      ofReal_integral_eq_lintegral_ofReal sl.intervalIntegrable.1 (.of_forall fun _ => Nat.cast_nonneg _)])⟩
  rw [← e.setLIntegral_comp_preimage measurableSet_Ioi ((Measure.measurable_lintegral hf).fun_comp hJ.filtration.descends.measurable),
    show psi R J ⁻¹' Ioi 1 = Ioi 1 from Set.ext fun r => by simpa [h.psi_start le_rfl] using mono.lt_iff_lt (a := 1),
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ sl.measurable.ennreal_ofReal _ measurableSet_Ioi (by simp), ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun r => ?_
  have k : ∫⁻ τ in J, f τ ∂prob (R r) = ∫⁻ τ, f τ ∂prob (R r) := (lintegral_indicator hJ.1.measurableSet _).symm.trans
    (lintegral_congr_ae ((ae_prob (h.compact r)).mono fun τ m => indicator_apply_eq_self.2 (z τ m.1)))
  simpa [k, h.up_psi hJ.1, ← ram_zero, ← hR] using congr(∫⁻ σ, f σ ∂$(smul_restrict_prob h hJ.1 hJ.le_ram r))

end GeneralLinearForms.EpsilonFactors₂
