import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Ideles.LogNormPositiveReals

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleLogNorm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → GeneralLinearForms.AdelicAnalysis.St_bas → GeneralLinearForms.AdelicAnalysis.AllIdeleLogNormProperties := by
  intro _ hB k _ _
  have hb := hB k
  exact
    { mul := ideleLogNorm_mul hb
      cont := continuous_ideleLogNorm hb
      rat := ln_principal_idele_eq_zero hb
      zr := fun x => ⟨ideleLogNorm_positiveRealIdele hb x, pinf_zr_eq_algebraMap_exp hb x, pv_zr_eq_one hb x⟩
      zr' := ⟨continuous_zr hb, positiveRealIdele_add⟩
      fin := fun a S h1 h2 => ideleLogNorm_eq_sum_log_norm a S h1 h2
      le := fun a C h => logNorm_le_finrank_mul_log_of_mem_box hb a C h }

end GeneralLinearForms.Proofs₂.IdeleLogNorm
