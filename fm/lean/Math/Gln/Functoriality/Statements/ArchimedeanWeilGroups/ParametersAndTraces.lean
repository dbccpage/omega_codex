import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Traces
noncomputable section
namespace ArchimedeanWeilGroup
open ArchimedeanWeilGroup.ParameterAlgebra ArchimedeanWeilGroup.ParameterTraces₂ ArchimedeanWeilGroup.ParameterTraces
theorem w5 : W5 :=
  ⟨fun φ ψ x _ => trR_tenR_eq_mul φ ψ x, fun φ ψ x h => trC_tenC_eq_mul φ ψ x h, eq_of_complexTrace_eq, eq_of_realTrace_eq, realTrace_add, complexTrace_add₂, realTrace_zero, complexTrace_zero₂,
    realTrace_shift, fun s φ x h => complexTrace_shift s φ x h, res_ind, weilInduction_conj, conj_resRC, fun φ x h => realTrace_weilInduction_of_not_inC φ x h, tensor_weilInduction, resRC_tenR, conj_tensorComplexParameter₂,
    realTrace_one_eq_dim, complexTrace_one_eq_card, card_res, trR_artR⟩
end ArchimedeanWeilGroup
end
