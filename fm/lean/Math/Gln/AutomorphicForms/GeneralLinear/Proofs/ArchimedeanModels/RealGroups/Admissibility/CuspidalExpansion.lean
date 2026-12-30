import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.JointContinuity

namespace GeneralLinearForms.Proofs₂.AdmissibilityCuspidalExpansion
open GeneralLinearForms.ArchimedeanModels

theorem main : GeneralLinearForms.MirabolicExpansion.CoefficientFourierRelation → GeneralLinearForms.AdelicAnalysis.St_cusp → ClassWhittakerCoefficientNonzero := by
  intro co4 cusp k _ _ _ _ f c hc w hw
  obtain ⟨hcf, _⟩ := hw
  have hw0 : w ≠ 0 := by
    intro h
    apply hcf.ne
    rw [h]; rfl
  exact Function.ne_iff.1 ((co4 k f.n c w hc ((cusp k f.n w).1 hcf)).2 hw0)

end GeneralLinearForms.Proofs₂.AdmissibilityCuspidalExpansion
