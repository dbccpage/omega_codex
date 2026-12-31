import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.QuotientMeasure.MeasurableRepresentatives

open Filter Topology

namespace GeneralLinearForms.Proofs₂.QuotientFundamentalDomain

theorem main : GeneralLinearForms.ReductionTheory.St_fd := by
  intro H _ _ _ _ _ _ Γ hU
  have ex := exists_fd Γ hU
  have e : GeneralLinearForms.RankinSelbergDefinitions.fd Γ = ex.choose := by
    unfold GeneralLinearForms.RankinSelbergDefinitions.fd; rw [dif_pos ex]
  rw [e]
  exact ex.choose_spec

end GeneralLinearForms.Proofs₂.QuotientFundamentalDomain
