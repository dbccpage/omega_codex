import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.InducedParameters

namespace GeneralLinearForms.Proofs₂.InductionExtensionField
open NumberField

theorem main : GeneralLinearForms.WhittakerExponentBound.CMFieldQuadraticOverTotallyReal := by
  intro K _ _ _
  exact ⟨maximalRealSubfield K, inferInstance, inferInstance, inferInstance, inferInstance,
    Algebra.IsQuadraticExtension.finrank_eq_two _ K⟩

end GeneralLinearForms.Proofs₂.InductionExtensionField
