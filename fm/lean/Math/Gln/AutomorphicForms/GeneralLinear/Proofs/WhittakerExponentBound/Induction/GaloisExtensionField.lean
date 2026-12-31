import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.PrimeDegreeExtensions

open NumberField

namespace GeneralLinearForms.Proofs₂.InductionGaloisExtensionField

theorem main : GeneralLinearForms.WhittakerExponentBound.CMFieldQuadraticOverTotallyReal → GeneralLinearForms.WhittakerExponentBound.CMFieldGaloisOverTotallyReal := by
  intro h K _ _ _
  obtain ⟨k, i1, i2, i3, i4, hf⟩ := h K
  haveI : Algebra.IsQuadraticExtension k K := ⟨hf⟩
  exact ⟨k, i1, i2, i3, i4, Algebra.IsQuadraticExtension.isGalois k K, hf⟩

end GeneralLinearForms.Proofs₂.InductionGaloisExtensionField
