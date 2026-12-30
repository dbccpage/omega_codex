import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.Integrality
set_option autoImplicit false
open scoped Classical
noncomputable section
theorem ArtinGalois.Fam.integralityOfCentralAndEigenvalue_holds : ArtinGalois.Fam.IntegralityOfCentralAndEigenvalue := by
  unfold ArtinGalois.Fam.IntegralityOfCentralAndEigenvalue
  intro hcc hev B D φ h1 h2 h3 w hw σw hl cc ϖ χw hc hχ
  exact ⟨hcc B D φ h1 h2 h3 w hw σw hl cc ϖ χw hc hχ, hev B D φ h1 h2 h3 w hw σw hl cc ϖ χw hc hχ⟩
end
