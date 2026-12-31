import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.InductionStatements
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

theorem balancedStepOfKostant_holds : ArtinAllFieldsProofs.P3_11.BalancedStepOfKostant := by
  unfold ArtinAllFieldsProofs.P3_11.BalancedStepOfKostant
  intro hCI hLO hPR hPK hLE hLG hME hHW hPB hBL hKG hAJ hAC h1 h2 h0
  exact h0 (h2 (h1 hCI hLO hPR hPK hLE hLG hME hHW hPB) hBL hKG hAJ hAC)

end ArtinAllFieldsProofs.P3_11
