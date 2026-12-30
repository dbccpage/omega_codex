import Gln.ArtinConjecture.GaloisFields.Statements.CocycleOperator.Eigenvalue
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.HeckeEigenStandardLevel.splitJ_holds : ArtinGalois.HeckeEigenStandardLevel.SplitJ := by
  unfold ArtinGalois.HeckeEigenStandardLevel.SplitJ ArtinGalois.FundamentalChainEigenclass.HasEigenJ
  intro hR hEz hLP hDC hV hS hJ hLabelledCap hComp hDR hPD hCapPoincareDuality hConj hSEx hS0 hCyc1 hCyc2 hS1 hP4 hKZ K _ _ N 𝔣 hN hF hL
  exact hR hConj K N 𝔣 hN hF
    (hJ (hV hEz hLabelledCap hComp hCapPoincareDuality hCyc1 hCyc2 hS1) (hS hLP hDC hS0) hDR hPD hSEx hS0 hS1 hP4 hKZ K N 𝔣 hN hF hL)
