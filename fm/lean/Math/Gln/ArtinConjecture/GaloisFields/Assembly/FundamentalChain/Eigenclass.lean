import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.EigenclassDecomposition
set_option autoImplicit false

theorem ArtinGalois.FundamentalChainEigenclass.fundEigenJ_holds : ArtinGalois.FundamentalChainEigenclass.FundEigenJ := by
  unfold ArtinGalois.FundamentalChainEigenclass.FundEigenJ
  intro hR hH h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  unfold ArtinSoluble.L.Op.FundEigen
  intro K _ _ N hN
  obtain ⟨F, hF, hL⟩ := hR K N hN
  exact ⟨F, hF, hH h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 K N F hN hF hL⟩
