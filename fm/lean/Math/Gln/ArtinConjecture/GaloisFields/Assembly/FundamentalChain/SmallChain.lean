import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.Realisation
set_option autoImplicit false
open ArtinGalois.Z

theorem ArtinGalois.FundamentalChainRealization.smallFundJ_holds : ArtinGalois.FundamentalChainRealization.SmallFundJ := by
  unfold ArtinGalois.FundamentalChainRealization.SmallFundJ
  intro hG hC hO hT hR hU
  unfold ArtinGalois.FundamentalChainRealization.SmallFund
  intro K _ _ N X o hS
  obtain ⟨c₀, hc0, H⟩ := hG hT K N X o hS
  refine ⟨c₀, hc0, fun c hc hc' => ?_⟩
  obtain ⟨T, R, hd⟩ := H c hc hc'
  obtain ⟨ch, hsub, hs, hf, hcov⟩ := hC hO K N X o c T R hS hc hd
  refine ⟨ch, ⟨hs, hR K N X c ch hf, hU K N X o c ch hS hc hs hcov⟩, fun σ hσ => ?_⟩
  obtain ⟨-, hRT, -, -, -, -, hsm, -⟩ := hd
  exact hsm σ (hRT (hsub hσ))
