import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.FineChainCapProduct
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
theorem ArtinGalois.FineFundamentalChainCap.labelledCapOfFine_holds : ArtinGalois.FineFundamentalChainCap.LabelledCapOfFine := by
  unfold ArtinGalois.FineFundamentalChainCap.LabelledCapOfFine ArtinGalois.FineFundamentalChainCap.FineFund ArtinGalois.FineFundamentalChainCap.LabelledCapFine ArtinGalois.FundamentalChainEigenclass.LabelledCap
  intro hF hC K _ _ N X o hm c ch L ϑ hS hc hcN hfund hsm hL hcl
  obtain ⟨c₁, ch', h1, h2, h3, h4, h5⟩ := hF K N X o ϑ hS hcl c hc
  obtain ⟨w, b, hb, hF'⟩ := hC K N X o hm c ch L ϑ c₁ ch' hS hc hcN hfund hsm hL hcl h1 h2 h3 h4 h5
  exact ⟨c₁, ch', w, b, h1, h2, h3, h4, h5, hb, hF'⟩
