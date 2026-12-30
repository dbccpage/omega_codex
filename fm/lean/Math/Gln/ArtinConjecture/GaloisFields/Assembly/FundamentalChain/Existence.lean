import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.TriangulationAndUnfolding
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.FundamentalChainSplit

theorem fundamentalChain_of_parts_holds : ArtinGalois.FundamentalChainSplit.FundamentalChainOfTriangulation := by
  unfold ArtinGalois.FundamentalChainSplit.FundamentalChainOfTriangulation
  intro hT hU hR K _ _ N X o hS
  obtain ⟨c₀, h0, h⟩ := hT K N X o hS
  refine ⟨c₀, h0, fun c hc hc0 => ?_⟩
  obtain ⟨ch, h1, h2, h3⟩ := h c hc hc0
  exact ⟨ch, h1, hR K N X c ch h2, hU K N X o c ch hS hc h1 h3⟩

end ArtinGalois.FundamentalChainSplit
