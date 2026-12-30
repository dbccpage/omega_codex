import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.DistinctConstituents
set_option autoImplicit false
open NumberField
noncomputable section
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood ArtinGalois.Par ArtinGalois.FamilyConductorBounds

theorem ArtinGalois.FamilyConductorBounds.entLocalJ_holds : ArtinGalois.FamilyConductorBounds.EntLocalJ := by
  unfold ArtinGalois.FamilyConductorBounds.EntLocalJ ArtinGalois.FamilyConductorBounds.EntLocA ArtinGalois.FamilyConductorBounds.EntLocB ArtinGalois.FamilyConductorBounds.EntLocC ArtinGalois.FamilyConductorBounds.EntLocD
    ArtinGalois.FamilyConductorBounds.EntLocE ArtinGalois.FamilyConductorBounds.EntLocal2
  intro hA hB hC hD hE h1 h2 h3 h4 h5 h6 h7 h8 k k' L K _ _ _ _ hS T Tw hk hd a ε r hL Bv hBv hn hAE
  obtain ⟨J₀, ϑ, qmax, hϑ, eA, hA'⟩ := hA h1 h2 h3 h4 h5 h6 h7 h8 k k' L K hS T Tw hk hd a ε r hL Bv hBv hn hAE
  obtain ⟨κ, eB, hB'⟩ := hB h1 h2 h3 h4 h5 h6 h7 h8 k k' L K hS T Tw hk hd a ε r hL Bv hBv hn hAE
  obtain ⟨Gs, hGs, eC, hC'⟩ := hC h1 h2 h3 h4 h5 h6 h7 h8 k k' L K hS T Tw hk hd a ε r hL Bv hBv hn hAE
  obtain ⟨eD, hD'⟩ := hD h1 h2 h3 h4 h5 h6 h7 h8 k k' L K hS T Tw hk hd a ε r hL Bv hBv hn hAE
  obtain ⟨eE, hE'⟩ := hE h1 h2 h3 h4 h5 h6 h7 h8 k k' L K hS T Tw hk hd a ε r hL Bv hBv hn hAE
  refine ⟨Gs, J₀, ϑ, κ, qmax, hGs, hϑ, max eA (max eB (max eC (max eD eE))), ?_⟩
  intro e he t ht SK m c η SKp hc hBC hf hSKp Φ hΦ hLs
  exact ⟨hA' e (by omega) t ht SK m c η SKp hc hBC hf hSKp Φ hΦ hLs,
    hB' e (by omega) t ht SK m c η SKp hc hBC hf hSKp Φ hΦ hLs,
    hC' e (by omega) t ht SK m c η SKp hc hBC hf hSKp Φ hΦ hLs,
    hD' e (by omega) t ht SK m c η SKp hc hBC hf hSKp Φ hΦ hLs,
    hE' e (by omega) t ht SK m c η SKp hc hBC hf hSKp Φ hΦ hLs⟩
