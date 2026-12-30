import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.FormalDegree
import Gln.ArtinConjecture.GaloisFields.PadicGroups.DeepLevelTestFunctions.RankOnePairing
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem ArtinGalois.EllipticWhittakerLocal.formalDegreeOfSupport_holds : ArtinGalois.EllipticWhittakerLocal.FormalDegreeOfSupport := by
  unfold ArtinGalois.EllipticWhittakerLocal.FormalDegreeOfSupport
  intro hF hS
  unfold ArtinGalois.EllipticWhittakerLocal.DeepFormalDegreeBound
  intro F k _ _ _ _ _ G Q m hN hNy
  obtain ⟨c, C, hc, hC, hF'⟩ := hF F k G Q m hN hNy
  refine ⟨c, C, hc, hC, ?_⟩
  intro e ϖ ψ₀ β L σ₁ σ₂ he hϖ hψ hβ hL hI hg hD W₁ h1 W₂ h2 e1 e2 hsupp
  obtain ⟨s1, s2⟩ := hS F k G Q m hN hNy e ϖ ψ₀ β L σ₁ σ₂ he hϖ hψ hβ hL hI hg hD W₁ h1 W₂ h2 e1 e2 hsupp
  obtain ⟨lam, hl1, hl2, Wb₁, hb1, Wb₂, hb2, eb, hid⟩ :=
    hF' e ϖ ψ₀ β L σ₁ σ₂ he hϖ hψ hβ hL hI hg hD W₁ h1 W₂ h2 e1 e2 s1 s2
  exact ⟨lam, ArtinGaloisProofs.a5_dc3.bilinearValue_of_rankOne_pairing hb1 hb2 eb hid, hl1, hl2⟩
