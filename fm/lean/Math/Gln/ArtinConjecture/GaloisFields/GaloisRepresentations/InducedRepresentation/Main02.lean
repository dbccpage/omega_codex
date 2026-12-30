import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedIrreducibility.AbsolutelyIrreducible
set_option autoImplicit false

theorem ArtinGalois.BNodes19.irreducibleOfConjugatesDistinct_holds : ArtinGalois.BNodes19.IrreducibleOfConjugatesDistinct := by
  unfold ArtinGalois.BNodes19.IrreducibleOfConjugatesDistinct ArtinGalois.BNodes19.AbsolutelyIrreducibleOnRestriction ArtinGalois.BNodes19.ForAllAuxiliaryFieldData
  intro hR hW p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 c hc Pv hPv dW a hIsW tt htt
  exact ⟨ArtinGaloisProofs.InducedMonomialMatrix.irr_r0 hR d9 d10 tt htt, ArtinGaloisProofs.InducedMonomialMatrix.irr_V hW d9 d10 c hc Pv hPv dW a hIsW tt htt⟩
