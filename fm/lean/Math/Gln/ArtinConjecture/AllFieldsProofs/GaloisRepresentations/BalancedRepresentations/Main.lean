import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.RelativeCharacterStatements
set_option autoImplicit false
namespace ArtinAllFieldsProofs.P3_11

theorem irreducibleBalancedGaloisChar_of (h1 : GaloisCharChebotarev) (h2 : GaloisCharFiniteOrder) (h3 : BalancedOfPadicAvatars) : IrreducibleBalancedGaloisChar := by
  intro p _ ι K _ N r hR hI c hc
  exact h3 p ι K N r hR (fun a ψ hψ hf => h2 p K N r hR hI a ψ hψ (h1 p K N r hR a ψ hψ hf)) c hc

end ArtinAllFieldsProofs.P3_11
