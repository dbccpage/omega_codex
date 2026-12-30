import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.FixedFields
set_option autoImplicit false
namespace ArtinGalois.CyclotomicTiltDescent
def Gap178j : Prop := (∀ (q : ℕ) [Fact q.Prime], @GammaSubOneOrderAndInverse q _) → ∀ (q : ℕ) [Fact q.Prime], @Gap178 q _
end ArtinGalois.CyclotomicTiltDescent
