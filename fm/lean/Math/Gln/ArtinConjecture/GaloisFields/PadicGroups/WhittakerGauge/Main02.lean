import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerFunctions.Asymptotics
set_option autoImplicit false
namespace ArtinGalois.EllipticWhittakerLocal

theorem uniformWhittakerGaugeOfParts_holds : UniformWhittakerGaugeOfParts := by
  unfold UniformWhittakerGaugeOfParts WGaugeUSt
  intro h1 hrec descentField1 hred x D n σ ψ hc hne hgen hexp W hW
  exact hred x D n W (h1 x D n σ ψ hc hne W hW).1 (hrec x D n σ ψ hc hne hgen hexp W hW)
    (descentField1 x D n σ ψ hc hne hgen hexp W hW)

end ArtinGalois.EllipticWhittakerLocal
