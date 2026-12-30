import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.FormalDegreeBounds
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF
theorem ArtinGalois.EllipticWhittakerLocal.typeDimensionOfBounds_holds : ArtinGalois.EllipticWhittakerLocal.TypeDimensionOfBounds := by
  unfold ArtinGalois.EllipticWhittakerLocal.TypeDimensionOfBounds
  intro hlo hup x n hn
  obtain ⟨c, hc, h1⟩ := hlo x n hn
  obtain ⟨C, hC, h2⟩ := hup x n hn
  exact ⟨c, C, hc, hC, fun e ϖ ψ₀ β L he hϖ hψ hβ hL =>
    ⟨h1 e ϖ ψ₀ β L he hϖ hψ hβ hL, h2 e ϖ ψ₀ β L he hϖ hψ hβ hL⟩⟩
