import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.InducingCharacter
set_option autoImplicit false
namespace ArtinGalois.EllipticWhittakerLocal
theorem e3Join_holds : ArtinGalois.EllipticWhittakerLocal.E3Join := by
  unfold ArtinGalois.EllipticWhittakerLocal.E3Join
  intro h1 h2 a εf rr hL hA hS hN x y n e σ j χ ϖ p1 p2 p3 p4 p5 p6 p7 p8 ϖ' hu
  exact ⟨(h1 a εf rr hL hA hS hN x y n e σ j χ ϖ p1 p2 p3 p4 p5 p6 p7 p8 ϖ' hu).1,
    (h1 a εf rr hL hA hS hN x y n e σ j χ ϖ p1 p2 p3 p4 p5 p6 p7 p8 ϖ' hu).2,
    h2 a εf rr hL hA hS hN x y n e σ j χ ϖ p1 p2 p3 p4 p5 p6 p7 p8 ϖ' hu⟩
end ArtinGalois.EllipticWhittakerLocal
