import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
import Gln.AnabelianGeometry.HilbertianFields.Proofs.AssociatedPrimeAbsoluteValues
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs

theorem rootlessHilbertianNoetherianNormalDomain_of_twoGeneratedIdeals (kl : HilbertianFields.RootlessHilbertianOfTwoGeneratedIdeals) (dv : HilbertianFields.AssociatedPrimeDiscreteValuationRing) (ad : HilbertianFields.AdicAbsoluteValueExists) : HilbertianFields.RootlessHilbertianNoetherianNormalDomain := by
  intro R _ _ _ _ hd
  obtain ⟨J, _, _, v, x, x0, h1, h2, h3⟩ := NoetherianNormalDomain.exists_absoluteValues_principal_of_not_krullDimLE_one hd fun s b Q p s0 h => by
    have := dv R s b Q s0 h
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime Q)
    obtain ⟨w, a, c, d⟩ := ad _ π hπ.prime fun z hz => by
      by_contra z0
      obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit hπ.not_isUnit z0
      exact hn (hz _)
    exact NoetherianNormalDomain.exists_readsDivisibilityAt_of_discreteValuationRing Q hπ w a c d
  exact kl R R (FractionRing R) J (RingHom.id R) v x Function.injective_id x0 h1 h2 h3

end HilbertianFields.HilbertianProofs
