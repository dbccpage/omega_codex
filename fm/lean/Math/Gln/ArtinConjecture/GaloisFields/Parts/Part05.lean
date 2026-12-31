import Gln.ArtinConjecture.GaloisFields.Parts.Part06
import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.SimplePointsOpen
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinGalois.Fam

theorem ArtinGalois.Fam.DescentMinimalPrime.oldPointSimpleIntegral_holds : ArtinGalois.Fam.DescentMinimalPrime.OldPointSimpleIntegral := by
  unfold ArtinGalois.Fam.DescentMinimalPrime.OldPointSimpleIntegral
  intro _ hU hI _ hS _ B D c A φ0 _ K1 _ h1 h' _ φ1 _ hhp _ H C hC χ1 y hχ hy
  exact ⟨ArtinGaloisProofs.OldPointSimple.simple_of_isConstantSequenceLimitPoint C hU.occurringPointsClosed₂ hU.f72 hS hC hχ hy,
    fun t => ArtinGaloisProofs.OldPointSimple.oldform_point_mem_integers hI hS C hC hχ hy hhp t⟩

theorem ArtinGalois.Fam.DescentMinimalPrime.pOpen_holds : ArtinGalois.Fam.DescentMinimalPrime.SimplePointsFormNeighbourhood := by
  unfold ArtinGalois.Fam.DescentMinimalPrime.SimplePointsFormNeighbourhood
  intro _ hU _ hS h63 _ B D2 c φ2 𝔊2 _ _ T2 x2 hT H C hG hC hs
  subst hG
  exact ArtinGaloisProofs.OldPointSimple.open_simple hU.occurringPointsClosed₂ h63 hS C hC T2 hT.1 hT.2.2.2.2.2.1 x2 hs
