import Gln.ArtinConjecture.GaloisFields.Families.EtaleNeighbourhood.OfUnobstructedDescent
import Gln.ArtinConjecture.GaloisFields.Families.SimplePoints.UnobstructedDescent
set_option autoImplicit false

theorem ArtinGalois.Fam.etaleComponentOfUnibranch_holds : ArtinGalois.Fam.EtaleComponentOfUnibranch := by
  unfold ArtinGalois.Fam.EtaleComponentOfUnibranch
  intro hfin het hred hdesc huni hF h62
  exact ArtinGaloisProofs.f6_63u.etale_neighbourhood_of_unobstructed_descent (fun B D c H C hC {L L'} _ _ ι y h => ArtinGalois.Fam.unobstructedDescends_holds B D c H C hC L L' ι y h)
    hfin het hred hdesc huni hF h62
