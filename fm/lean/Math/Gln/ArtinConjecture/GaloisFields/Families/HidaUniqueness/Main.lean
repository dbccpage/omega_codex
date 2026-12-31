import Gln.ArtinConjecture.GaloisFields.Families.HidaUniqueness.AgreementAlmostAll
set_option autoImplicit false
namespace ArtinGalois.Fam.PointUniqueness

theorem pUniq_holds : ArtinGalois.Fam.PointUniqueness.HidaFamilySequenceUnique := ArtinGaloisProofs.PointUniqueness.uniq_of_iso ArtinGaloisProofs.PointUniqueness.hidaFamilies_eventually_isomorphic

theorem n_join_holds : ArtinGalois.Fam.PointUniqueness.N_join := by
  unfold ArtinGalois.Fam.PointUniqueness.N_join
  intro hN
  exact ArtinGaloisProofs.PointUniqueness.join hN pUniq_holds

end ArtinGalois.Fam.PointUniqueness
