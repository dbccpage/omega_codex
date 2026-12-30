import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticCharacters.SmallPrimeStatement
import Gln.ArtinConjecture.GaloisFields.Families.AxisFrobenius.HeckeFrobenius
set_option autoImplicit false

theorem ArtinGalois.Fam.HeckeFrobeniusValues.n_join_holds : ArtinGalois.Fam.HeckeFrobeniusValues.N_join := by
  unfold ArtinGalois.Fam.HeckeFrobeniusValues.N_join
  exact fun hJ hV => ArtinGaloisProofs.HeckeFrobeniusValues.hecke_frob hJ hV
