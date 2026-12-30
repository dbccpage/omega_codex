import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.LimitPrimeBlocks
set_option autoImplicit false

theorem ArtinGalois.Fam.TwistedFormsAreAnchors.satAll_holds : ArtinGalois.Fam.TwistedFormsAreAnchors.SatAll := by
  intro B D A η φ hI h w P f a hpw hP hf ha
  exact ArtinGaloisProofs.UnramifiedParameterAlgebra.satAll hI A h hpw hP hf ha

theorem ArtinGalois.Fam.TwistedFormsAreAnchors.blocksAtLimitPrimes_holds : ArtinGalois.Fam.TwistedFormsAreAnchors.BlocksAtLimitPrimes := by
  intro B D A η φ χ hI _ _ hη h hδ
  filter_upwards [A.ωR] with n hn i w _ hw
  exact ArtinGaloisProofs.UnramifiedParameterAlgebra.block_of_frobenius_omega_eq_neg_one hI A χ hη h hδ hn i w hw
