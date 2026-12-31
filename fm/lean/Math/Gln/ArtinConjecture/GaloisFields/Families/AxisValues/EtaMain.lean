import Gln.ArtinConjecture.GaloisFields.Families.AxisValues.InducingEmbedding
set_option autoImplicit false

theorem ArtinGalois.Fam.ArithmeticCharacterExtension.pExt_holds : ArtinGalois.Fam.ArithmeticCharacterExtension.WeightCharacterExtends := ArtinGaloisProofs.ArithmeticCharacterExtension.pExt

theorem ArtinGalois.Fam.ArithmeticCharacterExtension.n_join_holds : ArtinGalois.Fam.ArithmeticCharacterExtension.N_join := by
  unfold ArtinGalois.Fam.ArithmeticCharacterExtension.N_join
  exact fun hL hV => ArtinGaloisProofs.ArithmeticCharacterExtension.join ArtinGaloisProofs.ArithmeticCharacterExtension.pExt hL hV
