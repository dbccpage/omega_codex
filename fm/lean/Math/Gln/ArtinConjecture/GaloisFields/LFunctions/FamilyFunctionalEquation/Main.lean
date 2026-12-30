import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyEulerProduct.Main
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.Tf.j2_holds : ArtinGalois.AutomorphicHeckeAnalysis.Tf.J2 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Tf.J2
  intro hA4 hPl hMD hEF hGI hGH
  have hMa := ArtinGaloisProofs.TensorFunctionalEquation.match_holds hA4 hPl
  exact ArtinGaloisProofs.TensorFunctionalEquation.familyFunctionalEquation_of_continuation_of_epsilon (ArtinGaloisProofs.TensorFunctionalEquation.cont_of hMa)
    (ArtinGaloisProofs.TensorFunctionalEquation.functionalEquation_of_exists (ArtinGaloisProofs.TensorFunctionalEquation.functionalEquation_exists_of_pieces hMa hMD hEF hGI hGH)) ArtinGaloisProofs.TensorFunctionalEquation.epsSz_done

theorem ArtinGalois.AutomorphicHeckeAnalysis.Tf.xMatch2_holds : ArtinGalois.AutomorphicHeckeAnalysis.Tf.XMatch2 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Tf.XMatch2
  exact ArtinGaloisProofs.TensorFunctionalEquation.match_holds
