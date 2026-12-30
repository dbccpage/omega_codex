import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.EllipticComponents
set_option autoImplicit false

open ArtinGaloisProofs.ThetaSpectralExpansion in
theorem ArtinGalois.AutomorphicHeckeAnalysis.Sp.jSpec_holds : ArtinGalois.AutomorphicHeckeAnalysis.Sp.JSpec :=
  fun hsupp hSch hEll hSL hST hCS _ hU hB hI hFin hMem hC hSC hSp =>
    reducedF hC (thetaTranslateCuspidal_of (thetaCuspidalityAnalytic_of hU hB (cc_of hSC (thetaUnipotentAverageVanishing_of hsupp hSch hEll hSL hST hCS hU)) hI) hSC)
      hFin hMem hSC hSp

open ArtinGaloisProofs.ThetaSpectralExpansion in
theorem ArtinGalois.AutomorphicHeckeAnalysis.Sp.xCc_holds : ArtinGalois.AutomorphicHeckeAnalysis.Sp.XCc :=
  fun hsupp hSch hEll hSL hST hCS _ hSC hU =>
    ⟨cc_of hSC (thetaUnipotentAverageVanishing_of hsupp hSch hEll hSL hST hCS hU), fun hB hI =>
      thetaTranslateAdmissible_of (thetaTranslateCuspidal_of (thetaCuspidalityAnalytic_of hU hB (cc_of hSC (thetaUnipotentAverageVanishing_of hsupp hSch hEll hSL hST hCS hU)) hI) hSC)⟩
