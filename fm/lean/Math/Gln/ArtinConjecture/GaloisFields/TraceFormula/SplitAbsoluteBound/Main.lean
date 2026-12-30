import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitAbsoluteBound.Convergence
set_option autoImplicit false

theorem ArtinGalois.EllipticWhittakerLocal.xS1absU3_holds : ArtinGalois.EllipticWhittakerLocal.SplitWeightedAbsConvergentOfSupport := by
  intro F k _ _ _ _ _ hWG hHB hSupp
  exact ArtinGaloisProofs.SplitAbsoluteBound.main hWG hHB hSupp
