import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightBound.FixedVector
set_option autoImplicit false

theorem ArtinGalois.BaseChangeLemmaOfInputs.mWt_holds : ArtinGalois.BaseChangeLemmaOfInputs.MWt :=
  ArtinGaloisProofs.a12_wt.assemble
    (ArtinGaloisProofs.a12_wt.bound_of
      (ArtinGaloisProofs.a12_wt.bdFin_of (ArtinGaloisProofs.a12_wt.condLow_of ArtinGaloisProofs.a12_wt.ellLoc ArtinGaloisProofs.a12_wt.fixBd))
      ArtinGaloisProofs.a12_wt.bdInf)
    ArtinGaloisProofs.a12_wt.epsilonGamma_conj_symmetry ArtinGaloisProofs.a12_wt.asSym ArtinGaloisProofs.a12_wt.resSym
