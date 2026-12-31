import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.ColumnBound
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.ConjugationFiniteAdeles
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.AdditiveCharacterConductor
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.HaarInvariance
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.L9.referenceLevelBoundOfUnimodular_holds : ArtinGalois.AutomorphicHeckeAnalysis.L9.ReferenceLevelBoundOfUnimodular :=
  ArtinGalois.AutomorphicHeckeAnalysis.referenceLevelBoundOfUnimodular_of ArtinGalois.AutomorphicHeckeAnalysis.sliceColumnBound_holds
    (fun _ _ _ g N r hr p hN hp1 hpK F => ArtinGaloisProofs.SliceLevelBound.haar_sig g N r hr hN p hp1 hpK F)
    (fun _ _ _ ψ hψ => ArtinGaloisProofs.SliceLevelBound.psi_D ψ hψ)
    (fun _ _ _ c hc hcc x hx => ArtinGaloisProofs.SliceLevelBound.conj_fin c hc hcc x hx)
