import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.Conclusion
import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.ArchimedeanWeight
import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.RestrictedSystems
set_option autoImplicit false
theorem ArtinGaloisProofs.a12_l4n.j_holds : ArtinGalois.AutomorphicHeckeAnalysis.L4.J := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L4.J
  intro h1 h2 h3 h4 h5
  exact ArtinGaloisProofs.a12_l4n.weighted_variation_of_level_conductor_count h1 h2 h3 (ArtinGaloisProofs.a12_l4n.archimedeanWeight_of_capelli h4 h5)

theorem ArtinGalois.AutomorphicHeckeAnalysis.L9.j4_holds : ArtinGalois.AutomorphicHeckeAnalysis.L9.J4 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L9.J4
  intro h1 h2 h3 h4 h5
  exact ArtinGaloisProofs.a12_l4n.standardLocalDatumVariationBound_of_core ArtinGaloisProofs.a12_l4n.trans_holds (ArtinGaloisProofs.a12_l4n.restricted_sumOverSlices
    (ArtinGaloisProofs.a12_l4n.perSlice3_of ArtinGaloisProofs.a12_l4n.vanish_holds (ArtinGaloisProofs.a12_l4n.restrictedFiniteWeightBound_of h1 h2 h3) (ArtinGaloisProofs.a12_l4n.archimedeanWeight_of_capelli h4 h5)))
