import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.WhittakerMeasure.Exists
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.WhittakerMeasure.Unique
namespace ArtinSoluble.X.Fr

theorem firstSpectralMeasureComparison_holds : ArtinGalois.BaseChangeLemmaOfInputs.FirstSpectralMeasureComparison := fun _ _ sob _ ex _ st k _ _ r Z r0 =>
  let ⟨j, C, h⟩ := WhittakerMeasure.exists_isWhittakerSpectralMeasure Z sob ex r0 (st k r Z r0)
  ⟨j, C, fun Sg w L B u H L0 l B0 s => ⟨h Sg w L B u H L0 l B0 s, fun _ _ _ _ a b _ m c => WhittakerMeasure.isWhittakerSpectralMeasure_unique r0 a b ⟨m, c⟩⟩⟩


end ArtinSoluble.X.Fr
