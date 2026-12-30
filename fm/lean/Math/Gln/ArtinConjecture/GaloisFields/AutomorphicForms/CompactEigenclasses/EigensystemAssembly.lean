import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CompactEigenclasses.IntegralLevel
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CompactEigenclasses.LevelConjugation
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicCochainModel ArtinGaloisProofs.core2b

theorem ArtinGalois.HarmonicCochainModel.core2Of3_holds : ArtinGalois.HarmonicCochainModel.Core2Of3 := by
  unfold ArtinGalois.HarmonicCochainModel.Core2Of3 ArtinGalois.CuspidalOccurrence.OccurrenceForSatakeEquivalentForm
  intro h1 h2a h2b h3 h4 hc hP B D wt V _ _ σ hσ U Uw S f A hn hS hLev hSph _ hSat hocc
  obtain ⟨g, U', Uw', -, hLev', hK, -, ⟨e, hGE, hHk⟩, hloc⟩ := hc D σ U Uw S A hLev
  obtain ⟨i, hi⟩ := hocc
  obtain ⟨hlow, hiso⟩ := integral h1 h2a h2b h3 h4 hP D wt σ hσ U' Uw' S f A hn hS hLev' hK hSph hSat
    ⟨i, fun h => hi ((map_bot_iff (e i) (hGE i)).2 h)⟩
  refine ⟨fun j hj => (map_bot_iff (e j) (hGE j)).2 (hlow j hj), fun σw hL => ?_⟩
  obtain ⟨e', he'⟩ := hiso σw hL
  exact transport D σ U U' Uw Uw' S hS A σw g hLev' e (hGE D.β) hHk
    (fun w => hloc w (σw w) (atW D w g) (comp_val D g w)) e' he'
