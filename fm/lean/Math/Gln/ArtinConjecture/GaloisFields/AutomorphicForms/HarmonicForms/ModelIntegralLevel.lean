import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.IntegralLevels
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicForms.ModelMaximalCompactLevel
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem weightModelExistsIntegralLevel_holds : ArtinGalois.HarmonicFormComparison.WeightModelExistsIntegralLevel := by
  unfold ArtinGalois.HarmonicFormComparison.WeightModelExistsIntegralLevel
  intro B D j wt V _ _ σ ρi U Uw S f A hn hH hK
  obtain ⟨hP, hσ, -, hLev, hsph, -, hsat, hocc⟩ := hH
  obtain ⟨M, -, hM⟩ := ArtinGaloisProofs.WeightModelMaximalCompact.exists_model_of_level_le_maximalCompact hP D wt σ hσ U Uw S f A hn hLev hK hsph hsat hocc
  exact ⟨M, hM⟩

end ArtinGalois.HarmonicFormComparison
