import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.IntegralLevels
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem harmClKOf_holds : ArtinGalois.HarmonicFormComparison.HarmClKOf := by
  unfold ArtinGalois.HarmonicFormComparison.HarmClKOf HarmClK
  intro hq hc hP B D j wt V _ _ σ ρi hwt hext U Uw S f A hn hlev hint hsph hreg hsat hge d hd i hi ω h hω
  obtain ⟨M, Tf, hinj, hch, hcl⟩ :=
    hq hP D j wt σ ρi hwt hext U Uw S f A hn hlev hint hsph hreg hsat hge
  obtain ⟨clR, hr, hClM, hHR, -⟩ := hc hP D Uw S A M i
  obtain ⟨y, -, hy⟩ := ((hcl i clR hr hClM hHR).1 ⟨ω, h⟩).1 hω
  refine hinj (i + 1) _ ?_
  rw [hch d hd i ⟨ω, h⟩, hy]
  exact (hHR.cl y).1

end ArtinGalois.HarmonicFormComparison
