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

theorem harmImKOf_holds : ArtinGalois.HarmonicFormComparison.HarmImKOf := by
  unfold ArtinGalois.HarmonicFormComparison.HarmImKOf
  intro hq h2a h2b hcl hinv
  unfold ArtinGalois.HarmonicFormComparison.HarmImK
  intro hP B D j wt V _ _ σ ρi hwt hext U Uw S f A hn hlev hint hsph hreg hsat hne d hd i hi cl c1 c2 c3 c4
  obtain ⟨M, Tf, -, -, hM⟩ := hq hP D j wt σ ρi hwt hext U Uw S f A hn hlev hint hsph hreg hsat hne
  obtain ⟨clR, hr, hClMap, hHRep, -, -, hmem, -⟩ := h2a hP D Uw S A M i
  obtain ⟨hco, hcl'⟩ := hM i clR hr hClMap hHRep
  obtain ⟨E', hinj, -, hge, hcomp, hback⟩ := hcl' d hd cl ⟨c1, c2, c3, c4⟩
  have key : ∀ ω : Om D j ρi U i, (ω : Alt D V i) ∈ HorizontalCochains D j ρi U (hn ▸ f.φ) i →
      E' (cl ω) = clR (Tf i ω) := by
    intro ω hω
    have hc : (ω : Alt D V i) ∈ Coch D j ρi U (hn ▸ f.φ) i := hω.1
    refine hcomp ω (fun γ => ?_) ?_ hω
    · exact hinv D j ρi U (hn ▸ f.φ) i ω.1 ω.2 hc γ
    · exact hcl hP D j wt σ ρi hwt hext U Uw S f A hn hlev hint hsph hreg hsat hne d hd i hi ω.1 ω.2 hc
  apply Set.ext
  intro x
  constructor
  · rintro ⟨ω, hω, rfl⟩
    show cl ω ∈ GeneralisedHeckeEigenspace₂ D U σ S A i
    rw [hge, key ω hω]
    obtain ⟨y, hy, hTy⟩ := (hco ω).1 hω.1
    rw [hTy]
    exact hmem y hy
  · intro hx
    obtain ⟨y, hy, hyx⟩ := h2b hP D Uw S A M i clR hr hClMap hHRep _ ((hge x).1 hx)
    obtain ⟨ω, hω, hTω⟩ := hback y hy ⟨x, hyx.symm⟩
    refine ⟨ω, hω, hinj ?_⟩
    show E' (cl ω) = E' x
    rw [key ω hω, hTω, hyx]

end ArtinGalois.HarmonicFormComparison
