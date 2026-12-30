import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.IntegralLevels
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

set_option maxHeartbeats 800000 in
theorem ArtinGalois.HarmonicFormComparison.harmonicComparisonIntegralLevelOfParts_holds : ArtinGalois.HarmonicFormComparison.HarmonicComparisonIntegralLevelOfParts := by
  unfold ArtinGalois.HarmonicFormComparison.HarmonicComparisonIntegralLevelOfParts ArtinGalois.HarmonicFormComparison.HarmonicComparisonIntegralLevel
  intro hM hI hE hY hT hInj hCo hCl hP B D j wt V _ _ σ ρi hwt hext U Uw S f A hn hLev hInt hSph hReg hSat hGE
  have hH : ArtinGalois.HarmonicFormComparison.HqH D j wt σ ρi U Uw S f A := ⟨hP, hwt, hext, hLev, hSph, hReg, hSat, hGE⟩
  obtain ⟨M, hMa⟩ := hM D j wt σ ρi U Uw S f A hn hH hInt
  obtain ⟨ι, hι⟩ := hI D j Uw S A M
  obtain ⟨ev, hev⟩ := hE D j wt σ ρi U Uw S f A hn hH M hMa ι hι
  obtain ⟨Yf, hYf⟩ := hY D j Uw S A M ι hι
  obtain ⟨tw, htw, hch⟩ := hT D j wt σ ρi U Uw S f A hn hH M hMa ι ev Yf hι hev hYf
  refine ⟨M, ArtinGalois.HarmonicFormComparison.TfQ M ι ev Yf tw, hInj D j wt σ ρi U Uw S f A hn hH M hMa ι ev Yf tw hι hev hYf htw, hch, ?_⟩
  intro i clR hr hc hh
  exact ⟨hCo D j wt σ ρi U Uw S f A hn hH M hMa ι ev Yf tw hι hev hYf htw hch i clR hr hc hh,
    fun d hd cl hcl => hCl D j wt σ ρi U Uw S f A hn hH M hMa ι ev Yf tw hι hev hYf htw hch i clR hr hc hh d hd cl hcl⟩
