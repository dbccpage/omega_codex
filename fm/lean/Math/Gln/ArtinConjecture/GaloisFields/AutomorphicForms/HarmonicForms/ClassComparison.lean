import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem classSquareOfParts_holds : ArtinGalois.HarmonicFormComparison.ClassSquareOfParts := by
  unfold ArtinGalois.HarmonicFormComparison.ClassSquareOfParts
  intro hRep hWd hInj hAdd hGE hKun hCo hHr
  intro B D j wt V _ _ σ ρi U Uw S f A hn hH M hwt ι ev Yf tw hι hev hYf htw hchain i clR hr hcl hhr d hd cl hClF
  have hP : HqP D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl :=
    ⟨⟨hH, hn, hwt, hι, hev, hYf, htw, hchain, hhr⟩, hcl, hd, hClF⟩
  have hlin := hAdd D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl hP
  have h0 : HarmonicComparisonMap j σ ρi U M ι ev Yf tw d i cl clR 0 = 0 := by
    have h := hlin 1 0 0
    simpa using h
  refine ⟨{ toFun := HarmonicComparisonMap j σ ρi U M ι ev Yf tw d i cl clR, map_zero' := h0, map_add' := fun x x' => ?_ },
    hInj D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl hP, fun c x => ?_,
    hGE D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl hP, fun ω hinv hdω hω => ?_,
    hKun D j wt σ ρi U Uw S f A hn M ι ev Yf tw i clR hr d cl hP⟩
  · simpa using hlin 1 x x'
  · have h := hlin c x 0
    simp only [add_zero, h0] at h
    exact h
  · obtain ⟨y, hy, hωy⟩ :=
      (hCo D j wt σ ρi U Uw S f A hn hH M hwt ι ev Yf tw hι hev hYf htw hchain i clR hr hcl hhr ω).1 hω.1
    have hF : AutomorphicCohomology.Form M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) (TfQ M ι ev Yf tw i ω) := by
      rw [hωy]; exact hHr M hr hhr y ⟨hy.1.1, hy.2⟩
    have hR : RepresentsByHorizontalForm j σ ρi U M ι ev Yf tw d i cl (cl ω) ω := ⟨hinv, hdω, hω.2, hF, rfl⟩
    exact hWd D j wt σ ρi U Uw S f A M ι ev Yf tw i clR hr d cl hP (cl ω) _ ω
      (Classical.epsilon_spec (⟨ω, hR⟩ : ∃ v, RepresentsByHorizontalForm j σ ρi U M ι ev Yf tw d i cl (cl ω) v)) hR

end ArtinGalois.HarmonicFormComparison
