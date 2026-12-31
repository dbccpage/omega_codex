import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamResolution.CutoffAverage
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.HarmonicFormComparison

theorem deRhamResolutionOfExactAcyclic_holds : ArtinGalois.HarmonicFormComparison.DeRhamResolutionOfExactAcyclic := by
  intro hd hsq haug hex hac
  unfold ArtinGalois.HarmonicFormComparison.DeRhamResolution
  intro B D j wt V _ _ σ ρi hw he U Uw S hl
  obtain ⟨d, hcd⟩ := hd D j wt σ ρi hw he U Uw S hl
  obtain ⟨aug, ha1, ha2, ha3⟩ := haug D j wt σ ρi hw he U Uw S hl
  exact ⟨d, aug, hcd, ha1, ha2, ha3 _ hcd, hsq D j wt σ ρi hw he U Uw S hl _ hcd,
    hex D j wt σ ρi hw he U Uw S hl _ hcd, hac D j wt σ ρi hw he U Uw S hl⟩

theorem formsAcyclicOfCutoff_holds : ArtinGalois.HarmonicFormComparison.FormsAcyclicOfCutoff := by
  intro hcut
  unfold ArtinGalois.HarmonicFormComparison.DeRhamFormsAcyclic
  intro B D j wt V _ _ σ ρi hw he U Uw S hl n
  obtain ⟨χ, hsm, hU, hK, hloc, hsum⟩ := hcut D j U Uw S hl
  refine LocallySymmetricDeRham.retractAcyclic_holds ℂ (GL (Fin D.N) D.K) _ ?σ ?h1 ?h2
  case σ => exact ArtinGaloisProofs.DeRhamResolutionAverage.cutoffAverageForm j ρi U χ hsum hsm hU hK hloc n
  case h1 =>
    intro F γ₀
    exact ArtinGaloisProofs.DeRhamResolutionAverage.cutoffAverageForm_equiv j ρi U χ hsum hsm hU hK hloc n F γ₀
  case h2 =>
    intro v
    exact ArtinGaloisProofs.DeRhamResolutionAverage.cutoffAverageForm_const j ρi U χ hsum hsm hU hK hloc n v

end ArtinGalois.HarmonicFormComparison
