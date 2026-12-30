import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamCutoff.CutoffSmoothness
import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ChevalleyEilenbergDifferential
set_option autoImplicit false
noncomputable section
open NumberField Matrix Filter Topology
open scoped Classical

theorem ArtinGalois.HarmonicFormComparison.smoothCutoffExists_holds : ArtinGalois.HarmonicFormComparison.SmoothCutoffExists := by
  unfold ArtinGalois.HarmonicFormComparison.SmoothCutoffExists
  intro B D j U Uw S hL
  choose Ψ hsm hΨ0 hpos hfin using fun r : ArtinGalois.Fam.FiniteAdelicGL₁₁ D =>
    ArtinGaloisProofs.DeRhamCutoffFunction.cutoff (ArtinGaloisProofs.DeRhamCutoffFunction.ArchimedeanCoordinateHom₂ D j) (ArtinGaloisProofs.DeRhamCutoffFunction.Gam D U r) (ArtinGaloisProofs.DeRhamCutoffFunction.gam_fin D j hL r)
  refine ⟨ArtinGaloisProofs.DeRhamCutoffFunction.chi D j U Ψ, fun x => ?_, fun u hu h x hh => ?_, fun κ hk h hh x => ?_,
    fun x Y₀ => ?_, fun x => ?_⟩
  · show ContDiff ℝ _ fun Y => ((ArtinGaloisProofs.DeRhamCutoffFunction.chi D j U Ψ (x * ArtinGalois.HarmonicFormComparison.ex D j Y) : ℝ) : ℂ)
    exact Complex.ofRealCLM.contDiff.comp (ArtinGaloisProofs.DeRhamCutoffFunction.chi_smooth D j U Ψ hΨ0 hpos hfin hsm x)
  · exact ArtinGaloisProofs.DeRhamCutoffFunction.chi_inv D j U Ψ h u hu (fun y => by rw [map_mul, ArtinGaloisProofs.DeRhamCutoffFunction.finitePart_eq_of_isFinPartA D u h hh])
      (fun y => ArtinGaloisProofs.DeRhamCutoffFunction.Pm_mul_eq_of_isFinPartA D j u h hh y) x
  · exact ArtinGaloisProofs.DeRhamCutoffFunction.chi_inv D j U Ψ h 1 U.one_mem
      (fun y => by rw [map_mul, ArtinGaloisProofs.DeRhamCutoffFunction.finitePart_eq_one_of_isInfK D j κ h hh])
      (fun y => ArtinGaloisProofs.DeRhamCutoffFunction.Pm_mul_eq_of_unitary_compact D j κ hk h hh y) x
  · obtain ⟨s, hs⟩ := ArtinGaloisProofs.DeRhamCutoffFunction.Fc_translates_locally_finite D j U Ψ hfin x Y₀
    exact ⟨s, hs.mono fun Y hY γ hγ => by rw [ArtinGaloisProofs.DeRhamCutoffFunction.chi, hY γ hγ, zero_div]⟩
  · exact ArtinGaloisProofs.DeRhamCutoffFunction.chi_sum D j U Ψ hΨ0 hpos hfin x
