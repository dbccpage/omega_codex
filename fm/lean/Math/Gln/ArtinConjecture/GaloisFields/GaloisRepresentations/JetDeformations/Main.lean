import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetDeformations.JetFromIntegralModel
import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.ContinuousModelVanishing
set_option autoImplicit false

theorem ArtinGalois.Sel.continuousJetCocyclesOfProjectors_holds : ArtinGalois.Sel.ContinuousJetCocyclesOfProjectors := by
  unfold ArtinGalois.Sel.ContinuousJetCocyclesOfProjectors ArtinGalois.Sel.ContinuousJetCocycles
  intro _ p _ δ s F E r₀ ι _ Q i V ρ _ hok hF hE hlift hunr hV hVk hQ hT
  obtain ⟨A₀, f, ρ₀, hfo, -, hL, hρ, hτ⟩ := hT.model
  exact ArtinGaloisProofs.JetCocycleConstruction.core δ s F r₀ ι Q i V ρ hok hF hE hlift hunr hV hVk (fun n => (hQ n).1) A₀ f ρ₀ hfo hL hρ hτ
    hT.red hT.crys

theorem ArtinGalois.Sel.s_jet_holds : ArtinGalois.Sel.S_jet := by
  unfold ArtinGalois.Sel.S_jet ArtinGalois.Sel.JetCocyclesModPow
  intro _ p _ δ s F E r₀ ι _ Q i V ρ _ hok hF hE hlift hunr hV hVk hQ hT
  obtain ⟨A₀, f, ρ₀, hfo, hL, hρ, hτ⟩ := hT.model
  exact ArtinGaloisProofs.JetCocycleConstruction.core δ s F r₀ ι Q i V ρ hok hF hE hlift hunr hV hVk (fun n => (hQ n).1) A₀ f ρ₀ hfo hL hρ hτ
    hT.red hT.crys
