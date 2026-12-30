import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FlickerPeriods.CentralExponent
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.SmoothPeriodTransfer.periodTransferOfSmoothing_holds : ArtinGalois.AutomorphicHeckeAnalysis.SmoothPeriodTransfer.PeriodTransferOfSmoothing := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SmoothPeriodTransfer.PeriodTransferOfSmoothing ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodPieces.XBr
  intro hS hM hI hC hCi hT hSa k _ _ c hc f hs descentField1 hper
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k f.n
  obtain ⟨π, hU, hL, hR⟩ := ArtinGaloisProofs.PeriodSatakeTransport.model f hs e he
  have h0 := ArtinGaloisProofs.PeriodSatakeTransport.centralExponent_eq_zero_of_invariant c hc f hs descentField1 e he π hR
  obtain ⟨E, hE⟩ := hM hI hC hCi hT hSa k c hc f.n e f.pos he
  obtain ⟨ψ, hψ, hsc, hP⟩ := hS hI hC hCi hT hSa k c hc f hs descentField1 hper e π he hU hL hR h0
  obtain ⟨μ₁, D₁, hH, hD, hne⟩ := hE ψ hsc.cont hP
  exact ⟨E, π, h0, ⟨μ₁, D₁, hH, hD, ψ, hψ, hsc, hne⟩, ArtinGaloisProofs.PeriodSatakeTransport.sat_tr f hs π hL⟩
