import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.NearEquivalence.InductionStep
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.nearT
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs
open LocalCorrespondence (lf WD)

theorem main (hB : ArtinGalois.BaseChangeIntermediate.Base) : ArtinGalois.StepConductorPieces.TwistedIsobaricSumNear := by
  unfold ArtinGalois.StepConductorPieces.TwistedIsobaricSumNear
  intro hM a ε r hL F K _ _ _ _ _ hTC hGal hDegreeOnePlacePrimes
  haveI := hGal
  obtain ⟨ops, sc, ranks⟩ := pack hM hB
  obtain ⟨opsex, opskeep, -, -, -⟩ := ops
  haveI : Fact (Module.finrank F K).Prime := ⟨hDegreeOnePlacePrimes⟩
  haveI : IsCyclic (K ≃ₐ[F] K) := isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank F K)
  haveI : IsAbelianGalois F K := { }
  obtain ⟨u, α, hu1, huS, huAE, hα, -, hExI⟩ := sc F K inferInstance
  obtain ⟨φu, θu, hφu, hInd_u, hθu⟩ := hExI.2 a ε r hL
  have hθu' := hθu
  obtain ⟨c, hc, -, -, -⟩ := hθu'
  refine ⟨α, c, fun j => ⟨(hα j).1.1, (hα j).1.2.1, hc j, ?_⟩, ?_⟩
  · obtain ⟨h, -⟩ := hc j
    rw [← h]
    exact (hα j).1.1
  intro A A' φ X hA hA' hAE hφ hX
  exact step hM hB opsex opskeep ranks a ε r hL F K hTC hGal hDegreeOnePlacePrimes u α huS huAE (fun j => (hα j).1) φu θu hφu hInd_u
    hθu c hc A A' φ X hA hA' hAE hφ hX

end ArtinGaloisProofs.nearT

theorem ArtinGalois.NearEquivalenceBase.nearTC_holds : ArtinGalois.NearEquivalenceBase.NearTC := by
  unfold ArtinGalois.NearEquivalenceBase.NearTC
  exact ArtinGaloisProofs.nearT.main
