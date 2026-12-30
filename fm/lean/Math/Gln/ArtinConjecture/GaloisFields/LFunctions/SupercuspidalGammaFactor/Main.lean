import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.WhittakerFunctional
import Gln.ArtinConjecture.GaloisFields.LFunctions.SupercuspidalGammaFactor.TrivialLFactor
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter
open scoped Classical
noncomputable section
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.LaurentFunctionalEquation

theorem ArtinGalois.EllipticWhittakerLocal.epsilonConductorOfNormalisedFactors_holds : ArtinGalois.EllipticWhittakerLocal.EpsilonConductorOfNormalisedFactors := by
  unfold ArtinGalois.EllipticWhittakerLocal.EpsilonConductorOfNormalisedFactors
  intro hyp84 hFac hSan hSCG hEllipticSupercuspidalClaim hW
  unfold ArtinGalois.EllipticWhittakerLocal.EllipticEpsilonConductor
  intro a εf rr hIsL x D n e σ τ₁ hn hodd hEll hτ hψ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hSC : σ.SC := hEllipticSupercuspidalClaim x (m + 2) e σ (by omega) hEll
  have hgen : σ.Generic := hSCG x (m + 2) σ (by omega) hSC
  have hτgen : τ₁.Generic := hSCG x 1 τ₁ le_rfl (fun i h1 h2 => absurd h2 (by omega))
  obtain ⟨P, Pd, ε, hLE, hNF⟩ := hFac a εf rr hIsL hSan x D (m + 2) 1 σ τ₁ one_pos (by omega) hgen hτgen
  have hex : ∃ P Pd ε : ℂ → ℂ, LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ₁ P Pd ε ∧ IsNormalizedLocalFactors x P Pd ε := ⟨P, Pd, ε, hLE, hNF⟩
  have hspec := hex.choose_spec.choose_spec.choose_spec
  have descentField2 : ∀ s, rankinSelbergGamma D σ τ₁ s =
      hex.choose_spec.choose_spec.choose s * hex.choose s / hex.choose_spec.choose (1 - s) := fun s => by
    rw [rankinSelbergGamma, dif_pos hex]
  have hP1 := P_one D σ τ₁ hSC hτ hspec.1 hspec.2
  obtain ⟨V, hV, B₀, Z₀, k, hB0, hZ0, hBs, hZs⟩ := hW x D (m + 2) e σ (by omega) hodd hEll hψ
  obtain ⟨eB, hQ, C, hC⟩ := hyp84 x D (m + 2) 1 one_pos (by omega) hodd σ τ₁ hgen hτgen _ _ _ hspec.1 hspec.2 V hV
    (fun _ => 1) (tau_one D τ₁ hτ hτgen)
  obtain ⟨c, hc0, hc⟩ := gammaFactor_eq_monomial (e * (m + 2)) hspec.2 hP1 B₀ Z₀ k hB0 hZ0
    (fun s => by simpa using hBs s) (fun s => by simpa using hZs s) hQ C (fun s hs => (hC s hs).trans (by rw [descentField2]))
  exact ⟨c, hc0, fun s => by rw [descentField2, hc]⟩
