import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.CompletedLFunction
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.CompletedFunction
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.CompletedLFunctionEquation.codiscreteFEOfCompletedFE_holds : ArtinGalois.CompletedLFunctionEquation.CodiscreteFEOfCompletedFE := by
  unfold ArtinGalois.CompletedLFunctionEquation.CodiscreteFEOfCompletedFE ArtinGalois.CodiscreteFunctionalEquation.FEc
  intro hC k k' L K _ _ _ _ hS T Tw hB hd
  obtain ⟨Gs, J₀, ϑ, κ, qmax, hGs, hϑ, e₁, he⟩ := hC k k' L K hS T Tw hB hd
  refine ⟨Gs, J₀, ϑ, κ, qmax, hGs, hϑ, e₁, fun e hee t ht G hG hGL => ?_⟩
  obtain ⟨Q, μ, J, α, qq, W, Λ, x₀, hμ, hQ, hQ2, hJ, hqq, hqmax, hα, hΛm, hΛ, hfe⟩ := he e hee t ht
  have hq2 : ∀ i, 2 ≤ qq i := fun i => by
    obtain ⟨p, j, hp, hj, hqi, _⟩ := hqq i
    rw [hqi]; exact hp.two_le.trans (Nat.le_self_pow (by omega) p)
  obtain ⟨hW, hL⟩ := ArtinGaloisProofs.feC.completedFunction_functional_equation hQ μ (hGs μ hμ).1 α qq hq2 hϑ hα W Λ
    (ArtinGalois.TwistedNonvanishingTowers₂.TwistedPartialEulerProduct Tw.toTower T.Sig T.φd t) G x₀ (fun u => Complex.exp_ne_zero _) hΛm hΛ hfe hG hGL
  exact ⟨Q, μ, J, α, qq, W, hμ, hQ, hQ2, hJ, hqq, hqmax, hα, hW, hL⟩
