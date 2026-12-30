import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.SpectralCoefficients
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralLimit.Limit
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem ArtinGalois.AutomorphicHeckeAnalysis.xSpec_holds : ArtinGalois.AutomorphicHeckeAnalysis.SpectralLimitOfLengthBound := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SpectralLimitOfLengthBound ArtinGalois.AutomorphicHeckeAnalysis.TestPolynomialSpectralLimit
  intro hMO _ _ hA R r hrR _
  unfold Fr ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hk η _ C
  obtain ⟨N₀, hN₀⟩ := ArtinGaloisProofs.SpectralSideMean.w0_A3 T gc hA.a3 ⟨0, 1, 1⟩ hk
  obtain ⟨n₁, hn₁⟩ := hMO k k' L K hS T gc hk R
  refine ⟨max (max N₀ n₁) (R + 1), fun n hn O => ⟨2 * |O| + 2, fun M₀ hM₀ => ⟨0, fun Tw hN _ _ G hsplit _ => ?_⟩⟩⟩
  intro M Ω _ _ _ c x
  have h1 : N₀ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have h2 : n₁ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have h3 : R + 1 ≤ n := le_trans (le_max_right _ _) hn
  exact ArtinGaloisProofs.SpectralSideMean.core hA T gc hk R r hrR n h3 ⟨0, 1, 1⟩ (fun Tw hN => hN₀ Tw n hN (by omega))
    (fun Tw hN => hn₁ n h2 Tw hN) O M₀ hM₀ Tw hN G hsplit c x
