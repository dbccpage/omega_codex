import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSeriesBound.LeftInvariance
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaCentralInvariance
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

theorem thetaAutomorphy_holds : ArtinGalois.AutomorphicHeckeAnalysis.SpectralBoundRegularity.ThetaTranslateInvariance := by
  intro hSC hCS k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₀, h⟩ := hSC k k' L K hS T gc hB g n O hn
  refine ⟨κ₀, fun κ hκ Tw hN S t ht i => ?_⟩
  obtain ⟨-, hz⟩ := h κ hκ Tw hN S i
  have hcc : ∀ a, g.c (g.c a) = a := (hCS k g.c g.hc).1
  have h0 : IsSupportedOffS T Tw n gc 0 := fun p hp => by simp at hp
  have hΦ : ScInv g (S.Φ i 0) := fun s z hs hnz => hz 0 s z h0 hs hnz
  refine ⟨fun γ y => ?_, fun z hzc y => cen_part g _ t z hzc y⟩
  show g.θ (S.Φ i 0) (_ * y * t⁻¹) = g.θ (S.Φ i 0) (y * t⁻¹)
  rw [mul_assoc]
  exact theta_rational_mul g hcc (by omega) _ hΦ γ _

theorem spectralBoundOfCompactBound_of_theta (h1 : ArtinGalois.AutomorphicHeckeAnalysis.CuspidalModerateGrowthBound.CuspBd) (h4 : ArtinGalois.AutomorphicHeckeAnalysis.SpectralBoundRegularity.ThF) (h3 : ArtinGalois.AutomorphicHeckeAnalysis.SpectralBoundRegularity.ThG) :
    ArtinGalois.ConditionalImplications.SpectralBoundOfCompactBound :=
  ArtinGalois.AutomorphicHeckeAnalysis.SpectralBoundRegularity.spectralBoundOfCompactBound_of_theta_properties h1 thetaAutomorphy_holds h4 h3

end ArtinGaloisProofs.ThetaCentralInvariance
