import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.KirillovSurjectivity
import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.KirillovNorm
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.HaarMeasure.CompactSubgroupProbability
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter Topology
open scoped Classical
noncomputable section
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.InertMirabolicAverage ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup

theorem ArtinGalois.AutomorphicHeckeAnalysis.SpecialVectorForMirabolic.specialVectorExistsMirabolic_holds : ArtinGalois.AutomorphicHeckeAnalysis.SpecialVectorForMirabolic.SpecialVectorExistsMirabolic := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SpecialVectorForMirabolic.SpecialVectorExistsMirabolic
  intro x D r' V₀ P0 ψ0 hPc σ hgen
  have hPc' := hPc
  obtain ⟨hcpt, hO, hV0, hdec, hψc, hmul, hn, hU, hκ, hsupp⟩ := hPc
  obtain ⟨μ0, hH⟩ := ArtinGalois.AutomorphicHeckeAnalysis.DensityOnCountableFamily.haarPEx_holds x (r' + 1) P0 hcpt
  obtain ⟨W, hW, hWP⟩ := ArtinGaloisProofs.KirillovVectorExistence.exists_whittaker_eq_inv_character_on_mirabolic D P0 ψ0 hcpt hO hψc hmul hn hU σ hgen
  set Wo := characterAverageSubgroup μ0 ψ0 W with hWo
  have hmem : Wo ∈ σ.Wh D.ψ⁻¹ := mirabolicAverage_mem_whittaker_inv D hW P0 hcpt ψ0 hψc hn μ0 hH
  have hright : ∀ g, ∀ p ∈ P0, Wo (g * p) = (ψ0 p)⁻¹ * Wo g := fun g p hp =>
    mirabolicAverage_whittaker_mul_right D hW P0 ψ0 hψc hmul hn μ0 hH g p hp
  have h1 : Wo 1 ≠ 0 := by
    have : BorelSpace (x.G (r' + 1)) := ⟨rfl⟩
    obtain ⟨hprob, hnull, -, -⟩ := hH
    have e : Wo 1 = 1 := by
      show ∫ p, ψ0 p * W (1 * p) ∂μ0 = 1
      have hc : ∫ p, ψ0 p * W (1 * p) ∂μ0 = ∫ _p, (1 : ℂ) ∂μ0 := by
        refine integral_congr_ae ?_
        filter_upwards [mem_ae_iff.2 hnull] with p hp
        have hne : ψ0 p ≠ 0 := fun h0 => by have := hn p hp; rw [h0, norm_zero] at this; exact zero_ne_one this
        rw [one_mul, hWP p hp, mul_inv_cancel₀ hne]
      rw [hc]; simp
    rw [e]; exact one_ne_zero
  obtain ⟨c, hc0, hspec⟩ := ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.specialVectorNormalisation_holds x D r' V₀ P0 ψ0 hPc' σ Wo hmem hright h1
  refine ⟨c • Wo, ?_, hspec⟩
  obtain ⟨Λ, v, hΛ, e⟩ := hmem
  refine ⟨c • Λ, v, fun u hu1 hu2 b => ?_, ?_⟩
  · simp only [LinearMap.smul_apply, smul_eq_mul, hΛ u hu1 hu2 b]; ring
  · rw [e]; funext g; simp
