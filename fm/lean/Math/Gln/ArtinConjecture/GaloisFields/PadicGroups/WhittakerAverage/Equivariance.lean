import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerAverage.ClosureUnderIntegrals
set_option autoImplicit false
open MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitMirabolicAverage
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup ArtinGaloisProofs.WhittakerUnipotentIntegral₂
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem psi_one {ψ : AddChar x.K Circle} {V₀ : Set (Matrix (Fin n) (Fin n) x.K)} {P0 : Subgroup (x.G n)}
    {ψ0 : x.G n → ℂ} (hP : IsCompactMirabolicDatum ψ V₀ P0 ψ0) : ψ0 1 = 1 := by
  have hm := hP.2.2.2.2.2.1 1 P0.one_mem 1 P0.one_mem
  have hn := hP.2.2.2.2.2.2.1 1 P0.one_mem
  have h0 : ψ0 1 ≠ 0 := fun h => by rw [h, norm_zero] at hn; exact zero_ne_one hn
  rw [one_mul] at hm
  exact (mul_right_eq_self₀.1 hm.symm).resolve_right h0

theorem psi_inv {ψ : AddChar x.K Circle} {V₀ : Set (Matrix (Fin n) (Fin n) x.K)} {P0 : Subgroup (x.G n)}
    {ψ0 : x.G n → ℂ} (hP : IsCompactMirabolicDatum ψ V₀ P0 ψ0) {q : x.G n} (hq : q ∈ P0) : ψ0 q⁻¹ = (ψ0 q)⁻¹ := by
  have hm := hP.2.2.2.2.2.1 q hq q⁻¹ (P0.inv_mem hq)
  rw [mul_inv_cancel, psi_one hP] at hm
  exact eq_inv_of_mul_eq_one_right hm.symm

theorem mirabolicAverage_mem_whittaker {σ : LocalCorrespondence.Irr x n} {ψ ψ' : AddChar x.K Circle} (hc : Continuous ψ) (hψ : ψ ≠ 1)
    {V₀ : Set (Matrix (Fin n) (Fin n) x.K)} {P0 : Subgroup (x.G n)} {ψ0 : x.G n → ℂ} (hP : IsCompactMirabolicDatum ψ' V₀ P0 ψ0)
    {μ0 : Measure (x.G n)} (hμ : IsHaarProbabilityOnSubgroup P0 μ0) {W : x.G n → ℂ} (hW : W ∈ σ.Wh ψ) : characterAverageSubgroup μ0 ψ0 W ∈ σ.Wh ψ := by
  have : IsProbabilityMeasure μ0 := hμ.1
  obtain ⟨U, hU, hU1, hWU⟩ := (good_of_mem hW).2
  have h := int_fam_mem hc hψ (H := fun a y => W (a * y)) (fun y => rightTranslate_mem_whittaker₂ hW y) hU hU1
    (fun a y k hk => by rw [← mul_assoc, hWU _ _ hk]) μ0 hP.1 hμ.2.1 hP.2.2.2.2.1 1
  have e : characterAverageSubgroup μ0 ψ0 W = fun a => ∫ z, ψ0 z * W (a * z) ∂μ0 := rfl
  rw [e]
  simpa using h

theorem mirabolicAverage_mul_right {ψ : AddChar x.K Circle} {V₀ : Set (Matrix (Fin n) (Fin n) x.K)} {P0 : Subgroup (x.G n)}
    {ψ0 : x.G n → ℂ} (hP : IsCompactMirabolicDatum ψ V₀ P0 ψ0) {μ0 : Measure (x.G n)} (hμ : IsHaarProbabilityOnSubgroup P0 μ0) {f : x.G n → ℂ}
    (hf : Continuous f) (g : x.G n) {q : x.G n} (hq : q ∈ P0) : characterAverageSubgroup μ0 ψ0 f (g * q) = (ψ0 q)⁻¹ * characterAverageSubgroup μ0 ψ0 f g := by
  have : BorelSpace (x.G n) := ⟨rfl⟩
  have hc0 : Continuous ψ0 := hP.2.2.2.2.1
  unfold characterAverageSubgroup
  conv_lhs => rw [← hμ.2.2.1 q⁻¹ (P0.inv_mem hq)]
  rw [integral_map (continuous_const_mul q⁻¹).measurable.aemeasurable
    (show Continuous (fun p => ψ0 p * f (g * q * p)) from
      hc0.mul (hf.comp (continuous_const.mul continuous_id))).aestronglyMeasurable, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [mem_ae_iff.2 hμ.2.1] with p hp
  rw [hP.2.2.2.2.2.1 q⁻¹ (P0.inv_mem hq) p hp, psi_inv hP hq]
  simp only [mul_assoc, mul_inv_cancel_left]

end ArtinGaloisProofs.SplitMirabolicAverage
