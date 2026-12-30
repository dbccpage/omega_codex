import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerAverage.Uniqueness
set_option autoImplicit false
open MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitMirabolicAverage
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup ArtinGaloisProofs.WhittakerUnipotentIntegral₂

theorem mirabolicAverage_mul_const {x : LocalCorrespondence.LF} {n : ℕ} (μ0 : Measure (x.G n)) (ψ0 : x.G n → ℂ) (f : x.G n → ℂ) (c : ℂ)
    (g : x.G n) : characterAverageSubgroup μ0 ψ0 (fun a => f a * c) g = characterAverageSubgroup μ0 ψ0 f g * c := by
  unfold characterAverageSubgroup
  simp_rw [← mul_assoc]
  exact integral_mul_const c _

end ArtinGaloisProofs.SplitMirabolicAverage

open ArtinGaloisProofs.SplitMirabolicAverage ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.WhittakerUnipotentIntegral₂ in
theorem ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.mirabolicKernelOfNormalisation_holds : ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.MirabolicKernelOfNormalisation := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.MirabolicKernelOfNormalisation ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.MirabolicKernelSpecialSplit
  intro hSp x D₁ D₂ r' V₀ P0 ψ1 ψ2 hP1 hP2 μ0 hμ σ₁ σ₂ hg1 hg2 K2 hK1 hK2 hU
  obtain ⟨U₁, U₂, hU₁, hU₂, hinv⟩ := hU
  have : IsProbabilityMeasure μ0 := hμ.1
  have havgMemWhittaker : ∀ a₁, characterAverageSubgroup μ0 ψ2 (fun a₂ => K2 a₁ a₂) ∈ σ₂.Wh D₂.ψ⁻¹ := fun a₁ =>
    mirabolicAverage_mem_whittaker (inverseCharacterDatum₂ D₂).cont (inverseCharacterDatum₂ D₂).ne hP2 hμ (hK2 a₁)
  have haverageEquivariant : ∀ a₁ g, ∀ p ∈ P0, characterAverageSubgroup μ0 ψ2 (fun a₂ => K2 a₁ a₂) (g * p) =
      (ψ2 p)⁻¹ * characterAverageSubgroup μ0 ψ2 (fun a₂ => K2 a₁ a₂) g := fun a₁ g p hp =>
    mirabolicAverage_mul_right hP2 hμ (good_of_mem (hK2 a₁)).cont g hp
  by_cases hall : ∀ a₁, characterAverageSubgroup μ0 ψ2 (fun a₂ => K2 a₁ a₂) 1 = 0
  · left
    intro c₁ c₂
    have hz : ∀ a₁, characterAverageSubgroup μ0 ψ2 (fun a₂ => K2 a₁ a₂) = 0 := fun a₁ =>
      zero_of_one hg2 hP2 (havgMemWhittaker a₁) (haverageEquivariant a₁) (hall a₁)
    show characterAverageSubgroup μ0 ψ1 (fun a₁ => characterAverageSubgroup μ0 ψ2 (fun a₂ => K2 a₁ a₂) c₂) c₁ = 0
    simp_rw [hz]
    simp [characterAverageSubgroup]
  push Not at hall
  obtain ⟨a0, ha0⟩ := hall
  set w₂ := characterAverageSubgroup μ0 ψ2 (fun a₂ => K2 a0 a₂) with hw₂
  have hrel : ∀ a₁ c₂, characterAverageSubgroup μ0 ψ2 (fun a₂ => K2 a₁ a₂) c₂ =
      characterAverageSubgroup μ0 ψ2 (fun a₂ => K2 a₁ a₂) 1 * ((w₂ 1)⁻¹ * w₂ c₂) := fun a₁ c₂ => by
    have h := uniq hg2 hP2 (havgMemWhittaker a0) (havgMemWhittaker a₁) (haverageEquivariant a0) (haverageEquivariant a₁) c₂
    rw [← hw₂] at h
    field_simp
    linear_combination -h
  set φ : x.G (r' + 1) → ℂ := fun a₁ => characterAverageSubgroup μ0 ψ2 (fun a₂ => K2 a₁ a₂) 1 with hφ
  have hφmem : φ ∈ σ₁.Wh D₁.ψ⁻¹ :=
    int_fam_mem (inverseCharacterDatum₂ D₁).cont (inverseCharacterDatum₂ D₁).ne (H := K2) hK1 (U := (U₂ : Set (x.G (r' + 1)))) hU₂ U₂.one_mem
      (fun a y k hk => by simpa using hinv a y 1 U₁.one_mem k hk) μ0 hP2.1 hμ.2.1 hP2.2.2.2.2.1 1
  set B := characterAverageSubgroup μ0 ψ1 φ with hB
  have hBmem : B ∈ σ₁.Wh D₁.ψ⁻¹ := mirabolicAverage_mem_whittaker (inverseCharacterDatum₂ D₁).cont (inverseCharacterDatum₂ D₁).ne hP1 hμ hφmem
  have hBeq : ∀ g, ∀ p ∈ P0, B (g * p) = (ψ1 p)⁻¹ * B g := fun g p hp =>
    mirabolicAverage_mul_right hP1 hμ (good_of_mem hφmem).cont g hp
  have hmain : ∀ c₁ c₂, characterAverageTwoVariables μ0 ψ1 ψ2 K2 c₁ c₂ = B c₁ * ((w₂ 1)⁻¹ * w₂ c₂) := fun c₁ c₂ => by
    unfold characterAverageTwoVariables
    simp_rw [hrel _ c₂]
    exact mirabolicAverage_mul_const μ0 ψ1 φ _ c₁
  by_cases hB1 : B 1 = 0
  · left
    intro c₁ c₂
    have hz := zero_of_one hg1 hP1 hBmem hBeq hB1
    rw [hmain, hz, Pi.zero_apply, zero_mul]
  right
  obtain ⟨c1, hc1, hs1⟩ := hSp x D₁ r' V₀ P0 ψ1 hP1 σ₁ B hBmem hBeq hB1
  obtain ⟨c2, hc2, hs2⟩ := hSp x D₂ r' V₀ P0 ψ2 hP2 σ₂ w₂ (havgMemWhittaker a0) (haverageEquivariant a0) ha0
  have e1 : c1 • B = fun g => c1 * B g := by funext g; simp
  have e2 : c2 • w₂ = fun g => c2 * w₂ g := by funext g; simp
  refine ⟨(c1 * c2 * w₂ 1)⁻¹, c1 • B, c2 • w₂, by rw [e1]; exact const_mul_mem_whittaker hBmem c1,
    by rw [e2]; exact const_mul_mem_whittaker (havgMemWhittaker a0) c2, hs1, hs2, fun c₁ c₂ => ?_⟩
  rw [hmain, e1, e2]
  field_simp
