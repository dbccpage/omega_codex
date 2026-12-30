import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.IrreducibilityStatement
noncomputable section
open Classical Filter Matrix IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

theorem map_mem_normalClosure_padic {l : ℕ} [Fact l.Prime] (K : IntermediateField ℚ_[l] ℂ_[l]) (σ : ℂ_[l] ≃ₐ[ℚ_[l]] ℂ_[l]) :
    ∀ c ∈ normalClosure ℚ_[l] K ℂ_[l], σ c ∈ normalClosure ℚ_[l] K ℂ_[l] := by
  have hle : normalClosure ℚ_[l] K ℂ_[l] ≤ (normalClosure ℚ_[l] K ℂ_[l]).map (σ.symm : ℂ_[l] →ₐ[ℚ_[l]] ℂ_[l]) := by
    rw [normalClosure_le_iff]
    intro f y hy
    rw [AlgHom.mem_fieldRange] at hy
    obtain ⟨x, rfl⟩ := hy
    rw [IntermediateField.mem_map]
    refine ⟨σ (f x), AlgHom.fieldRange_le_normalClosure ((σ : ℂ_[l] →ₐ[ℚ_[l]] ℂ_[l]).comp f) (by rw [AlgHom.mem_fieldRange]; exact ⟨x, rfl⟩), ?_⟩
    simp
  intro c hc
  have hc' := hle hc
  rw [IntermediateField.mem_map] at hc'
  obtain ⟨d, hd, e⟩ := hc'
  rw [← e]
  simpa using hd

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem existsNormalExtensionField_holds (hM9 : M9) : ExistsNormalExtensionField := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E _Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs ι hι F' _ _ M' τ' r' S' X' T' φ' N n g' ψ hGc' hN hRs' hne hdis hcom hsup hψ hLa
  obtain ⟨k₁, hk₁⟩ := hM9 l Ω κ F' b M' k₀ τ' hGc'.1
  haveI : FiniteDimensional ℚ_[l] k₁.1 := k₁.2
  haveI : FiniteDimensional ℚ_[l] k.1 := k.2
  haveI : FiniteDimensional ℚ_[l] (k₁.1 ⊔ k.1 : IntermediateField ℚ_[l] ℂ_[l]) := inferInstance
  let k'' : FinitePadicSubfield l := ⟨normalClosure ℚ_[l] (k₁.1 ⊔ k.1 : IntermediateField ℚ_[l] ℂ_[l]) ℂ_[l], inferInstance⟩
  have hK : (k₁.1 ⊔ k.1 : IntermediateField ℚ_[l] ℂ_[l]) ≤ k''.1 := IntermediateField.le_normalClosure _
  have h1 : k₁.1 ≤ k''.1 := le_sup_left.trans hK
  have h2 : k.1 ≤ k''.1 := le_sup_right.trans hK
  obtain ⟨hk0, -, hcl⟩ := hk₁ k'' h1
  have hSr : M'.ActsWithinComponentClasses k'' τ' := fun σ hσ Q => hGc'.2.2.2.1 σ ⟨hσ.1, fun c hc => hσ.2 c (h2 hc)⟩ Q
  have hmap : ∀ σ : Au l, IsIsometryFixingField k₀ σ → ∀ c ∈ k''.1, σ c ∈ k''.1 := by
    intro σ hσ c hc
    have hfix : ∀ x : ℚ_[l], σ (algebraMap ℚ_[l] ℂ_[l] x) = algebraMap ℚ_[l] ℂ_[l] x :=
      fun x => hσ.2 _ (k₀.1.algebraMap_mem x)
    exact map_mem_normalClosure_padic _ (AlgEquiv.ofRingEquiv (f := σ) hfix) c hc
  refine ⟨k'', h2, ⟨hk0, fun σ hσ c => ⟨fun h => ?_, fun h => hmap σ hσ c h⟩⟩, hcl hSr⟩
  have hσi : IsIsometryFixingField k₀ σ⁻¹ :=
    ⟨fun z => (hσ.1 (σ⁻¹ z)).symm.trans (by rw [RingAut.inv_apply, σ.apply_symm_apply]), fun c hc => by
      have h3 := congrArg σ.symm (hσ.2 c hc)
      rw [σ.symm_apply_apply] at h3
      exact h3.symm⟩
  have h4 := hmap σ⁻¹ hσi (σ c) h
  rwa [RingAut.inv_apply, σ.symm_apply_apply] at h4
end PadicSections.G.LocalCurveModels
