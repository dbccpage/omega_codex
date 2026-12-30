import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicComplex.IsometricExtension
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

theorem G0_E_isoInv {l : ℕ} [Fact l.Prime] (τ : Au l) (h : Iso τ) : Iso τ⁻¹ := fun z => by
  have := h (τ⁻¹ z)
  rw [show τ (τ⁻¹ z) = z from τ.apply_symm_apply z] at this
  exact this.symm

theorem G0_E_isoMul {l : ℕ} [Fact l.Prime] (σ τ : Au l) (hσ : Iso σ) (hτ : Iso τ) :
    Iso (σ * τ) := fun z => by
  show ‖σ (τ z)‖ = ‖z‖
  rw [hσ, hτ]

theorem exists_stable_field_transversal {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) : ∃ k' : FinitePadicSubfield l, k.1 ≤ k'.1 ∧
    (∀ σ : Au l, Iso σ → ∀ a ∈ k'.1, σ a ∈ k'.1) ∧ ∃ T, IsCosetTransversal₃ Iso (IsIsometryFixingField k') T := by
  have : FiniteDimensional ℚ_[l] k.1 := k.2
  let K' : IntermediateField ℚ_[l] ℂ_[l] := IntermediateField.normalClosure ℚ_[l] k.1 ℂ_[l]
  have hfd : FiniteDimensional ℚ_[l] K' := inferInstance
  have hmap : ∀ σ : Au l, Iso σ → ∀ a ∈ K', σ a ∈ K' := by
    intro σ h a ha
    have hle : K'.map (isometryAlgHom₂ σ h) ≤ K' := by
      show (IntermediateField.normalClosure ℚ_[l] k.1 ℂ_[l]).map (isometryAlgHom₂ σ h) ≤ _
      rw [normalClosure_def, IntermediateField.map_iSup]
      refine iSup_le fun f => ?_
      rintro x ⟨y, ⟨z, rfl⟩, rfl⟩
      exact AlgHom.fieldRange_le_normalClosure ((isometryAlgHom₂ σ h).comp f) ⟨z, rfl⟩
    exact hle ⟨a, ha, rfl⟩
  refine ⟨⟨K', hfd⟩, IntermediateField.le_normalClosure k.1, hmap, ?_⟩
  have hex : ∀ g : K' ≃ₐ[ℚ_[l]] K', ∃ σ : Au l, Iso σ ∧ ∀ a : K', σ a = g a := fun g =>
    exists_isometric_aut_extending K' (K'.val.comp g.toAlgHom) inferInstance
  choose τ hτi hτa using hex
  have : Finite (K' ≃ₐ[ℚ_[l]] K') := inferInstance
  let T : Finset (Au l) := (Set.finite_range τ).toFinset
  refine ⟨T, fun x hx => ?_, fun σ hσ => ?_⟩
  · obtain ⟨g, rfl⟩ := (Set.finite_range τ).mem_toFinset.1 hx
    exact hτi g
  let φ : K' →ₐ[ℚ_[l]] K' :=
    ((isometryAlgHom₂ σ hσ).comp K'.val).codRestrict K'.toSubalgebra (fun a => hmap σ hσ a a.2)
  have hb : Function.Bijective φ := Algebra.IsAlgebraic.algHom_bijective φ
  let g : K' ≃ₐ[ℚ_[l]] K' := AlgEquiv.ofBijective φ hb
  have hg : ∀ a : K', (g a : ℂ_[l]) = σ a := fun a => rfl
  have key : ∀ τ' : Au l, Iso τ' → (∀ a ∈ K', τ' a = σ a) → IsIsometryFixingField ⟨K', hfd⟩ (τ'⁻¹ * σ) := by
    intro τ' hτ' hag
    refine ⟨G0_E_isoMul _ _ (G0_E_isoInv τ' hτ') hσ, fun a ha => ?_⟩
    show τ'.symm (σ a) = a
    rw [← hag a ha]; exact τ'.symm_apply_apply a
  refine ⟨τ g, ⟨(Set.finite_range τ).mem_toFinset.2 ⟨g, rfl⟩, key _ (hτi g)
    (fun a ha => by rw [hτa g ⟨a, ha⟩, hg])⟩, ?_⟩
  rintro τ' ⟨hτ'T, hQ⟩
  obtain ⟨g', rfl⟩ := (Set.finite_range τ).mem_toFinset.1 hτ'T
  have hfix : ∀ a ∈ K', σ a = τ g' a := fun a ha => by
    have := hQ.2 a ha
    have e : (τ g')⁻¹ (σ a) = a := this
    calc σ a = τ g' ((τ g')⁻¹ (σ a)) := ((τ g').apply_symm_apply _).symm
      _ = τ g' a := by rw [e]
  have : g' = g := by
    ext a
    rw [← hτa g' a, ← hfix a a.2, hg]
  rw [this]

end PadicSections.G.SectionDatumSenTheory
