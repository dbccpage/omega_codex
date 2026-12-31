import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
theorem exists_common_extension_field {l : ℕ} [Fact l.Prime] (k₀ : FinitePadicSubfield l) {n : ℕ} (ks : Fin n → FinitePadicSubfield l) :
    ∃ k : FinitePadicSubfield l, FieldPairCondition k₀ k ∧ ∀ i, (ks i).1 ≤ k.1 := by
  have h0 : FiniteDimensional ℚ_[l] k₀.1 := k₀.2
  have hi : ∀ i, FiniteDimensional ℚ_[l] (ks i).1 := fun i => (ks i).2
  set K : IntermediateField ℚ_[l] ℂ_[l] := k₀.1 ⊔ ⨆ i, (ks i).1 with hK
  have hKf : FiniteDimensional ℚ_[l] K := by
    have : FiniteDimensional ℚ_[l] (⨆ i, (ks i).1 : IntermediateField ℚ_[l] ℂ_[l]) :=
      IntermediateField.finiteDimensional_iSup_of_finite
    exact IntermediateField.finiteDimensional_sup _ _
  set L := IntermediateField.normalClosure ℚ_[l] K ℂ_[l] with hL
  have hLf : FiniteDimensional ℚ_[l] L := inferInstance
  have hKL : K ≤ L := IntermediateField.le_normalClosure K
  refine ⟨⟨L, hLf⟩, ⟨le_trans le_sup_left hKL, ?_⟩, fun i => le_trans (le_trans (le_iSup (fun i => (ks i).1) i) le_sup_right) hKL⟩
  intro σ hσ c
  let σ' : ℂ_[l] →ₐ[ℚ_[l]] ℂ_[l] := { σ.toRingHom with
    commutes' := fun r => hσ.2 _ (IntermediateField.algebraMap_mem k₀.1 r) }
  have hle : ∀ ν : ℂ_[l] →ₐ[ℚ_[l]] ℂ_[l], L.map ν ≤ L := by
    intro ν
    rw [IntermediateField.map_le_iff_le_comap, hL, normalClosure_def, iSup_le_iff]
    intro f
    rw [← IntermediateField.map_le_iff_le_comap, AlgHom.map_fieldRange]
    exact AlgHom.fieldRange_le_normalClosure _
  let σ'' : ℂ_[l] →ₐ[ℚ_[l]] ℂ_[l] := { σ.symm.toRingHom with
    commutes' := fun r => by
      have h := hσ.2 _ (IntermediateField.algebraMap_mem k₀.1 r)
      show σ.symm _ = _
      conv_lhs => rw [← h]
      exact σ.symm_apply_apply _ }
  constructor
  · intro hc
    change σ c ∈ L at hc
    change c ∈ L
    have : σ.symm (σ c) ∈ L := hle σ'' ⟨σ c, hc, rfl⟩
    rwa [σ.symm_apply_apply] at this
  · intro hc
    change c ∈ L at hc
    change σ c ∈ L
    exact hle σ' ⟨c, hc, rfl⟩
end PadicSections.G.LocalCurveModels
