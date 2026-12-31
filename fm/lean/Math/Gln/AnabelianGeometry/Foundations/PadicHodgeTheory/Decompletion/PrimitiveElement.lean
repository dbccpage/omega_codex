import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily

noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime]

def AutEqualizerField₂ (σ τ : Au l) (h : ∀ a : ℚ_[l], σ (algebraMap ℚ_[l] ℂ_[l] a) = τ (algebraMap ℚ_[l] ℂ_[l] a)) :
    IntermediateField ℚ_[l] ℂ_[l] where
  carrier := {x | σ x = τ x}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [map_mul, map_mul, ha, hb]
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [map_add, map_add, ha, hb]
  zero_mem' := by simp
  algebraMap_mem' := h
  inv_mem' := by
    intro x hx
    simp only [Set.mem_setOf_eq] at *
    rw [map_inv₀, map_inv₀, hx]

theorem T7_Y_prim (K : IntermediateField ℚ_[l] ℂ_[l]) [FiniteDimensional ℚ_[l] K] :
    ∃ θ ∈ K, ∀ σ τ : Au l, (∀ a : ℚ_[l], σ (algebraMap ℚ_[l] ℂ_[l] a) = algebraMap ℚ_[l] ℂ_[l] a) →
      (∀ a : ℚ_[l], τ (algebraMap ℚ_[l] ℂ_[l] a) = algebraMap ℚ_[l] ℂ_[l] a) →
      σ θ = τ θ → ∀ x ∈ K, σ x = τ x := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ_[l] K
  refine ⟨(α : ℂ_[l]), α.2, fun σ τ hσ hτ hθ x hx => ?_⟩
  have hb : ∀ a : ℚ_[l], σ (algebraMap ℚ_[l] ℂ_[l] a) = τ (algebraMap ℚ_[l] ℂ_[l] a) :=
    fun a => by rw [hσ, hτ]
  have hle : IntermediateField.adjoin ℚ_[l] {(α : ℂ_[l])} ≤ AutEqualizerField₂ σ τ hb := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact hθ
  have hxK : (⟨x, hx⟩ : K) ∈ IntermediateField.adjoin ℚ_[l] {α} := by
    rw [hα]; exact IntermediateField.mem_top
  have hmap : x ∈ (IntermediateField.adjoin ℚ_[l] {α}).map K.val :=
    ⟨⟨x, hx⟩, hxK, rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at hmap
  exact hle hmap

end PadicSections.G.SectionDatumSenTheory
