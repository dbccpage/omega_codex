import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaLayers.FiniteLayerStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerFrobenius.GaloisLayerFinite

noncomputable section

namespace PadicSections
namespace G

open B

def InertiaLiftFiniteGalois : Prop :=
  ∀ (L T : Type) [Field L] [Field T] [Algebra L T] [IsGalois L T] (V : ValuationSubring T)
    (E₁ E : IntermediateField L T), FiniteDimensional L E → IsGalois L E → E₁ ≤ E →
    ∀ σ : T ≃ₐ[L] T, (∀ y ∈ E₁, σ y ∈ V ↔ y ∈ V) → (∀ y ∈ E₁, y ∈ V → V.valuation (σ y - y) < 1) →
    ∃ τ : T ≃ₐ[L] T, (∀ y ∈ E₁, τ y = σ y) ∧ (∀ y ∈ E, τ y ∈ V ↔ y ∈ V) ∧
      (∀ y ∈ E, y ∈ V → V.valuation (τ y - y) < 1)

def InertiaLiftToWholeField : Prop :=
  ∀ (L T : Type) [Field L] [Field T] [Algebra L T] [IsGalois L T] (V : ValuationSubring T)
    (E₁ : IntermediateField L T), FiniteDimensional L E₁ →
    ∀ σ : T ≃ₐ[L] T, (∀ y ∈ E₁, σ y ∈ V ↔ y ∈ V) → (∀ y ∈ E₁, y ∈ V → V.valuation (σ y - y) < 1) →
    ∃ τ : T ≃ₐ[L] T, (∀ y ∈ E₁, τ y = σ y) ∧ (∀ y, τ y ∈ V ↔ y ∈ V) ∧
      (∀ y ∈ V, V.valuation (τ y - y) < 1)

theorem grdR1Trans_of (hLift : InertiaLiftToWholeField) : InertiaConditionPassesToLayer := by
  intro p l n g k₁ L A _ _ _ _ _ _ _ S O N U hU hH0 V hV σ hσ hkeep hin
  obtain ⟨_, _, _, _, _, _, _, _, hIn, _, hUo, hUH, _⟩ := hU
  haveI := tower_isGalois₂ (k := k₁) (A := A) (l := l) (Set.range S)
  have hUc : IsClosed (U : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) := U.isClosed_of_isOpen hUo
  let Uc : ClosedSubgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)) := ⟨U, hUc⟩
  have e : (IntermediateField.fixedField U).fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField Uc
  have hfin : FiniteDimensional L (IntermediateField.fixedField U) := by
    apply (InfiniteGalois.isOpen_iff_finite _).1
    rw [e]
    exact hUo
  obtain ⟨τ, hτσ, hτk, hτi⟩ := hLift L _ V _ hfin σ hkeep hin
  have hNle : N ≤ IntermediateField.fixedField U := by
    intro x hx
    rw [IntermediateField.mem_fixedField_iff]
    intro u hu
    exact (hUH hu) ⟨x, hx⟩
  have hτH : τ ∈ grdOneH N := by
    intro x
    show τ x = x
    rw [hτσ _ (hNle x.2)]
    exact hσ x
  have hτU : τ ∈ U := by
    apply hH0
    rcases hIn V hV τ hτk hτi with h1 | ⟨W, -, hW⟩
    · rw [h1]; exact Subgroup.one_mem _
    · apply Subgroup.le_topologicalClosure
      apply Subgroup.subset_closure
      exact Or.inr ⟨hτH, W, hW⟩
  have hfix : τ⁻¹ * σ ∈ U := by
    have : τ⁻¹ * σ ∈ (IntermediateField.fixedField U).fixingSubgroup := by
      intro x
      show (τ⁻¹ * σ) x = x
      rw [AlgEquiv.mul_apply]
      rw [← hτσ _ x.2]
      exact τ.symm_apply_apply _
    rw [e] at this
    exact this
  have := U.mul_mem hτU hfix
  simpa using this

end G
end PadicSections
