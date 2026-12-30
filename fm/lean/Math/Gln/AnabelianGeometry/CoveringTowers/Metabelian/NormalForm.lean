import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Gluing
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Shape

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian

open Matrix

variable {p n : ℕ} [Fact p.Prime] {O : Type} [Monoid O] {τ : O → Total p n}

theorem IsDatum.hasNormalForm {σ : O →* Matrix (Index n) (Index n) (Plane p)} (h : IsDatum τ σ) :
    HasNormalForm τ := by
  have hp : p ≠ 2 := by have := h.prime; omega
  obtain ⟨Θ, r, symmetric, polar, chart, trace, conj⟩ := Bundle.exists_bundle h
  obtain ⟨μ, rfl, order, sq, covariant⟩ := symmetric.exists_eq_pole polar hp
  obtain ⟨a, b, rfl, dot, const, primitive⟩ := covariant.exists_factors hp order sq
  exact ⟨a, b, r, dot, const, primitive, chart, trace, by rwa [Bundle.transition_eq]⟩

end MainClauses.AnabelianReciprocity.Tower.Metabelian
