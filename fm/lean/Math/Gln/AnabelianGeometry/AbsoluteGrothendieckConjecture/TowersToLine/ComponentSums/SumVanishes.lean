import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.ComponentSums.HyperplaneSum

namespace AbsoluteGrothendieck.TowerFormsPoints.ComponentSums
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

section
variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (R : Type) [Field R] [Algebra (RatFunc k) R]
  [FiniteDimensional (RatFunc k) R] [Algebra k R] [IsScalarTower k (RatFunc k) R]
  {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]

theorem finsum_hyperplanePointSet_eq_zero (hres : HyperplaneResidueSumZero k R) (hch : ChainStatement k R) {n : ℕ} (f : Fin n → R) (θ : Fin n → Ω)
    (hθ : AlgebraicIndependent k θ) (hf0 : f ≠ 0) (hfw : ∀ j, f j ∈ WW (0 : Dv k R)) (C : Subfield Ω)
    (H : (R →ₐ[k] Ω) → Fin n → Fin n → Ω)
    (hpt : ∀ φ ∈ HyperplanePointSet k f θ, ∃ (L : Subfield Ω) (D : Fin n → Ω → Ω), (∀ c : k, φ (algebraMap k R c) ∈ C) ∧
      (∀ a, φ a ∈ L) ∧ (∀ l, θ l ∈ L) ∧ ∀ k0, IsDer C L (D k0) ∧
        (∀ l, D k0 (θ l) = if k0 = l then θ l else 0) ∧
        ∀ j, H φ j k0 * θ k0 = φ (f j) * D k0 (φ (algebraMap (RatFunc k) R RatFunc.X))) :
    ∀ j k0, ∑ᶠ φ ∈ HyperplanePointSet k f θ, H φ j k0 = 0 := by
  obtain ⟨hfin, hS, hsum⟩ := hres Ω n f θ hθ hf0 hfw
  intro j k0
  have hθ0 : θ k0 ≠ 0 := hθ.linearIndependent.ne_zero k0
  have key : ∀ φ ∈ HyperplanePointSet k f θ, H φ j k0 = -(φ (f j * f k0) / ∑ l, θ l * φ (dx k R (f l))) := by
    intro φ hφ
    obtain ⟨L, D, hC, hL, hθL, hD⟩ := hpt φ hφ
    obtain ⟨hD1, hD2, hD3⟩ := hD k0
    have e := derivative_hyperplane_equation_eq_zero k R hch f θ φ hφ hD1 hC hL hθL k0 hD2
    have hS0 := hS φ hφ
    have e2 := hD3 j
    have e3 : D k0 (φ (algebraMap (RatFunc k) R RatFunc.X)) =
        -(θ k0 * φ (f k0)) / ∑ l, θ l * φ (dx k R (f l)) := by
      rw [eq_div_iff hS0]
      linear_combination e
    rw [e3] at e2
    rw [map_mul]
    field_simp
    field_simp at e2
    linear_combination e2
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have h2 := hsum j k0
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at h2
  rw [Finset.sum_congr rfl fun φ hφ => key φ ((Set.Finite.mem_toFinset hfin).mp hφ), Finset.sum_neg_distrib, h2,
    neg_zero]
end
end
end AbsoluteGrothendieck.TowerFormsPoints.ComponentSums
