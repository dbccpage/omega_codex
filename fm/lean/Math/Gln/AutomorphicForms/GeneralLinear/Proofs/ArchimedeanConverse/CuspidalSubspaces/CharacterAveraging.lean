import Mathlib

namespace GeneralLinearForms.Proofs₂.LevelAveraging

theorem tw {Γ : Type} [Group Γ] (X K : Subgroup Γ) (h : K.relIndex X ≠ 0) (χ : Γ → ℂ)
    (hm : ∀ x ∈ X, ∀ y ∈ X, χ (x * y) = χ x * χ y) (hKX : K ≤ X) (h1 : ∀ y ∈ K, χ y = 1) (h0 : ∀ x ∈ X, χ x ≠ 0)
    (φ : Γ → ℂ) (hφ : ∀ y ∈ K, ∀ g, φ (g * y) = φ g) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (ρ : ι → Γ), (∀ i, ρ i ∈ X) ∧
      ∀ x₀ ∈ X, ∀ g, ∑ i, χ (ρ i) * φ (g * x₀ * ρ i) = (χ x₀)⁻¹ * ∑ i, χ (ρ i) * φ (g * ρ i) := by
  have fi : (K.subgroupOf X).FiniteIndex := ⟨h⟩
  have : Finite (X ⧸ K.subgroupOf X) := Subgroup.finite_quotient_of_finiteIndex
  let _ := Fintype.ofFinite (X ⧸ K.subgroupOf X)
  refine ⟨X ⧸ K.subgroupOf X, inferInstance, ⟨((1 : X) : X ⧸ K.subgroupOf X)⟩, fun q => (q.out : Γ), fun q => q.out.2,
    fun x₀ hx g => ?_⟩
  rw [← Equiv.sum_comp (MulAction.toPerm (⟨x₀, hx⟩ : X)) (fun q : X ⧸ K.subgroupOf X => χ (q.out : Γ) * φ (g * (q.out : Γ))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [MulAction.toPerm_apply]
  show χ (q.out : Γ) * φ (g * x₀ * (q.out : Γ)) = (χ x₀)⁻¹ * (χ ((((⟨x₀, hx⟩ : X) • q).out : X) : Γ) *
    φ (g * ((((⟨x₀, hx⟩ : X) • q).out : X) : Γ)))
  obtain ⟨κ, hκ, e⟩ : ∃ κ ∈ K, ((((⟨x₀, hx⟩ : X) • q).out : X) : Γ) = x₀ * q.out * κ := by
    have e1 : (((⟨x₀, hx⟩ : X) * q.out : X) : X ⧸ K.subgroupOf X) = ((((⟨x₀, hx⟩ : X) • q).out : X) : X ⧸ K.subgroupOf X) := by
      rw [QuotientGroup.out_eq']
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      rfl
    have e2 := QuotientGroup.eq.1 e1
    rw [Subgroup.mem_subgroupOf] at e2
    refine ⟨_, e2, ?_⟩
    push_cast
    group
  have hq : (q.out : Γ) ∈ X := q.out.2
  rw [e, hm _ (X.mul_mem hx hq) _ (hKX hκ), hm _ hx _ hq, h1 κ hκ, ← mul_assoc g, hφ κ hκ, ← mul_assoc g]
  field_simp [h0 x₀ hx]

end GeneralLinearForms.Proofs₂.LevelAveraging
