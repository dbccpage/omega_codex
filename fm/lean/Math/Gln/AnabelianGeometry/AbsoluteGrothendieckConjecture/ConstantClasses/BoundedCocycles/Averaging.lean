import Mathlib

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles
noncomputable section

theorem coboundary_of_coboundary_on_finiteIndex₂ {K Γ : Type} [Field K] [CharZero K] [Group Γ] [MulSemiringAction Γ K]
    (f : Γ → K) (hf : ∀ σ τ, f (σ * τ) = f σ + σ • f τ) (H : Subgroup Γ) (hH : H.FiniteIndex)
    (D : K) (hD : ∀ σ ∈ H, f σ = D - σ • D) : ∃ D' : K, ∀ σ, f σ = D' - σ • D' := by
  classical
  set f' : Γ → K := fun σ => f σ - (D - σ • D) with hf'
  have hc : ∀ σ τ, f' (σ * τ) = f' σ + σ • f' τ := by
    intro σ τ; simp only [hf', hf, smul_sub, mul_smul]; ring
  have h0 : ∀ σ ∈ H, f' σ = 0 := fun σ hσ => by simp [hf', hD σ hσ]
  have hcos : ∀ σ τ, (QuotientGroup.mk σ : Γ ⧸ H) = QuotientGroup.mk τ → f' τ = f' σ := by
    intro σ τ h
    have hm : σ⁻¹ * τ ∈ H := QuotientGroup.eq.mp h
    have : τ = σ * (σ⁻¹ * τ) := by group
    rw [this, hc, h0 _ hm, smul_zero, add_zero]
  have : Finite (Γ ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (Γ ⧸ H) := Fintype.ofFinite _
  set F : Γ ⧸ H → K := fun q => f' q.out with hF
  have hFmk : ∀ τ : Γ, F (QuotientGroup.mk τ) = f' τ := by
    intro τ; simp only [hF]; exact hcos _ _ (by simp)
  set N : ℕ := Fintype.card (Γ ⧸ H) with hN
  have hNne : (N : K) ≠ 0 := by
    have : 0 < N := Fintype.card_pos
    exact_mod_cast this.ne'
  set S : K := ∑ q, F q with hS
  have hσS : ∀ σ : Γ, σ • S = S - N * f' σ := by
    intro σ
    have h1 : ∀ q : Γ ⧸ H, σ • F q = F (σ • q) - f' σ := by
      intro q
      have hq : σ • q = QuotientGroup.mk (σ * q.out) := by
        conv_lhs => rw [← QuotientGroup.out_eq' q]
        rfl
      rw [hq, hFmk, hc]; simp [hF]
    rw [hS, Finset.smul_sum]
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    exact Equiv.sum_comp (MulAction.toPerm σ) F
  refine ⟨D + (N : K)⁻¹ * S, fun σ => ?_⟩
  have hinv : σ • ((N : K)⁻¹) = (N : K)⁻¹ := by
    have hn : σ • (N : K) = N := by
      have := map_natCast (MulSemiringAction.toRingHom Γ K σ) N
      exact this
    rw [smul_inv'', hn]
  have hfσ : f σ = f' σ + (D - σ • D) := by simp [hf']
  rw [smul_add, smul_mul', hinv, hσS, hfσ]
  field_simp
  ring

end
end AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles
