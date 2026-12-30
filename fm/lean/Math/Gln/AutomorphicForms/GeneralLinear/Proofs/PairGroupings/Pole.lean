import Gln.AutomorphicForms.GeneralLinear.PairGroupings.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.PairGroupingPole
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.LogDerivativeDefs GeneralLinearForms.PairGroupings

theorem bd {X : Type} (M : Multiset X) (f : X → ℝ) (B : ℝ) (h : ∀ x ∈ M, f x < B) :
    ∃ σ : ℝ, σ < B ∧ ∀ x ∈ M, f x ≤ σ := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨B - 1, by linarith, by simp⟩
  | cons a M ih =>
    obtain ⟨σ, h1, h2⟩ := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    refine ⟨max σ (f a), max_lt h1 (h a (Multiset.mem_cons_self a M)), fun x hx => ?_⟩
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact le_max_right _ _
    · exact (h2 x hx).trans (le_max_left _ _)

theorem main : CuspidalPairFactorData → St_grp → St_pole := by
  intro hpf hgrp Θ hΘ k _ _ S m m' Y hT hm ⟨x₀, hx₀, hx₀Y, hx₀E⟩ hm'
  have hex : ∀ x : ℝ × Sys k × Sys k, ∃ (H : ℂ → ℂ) (u : ℝ) (e : ℕ), x ∈ m + m' → IsZeroFreePairContinuation S x.2.1 x.2.2 H u e := by
    intro x
    by_cases hx : x ∈ m + m'
    · obtain ⟨H, u, e, h⟩ := hpf Θ hΘ k S x.2.1 x.2.2 (hT.1 x hx).1 (hT.1 x hx).2
      exact ⟨H, u, e, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => (hx h).elim⟩
  choose H u e hP using hex
  obtain ⟨σ, hσ, hσ2⟩ := bd (m + m') (fun x => x.1) (1 + Y) (fun x hx => by
    rcases Multiset.mem_add.mp hx with h | h
    · have := hm x h
      show x.1 < 1 + Y
      linarith
    · exact hm' x h)
  have key := hgrp k S m m' H u e σ (fun x hx => ⟨(hP x hx).1, hσ2 x hx⟩) hT.2 ((1 + Y : ℝ) : ℂ) (by simpa using hσ)
  have hR : (m.map fun x => ((((1 + Y : ℝ) : ℂ)) - x.1 - 1 - u x * I) ^ e x).prod = 0 := by
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map]
    obtain ⟨h1, h2⟩ := (hP x₀ (Multiset.mem_add.mpr (Or.inl hx₀))).2.1.2 hx₀E
    exact ⟨x₀, hx₀, by rw [h1, h2, hx₀Y]; push_cast; ring⟩
  have hL : (m.map fun x => H x ((((1 + Y : ℝ) : ℂ)) - x.1)).prod ≠ 0 := by
    rw [Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map]
    rintro ⟨x, hx, h0⟩
    refine (hP x (Multiset.mem_add.mpr (Or.inl hx))).2.2 _ ?_ h0
    have := hm x hx
    simp
    linarith
  rw [hR, mul_zero, mul_eq_zero] at key
  have h0 := key.resolve_left hL
  rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
  obtain ⟨x, hx, hx0⟩ := h0
  have hPx := hP x (Multiset.mem_add.mpr (Or.inr hx))
  have he : e x = 1 := by
    have h1 : e x ≤ 1 := hPx.1.1
    have h2 : e x ≠ 0 := by
      intro h; rw [h, pow_zero] at hx0; exact one_ne_zero hx0
    omega
  rw [he, pow_one] at hx0
  have hre := congrArg Complex.re hx0
  have him := congrArg Complex.im hx0
  simp at hre him
  refine ⟨x, hx, by linarith, fun v hv => ?_⟩
  have := hPx.2.1.1 he v hv
  rw [this, him]
  simp [qs, cj]

end GeneralLinearForms.Proofs₂.PairGroupingPole
