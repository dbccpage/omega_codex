import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.HeightTwoPeriods.FrobeniusOnPeriod
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

theorem periodFrobeniusEigenvalue_holds (hN1 : N1) (hN3 : N3) (hL2 : L2) (hL3 : L3) (hW2 : W2) : PeriodFrobeniusEigenvalue := by
  intro l f _ k ρ R K _ _ P D C _ V lam ε hΓ hlam hlam2 hD hLf
  obtain ⟨K', _, C', ψ, L', hC'ι, hψ, hLo', hlgd⟩ := V.hat
  have hCι := V.md.1
  have hl := (Fact.out : l.Prime)
  have hlam1 : ‖lam‖ ≤ 1 := by
    by_contra hc
    push Not at hc
    have e := congrArg norm hlam2
    rw [norm_pow] at e
    have h2 : 1 < l ^ 2 := Nat.one_lt_pow two_ne_zero hl.one_lt
    have := pow_lt_pow_right₀ hc h2
    rw [pow_one, e] at this
    exact lt_irrefl _ this
  let lamO : IntegerSubring₃ k := ⟨lam, Subring.subset_closure ⟨hlam, hlam1⟩⟩
  let O₀ : Subring (IntegerSubring₃ k) := Subring.closure {lamO}
  have hmap : O₀.map (IntegerSubring₃ k).subtype = Subring.closure {lam} := by
    rw [RingHom.map_closure, Set.image_singleton]; rfl
  have hD0 : ∀ p j i, D.a p j i ∈ O₀ := by
    intro p j i
    have hj : j = 0 := Fin.fin_one_eq_zero j
    subst hj
    have h1 := hD p i
    rw [← hmap] at h1
    obtain ⟨y, hy, hye⟩ := Subring.mem_map.mp h1
    rwa [← Subtype.val_injective hye]
  have hfix : ∀ y : IntegerSubring₃ k, y ∈ O₀ → ∃ h : C'.ι y ∈ P.R₀, P.φ ⟨_, h⟩ = ⟨_, h⟩ := by
    intro y hy
    induction hy using Subring.closure_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [hC'ι lamO hlam]
      exact (P.cs ⟨lam, hlam⟩).2.2.2.2.2 (Or.inl (Subtype.ext hlam2))
    | zero => exact ⟨by rw [map_zero]; exact zero_mem _, by
        have e : (⟨C'.ι 0, by rw [map_zero]; exact zero_mem _⟩ : P.R₀) = 0 := Subtype.ext (map_zero _)
        rw [e, map_zero]⟩
    | one => exact ⟨by rw [map_one]; exact one_mem _, by
        have e : (⟨C'.ι 1, by rw [map_one]; exact one_mem _⟩ : P.R₀) = 1 := Subtype.ext (map_one _)
        rw [e, map_one]⟩
    | add x y _ _ hx hy =>
      obtain ⟨h1, e1⟩ := hx
      obtain ⟨h2, e2⟩ := hy
      refine ⟨by rw [map_add]; exact add_mem h1 h2, ?_⟩
      have e : (⟨C'.ι (x + y), by rw [map_add]; exact add_mem h1 h2⟩ : P.R₀) = ⟨_, h1⟩ + ⟨_, h2⟩ :=
        Subtype.ext (map_add _ _ _)
      rw [e, map_add, e1, e2]
    | neg x _ hx =>
      obtain ⟨h1, e1⟩ := hx
      refine ⟨by rw [map_neg]; exact neg_mem h1, ?_⟩
      have e : (⟨C'.ι (-x), by rw [map_neg]; exact neg_mem h1⟩ : P.R₀) = -⟨_, h1⟩ := Subtype.ext (map_neg _ _)
      rw [e, map_neg, e1]
    | mul x y _ _ hx hy =>
      obtain ⟨h1, e1⟩ := hx
      obtain ⟨h2, e2⟩ := hy
      refine ⟨by rw [map_mul]; exact mul_mem h1 h2, ?_⟩
      have e : (⟨C'.ι (x * y), by rw [map_mul]; exact mul_mem h1 h2⟩ : P.R₀) = ⟨_, h1⟩ * ⟨_, h2⟩ :=
        Subtype.ext (map_mul _ _ _)
      rw [e, map_mul, e1, e2]
  have hsι : ∀ c : O₀, ‖c‖ ≤ 1 → ‖P.s ((CoverRestrictCoefficients O₀ hD0 C).ι c) - (CoverRestrictCoefficients O₀ hD0 C').ι c‖ ≤ ρ := fun c hc => by
    obtain ⟨hk, -⟩ := mem_and_norm_le_one_of_Ob k (c : IntegerSubring₃ k)
    show ‖P.s (C.ι c) - C'.ι c‖ ≤ ρ
    rw [hC'ι _ hk, hCι]; exact ((P.cs ⟨((c : IntegerSubring₃ k) : ℂ_[l]), hk⟩).2.2.2.2.1 hc).2.1
  intro x
  exact exists_period_mem_frobenius_eq_smul hN1 hN3 hL2 hL3 hW2 P (CoverRestrictCoefficients O₀ hD0 C) (CoverRestrictCoefficients O₀ hD0 C') ψ hψ L' hLo'
    (fun c => (hfix c c.2).1) (fun c => (hfix c c.2).2) hsι ε hLf (V.lg (0, 0)) (hlgd (0, 0)) x

end PadicSections.G.LocalCurveModels
