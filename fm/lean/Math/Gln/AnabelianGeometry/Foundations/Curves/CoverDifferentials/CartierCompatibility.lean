import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverDifferentials.Statements

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace DerivationComposition

theorem derivation_comp_eq_dr_mul (hDe2 : DerivationStatementTwo) (p : ℕ) {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p k k Ω) (C C₁ : Cv k Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (j : C.F →ₐ[Ω] C₁.F)
    (D : Derivation Ω C₁.F C₁.F) (f : C.F) : D (j f) = j (Δ.dr f) * D (j Δ.t₀) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := hU.1
  have : CharP C₁.F p := charP_of_injective_algebraMap (algebraMap k C₁.F).injective p
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap k C.F).injective p
  obtain ⟨a, ha, -⟩ := (hDe2 p k k Ω hp hU C hC Δ).2.1 Δ.t₀ (by rw [Δ.h₁]; exact one_ne_zero) f
  subst ha
  simp only [map_sum, map_mul, map_pow, Derivation.leibniz, Derivation.leibniz_pow, Δ.h₁,
    nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, smul_eq_mul, mul_zero, add_zero,
    Finset.sum_mul, mul_one, map_natCast]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem iter_comp (hDe2 : DerivationStatementTwo) (p : ℕ) {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p k k Ω) (C C₁ : Cv k Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (j : C.F →ₐ[Ω] C₁.F) (Δ₁ : CoordinateDerivation₂ C₁)
    (ht : Δ₁.t₀ = j Δ.t₀) (n : ℕ) (h : C.F) : (⇑Δ₁.dr)^[n] (j h) = j ((⇑Δ.dr)^[n] h) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih,
      derivation_comp_eq_dr_mul hDe2 p hp hU C C₁ hC Δ j Δ₁.dr h, ← ht, Δ₁.h₁, mul_one]

theorem p1 (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) : Statements₄.P1 := by
  intro p k Ω _ _ _ hp hU C C₁ hC hC₁ Δ G _ _ hG j ρ hcov Δ₁ ht h
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := hU.1
  have : CharP C₁.F p := charP_of_injective_algebraMap (algebraMap k C₁.F).injective p
  have hc := (hCa0 p k k Ω hp hU C hC Δ).1 h
  have hw : (j (Δ.CartierOperator p h)) ^ p = -((⇑Δ₁.dr)^[p - 1] (j h)) := by
    rw [iter_comp hDe2 p hp hU C C₁ hC Δ j Δ₁ ht, ← map_pow, hc, map_neg]
  have hex : ∃ h' : C₁.F, h' ^ p = -((⇑Δ₁.dr)^[p - 1] (j h)) := ⟨_, hw⟩
  have e : Δ₁.CartierOperator p (j h) = Classical.choose hex := dif_pos hex
  rw [e]
  apply frobenius_inj C₁.F p
  simp only [frobenius_def]
  rw [Classical.choose_spec hex, hw]

end DerivationComposition

end PadicSections.G.Mv
