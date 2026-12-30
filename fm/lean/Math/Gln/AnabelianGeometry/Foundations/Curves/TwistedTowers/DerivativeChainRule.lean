import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

namespace PadicSections.G.DerivationChainRule₂

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem derivation_pow_char_mul_pow {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (p : ℕ) [CharP F p]
    (δ : Derivation Ω F F) (a t : F) (i : ℕ) :
    δ (a ^ p * t ^ i) = a ^ p * ((i : F) * t ^ (i - 1) * δ t) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, mul_zero, add_zero]
  ring

theorem dpow {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (p : ℕ) [CharP F p]
    (δ : Derivation Ω F F) (a : F) : δ (a ^ p) = 0 := by
  rw [Derivation.leibniz_pow]
  simp [nsmul_eq_mul, CharP.cast_eq_zero]

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {C C₁ : Cv k Ω} (p : ℕ)
  [CharP C.F p] [CharP C₁.F p] (Θ : C.F ≃+* C₁.F) (Δ : CoordinateDerivation₂ C) (Δ₁ : CoordinateDerivation₂ C₁)

theorem hne (H1 : ∀ f : C₁.F, Δ₁.dr f = 0 ↔ ∃ e : C₁.F, f = e ^ p) : Δ₁.dr (Θ Δ.t₀) ≠ 0 := by
  intro h0
  obtain ⟨e, he⟩ := (H1 _).1 h0
  have ht : Δ.t₀ = (Θ.symm e) ^ p := by
    apply Θ.injective; rw [map_pow, RingEquiv.apply_symm_apply, he]
  have h1 := Δ.h₁
  rw [ht, dpow p Δ.dr] at h1
  exact zero_ne_one h1

theorem hdr (H2 : ∀ τ' : C₁.F, Δ₁.dr τ' ≠ 0 → ∀ f : C₁.F, ∃! a : Fin p → C₁.F,
      f = ∑ i, a i ^ p * τ' ^ (i : ℕ))
    (hn : Δ₁.dr (Θ Δ.t₀) ≠ 0) (h : C.F) :
    Δ₁.dr (Θ h) = Δ₁.dr (Θ Δ.t₀) * Θ (Δ.dr h) := by
  obtain ⟨a, ha, -⟩ := H2 _ hn (Θ h)
  have h' : h = ∑ i, (Θ.symm (a i)) ^ p * Δ.t₀ ^ (i : ℕ) := by
    apply Θ.injective
    rw [ha, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_pow, RingEquiv.apply_symm_apply]
  have e1 : Δ₁.dr (Θ h) = ∑ i, a i ^ p * (((i : ℕ) : C₁.F) * (Θ Δ.t₀) ^ ((i : ℕ) - 1) * Δ₁.dr (Θ Δ.t₀)) := by
    rw [ha, map_sum]
    exact Finset.sum_congr rfl fun i _ => derivation_pow_char_mul_pow p Δ₁.dr _ _ _
  have e2 : Δ.dr h = ∑ i, (Θ.symm (a i)) ^ p * (((i : ℕ) : C.F) * Δ.t₀ ^ ((i : ℕ) - 1) * 1) := by
    conv_lhs => rw [h']
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [derivation_pow_char_mul_pow p Δ.dr, Δ.h₁]
  rw [e1, e2, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, RingEquiv.apply_symm_apply, map_mul, map_mul, map_natCast, map_pow, map_one]
  ring

end PadicSections.G.DerivationChainRule₂
