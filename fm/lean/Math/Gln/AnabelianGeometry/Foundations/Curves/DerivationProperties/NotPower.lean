import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.Derivation
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.UniformizerPowers

noncomputable section

open Classical Polynomial

namespace PadicSections.G
namespace DerivationNotPthPower

open PthPowerPolynomialEval PBasisDerivationConstruction DerivationTermValuation

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]

theorem natCast_pow (n : ℕ) : (n : F) ^ p = n := by
  rw [← frobenius_def, map_natCast]

theorem derivation_ev_eq_ev_derivative (dr : Derivation Ω F F) {t₀ : F} (h1 : dr t₀ = 1) (P : F[X]) :
    dr (ev p t₀ P) = ev p t₀ (derivative P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, derivative_add, map_add]
  | monomial n a =>
    have e1 : ev p t₀ (monomial n a) = a ^ p * t₀ ^ n := by
      simp [ev, eval₂_monomial, frobenius_def]
    have e2 : ev p t₀ (derivative (monomial n a)) = a ^ p * ((n : F) * t₀ ^ (n - 1)) := by
      rw [derivative_monomial]
      simp only [ev, coe_eval₂RingHom, eval₂_monomial, frobenius_def, mul_pow, natCast_pow]
      ring
    rw [e1, e2, Derivation.leibniz, der_pow (p := p) dr a, Derivation.leibniz_pow, h1]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, mul_one]

theorem const_of (P : F[X]) (hd : P.natDegree < p) (h0 : derivative P = 0) : P = C (P.coeff 0) := by
  ext n
  rw [coeff_C]
  split_ifs with hn
  · rw [hn]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    by_cases hm : m + 1 < p
    · have h2 := congrArg (fun Q => Q.coeff m) h0
      simp only [coeff_derivative, coeff_zero] at h2
      have hne : ((m : F) + 1) ≠ 0 := by
        have : ((m + 1 : ℕ) : F) ≠ 0 := by
          rw [Ne, CharP.cast_eq_zero_iff F p]
          exact fun hdv => absurd (Nat.le_of_dvd (Nat.succ_pos m) hdv) (by omega)
        simpa using this
      exact (mul_eq_zero.1 h2).resolve_right hne
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem clause1 (dr : Derivation Ω F F) {t₀ : F} (h1 : dr t₀ = 1)
    (hPb : ∀ f : F, ∃! a : Fin p → F, f = ∑ i, a i ^ p * t₀ ^ (i : ℕ)) (f : F) :
    dr f = 0 ↔ ∃ e : F, f = e ^ p := by
  constructor
  · intro hf
    obtain ⟨a, ha, -⟩ := hPb f
    set P : F[X] := ∑ i : Fin p, C (a i) * X ^ (i : ℕ) with hP
    have hfP : f = ev p t₀ P := by rw [hP, ev_fin]; exact ha
    have hdeg : P.natDegree < p := by
      by_cases hP0 : P = 0
      · rw [hP0, natDegree_zero]; exact hp.out.pos
      · exact (natDegree_lt_iff_degree_lt hP0).2 (degree_sum_fin_lt a)
    have hd : ev p t₀ (derivative P) = 0 := by rw [← derivation_ev_eq_ev_derivative dr h1, ← hfP, hf]
    have hdv := dvd_of_ev hPb _ hd
    have hd0 : derivative P = 0 := by
      refine eq_zero_of_dvd_of_natDegree_lt hdv ?_
      rw [natDegree_X_pow_sub_C]
      exact lt_of_le_of_lt (natDegree_derivative_le P) (by omega)
    refine ⟨P.coeff 0, ?_⟩
    rw [hfP, const_of P hdeg hd0]
    simp [ev, frobenius_def]
  · rintro ⟨e, rfl⟩
    exact der_pow dr e

theorem not_pow (dr : Derivation Ω F F) {τ : F} (h : dr τ ≠ 0) : ¬ ∃ e : F, τ = e ^ p := by
  rintro ⟨e, rfl⟩
  exact h (der_pow dr e)

end DerivationNotPthPower
end PadicSections.G
