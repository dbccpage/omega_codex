import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.CoefficientMatrix
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.DistinctOrdersModP
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.Main

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

section
variable {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]

theorem wilson_cast_factorial_eq_neg_one : (((p - 1).factorial : ℕ) : F) = -1 := by
  have h := ZMod.wilsons_lemma (p := p)
  have := congrArg (ZMod.castHom (dvd_refl p) F) h
  rw [map_natCast, map_neg, map_one] at this
  exact this

theorem prime_dvd_descFactorial_pred {n : ℕ} (h1 : p ≤ n) (h2 : n ≤ 2 * p - 2) : p ∣ n.descFactorial (p - 1) := by
  have hp := (Fact.out : p.Prime)
  have hk : p - 1 ≤ n := by omega
  have he : n.factorial = (n - (p - 1)).factorial * n.descFactorial (p - 1) :=
    (Nat.factorial_mul_descFactorial hk).symm
  have hdn : p ∣ n.factorial := (hp.dvd_factorial).mpr h1
  rw [he] at hdn
  rcases (Nat.Prime.dvd_mul hp).mp hdn with h | h
  · have h3 := (Nat.Prime.dvd_factorial hp).mp h
    have := hp.two_le
    omega
  · exact h

end

theorem deriv_const_mul_pow_div {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)
    (τ : C.F) (hτ : Δ.dr τ ≠ 0) (e : C.F) (he : Δ.dr e = 0) (m : ℕ) :
    Δ.dr (e * τ ^ m) / Δ.dr τ = e * (m : C.F) * τ ^ (m - 1) := by
  rw [Derivation.leibniz, he, smul_zero, add_zero, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul]
  field_simp

theorem iterate_deriv_const_mul_pow {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)
    (τ : C.F) (hτ : Δ.dr τ ≠ 0) (e : C.F) (he : Δ.dr e = 0) (n : ℕ) :
    ∀ k : ℕ, (fun f => Δ.dr f / Δ.dr τ)^[k] (e * τ ^ n) =
      e * (n.descFactorial k : C.F) * τ ^ (n - k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hc : Δ.dr (e * (n.descFactorial k : C.F)) = 0 := by
      rw [Derivation.leibniz, he, Derivation.map_natCast, smul_zero, smul_zero, add_zero]
    rw [deriv_const_mul_pow_div Δ τ hτ _ hc, Nat.descFactorial_succ]
    push_cast
    rw [show n - k - 1 = n - (k + 1) by omega]
    ring

end PadicSections.G
