import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.JacobsonFormula

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)
variable (p : ℕ) [hp : Fact p.Prime] [CharP C.F p]

def DerivationEnd : Module.End Ω C.F := (Δ.dr : C.F →ₗ[Ω] C.F)

theorem iterate_dr_eq_derivationEnd_pow (n : ℕ) (x : C.F) : (⇑Δ.dr)^[n] x = (DerivationEnd Δ ^ n) x := by
  rw [Module.End.coe_pow]; rfl

theorem dr_pow_char_eq_zero (a : C.F) : Δ.dr (a ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

theorem iterate_dr_pow_char_mul (n : ℕ) (a h : C.F) : (⇑Δ.dr)^[n] (a ^ p * h) = a ^ p * (⇑Δ.dr)^[n] h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih, Derivation.leibniz,
      dr_pow_char_eq_zero, smul_zero, add_zero, smul_eq_mul]

theorem iterate_dr_neg (n : ℕ) (h : C.F) : (⇑Δ.dr)^[n] (-h) = -(⇑Δ.dr)^[n] h := by
  rw [iterate_dr_eq_derivationEnd_pow, iterate_dr_eq_derivationEnd_pow, map_neg]

theorem iterate_dr_add (n : ℕ) (h h' : C.F) :
    (⇑Δ.dr)^[n] (h + h') = (⇑Δ.dr)^[n] h + (⇑Δ.dr)^[n] h' := by
  rw [iterate_dr_eq_derivationEnd_pow, iterate_dr_eq_derivationEnd_pow, iterate_dr_eq_derivationEnd_pow, map_add]

theorem iterate_dr_sum {ι : Type} (s : Finset ι) (n : ℕ) (g : ι → C.F) :
    (⇑Δ.dr)^[n] (∑ i ∈ s, g i) = ∑ i ∈ s, (⇑Δ.dr)^[n] (g i) := by
  simp only [iterate_dr_eq_derivationEnd_pow, map_sum]

theorem iterate_dr_natCast_mul (n m : ℕ) (h : C.F) : (⇑Δ.dr)^[n] ((m : C.F) * h) = (m : C.F) * (⇑Δ.dr)^[n] h := by
  rw [iterate_dr_eq_derivationEnd_pow, iterate_dr_eq_derivationEnd_pow, ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]

theorem iterate_deriv_coordinate_pow (i : ℕ) : (⇑Δ.dr)^[i] (Δ.t₀ ^ i) = (i.factorial : C.F) ∧
    (⇑Δ.dr)^[i + 1] (Δ.t₀ ^ i) = 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : Δ.dr (Δ.t₀ ^ (i + 1)) = ((i + 1 : ℕ) : C.F) * Δ.t₀ ^ i := by
      rw [Derivation.leibniz_pow, Δ.h₁, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, mul_one]
    constructor
    · rw [Function.iterate_succ_apply, e, iterate_dr_natCast_mul, ih.1, Nat.factorial_succ, Nat.cast_mul]
    · rw [Function.iterate_succ_apply, e, iterate_dr_natCast_mul, ih.2, mul_zero]

theorem t_pow_lt {i n : ℕ} (h : i < n) : (⇑Δ.dr)^[n] (Δ.t₀ ^ i) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + (i + 1) := ⟨n - (i + 1), by omega⟩
  rw [Function.iterate_add_apply, (iterate_deriv_coordinate_pow Δ i).2]
  simp only [iterate_dr_eq_derivationEnd_pow, map_zero]

theorem wilson_factorial_cast_eq_neg_one : (((p - 1).factorial : ℕ) : C.F) = -1 := by
  have h := ZMod.wilsons_lemma (p := p)
  have e := map_natCast (ZMod.castHom (dvd_refl p) C.F) (p - 1).factorial
  rw [h, map_neg, map_one] at e
  exact e.symm

end PadicSections.G.Mv
