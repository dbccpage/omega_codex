import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.TeichmullerCharacter
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.QuadraticSumNonzero
import Gln.AnabelianGeometry.Foundations.FieldTheory.KloostermanSumsCharTwo.TracePolynomial

namespace PadicSections
namespace G

open Finset

variable (PP : ValuationSubring (AlgebraicClosure ℚ)) {F : Type} [Field F] [Fintype F]
  (τ : F →+* IsLocalRing.ResidueField PP)

theorem invTeichmullerCharacter_pow (x : F) (n : ℕ) :
    InvTeichmullerCharacter PP τ (x ^ n) = InvTeichmullerCharacter PP τ x ^ n := by
  induction n with
  | zero => simp [invTeichmullerCharacter_one]
  | succ n ih => rw [pow_succ, invTeichmullerCharacter_mul, ih, pow_succ]

theorem invTeichmullerCharacter_pow_63_eq_one (hq : Fintype.card F = 64) (x : F) (hx : x ≠ 0) :
    InvTeichmullerCharacter PP τ x ^ 63 = 1 := by
  have := (invTeichmullerCharacter_spec PP τ x hx).1; rwa [hq] at this

theorem invTeichmullerCharacter_pow_64_eq_self (hq : Fintype.card F = 64) (x : F) :
    InvTeichmullerCharacter PP τ x ^ 64 = InvTeichmullerCharacter PP τ x := by
  by_cases hx : x = 0
  · subst hx; simp [invTeichmullerCharacter_zero]
  · rw [pow_succ, invTeichmullerCharacter_pow_63_eq_one PP τ hq x hx, one_mul]

theorem invTeichmullerCharacter_inv_eq_pow_62 (hq : Fintype.card F = 64) (x : F) :
    InvTeichmullerCharacter PP τ x⁻¹ = InvTeichmullerCharacter PP τ x ^ 62 := by
  by_cases hx : x = 0
  · subst hx; simp [invTeichmullerCharacter_zero]
  · have h1 : InvTeichmullerCharacter PP τ x⁻¹ * InvTeichmullerCharacter PP τ x = 1 := by
      rw [← invTeichmullerCharacter_mul, inv_mul_cancel₀ hx, invTeichmullerCharacter_one]
    have h2 := invTeichmullerCharacter_pow_63_eq_one PP τ hq x hx
    linear_combination (InvTeichmullerCharacter PP τ x ^ 62) * h1 - InvTeichmullerCharacter PP τ x⁻¹ * h2

theorem sum_invTeichmullerCharacter_pow_eq_zero (g : F) (hg : orderOf g = 63) (K : ℕ) (hK : ¬ 63 ∣ K) :
    ∑ x : F, InvTeichmullerCharacter PP τ x ^ K = 0 := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have hne : ((InvTeichmullerCharacter PP τ g ^ K : PP) : AlgebraicClosure ℚ) ≠ 1 := by
    intro h
    have h' : InvTeichmullerCharacter PP τ (g ^ K) = 1 := by
      rw [invTeichmullerCharacter_pow]; exact Subtype.ext h
    have := eq_one_of_invTeichmullerCharacter_eq_one PP τ _ (pow_ne_zero _ hg0) h'
    exact hK (hg ▸ orderOf_dvd_of_pow_eq_one this)
  have := sum_eq_zero_of_map_mul_of_ne_one (fun x : F => ((InvTeichmullerCharacter PP τ x ^ K : PP) : AlgebraicClosure ℚ))
    (fun a b => by simp only [invTeichmullerCharacter_mul, mul_pow]; push_cast; rfl) g hg0 hne
  apply Subtype.ext
  push_cast
  exact this

theorem sum_tracePoly_mul_char_cube_eq_zero (hq : Fintype.card F = 64) (g : F) (hg : orderOf g = 63) (t : F) :
    ∑ x : F, (TracePoly64 (InvTeichmullerCharacter PP τ x⁻¹) + TracePoly64 (InvTeichmullerCharacter PP τ (t * x⁻¹)⁻¹)) *
      InvTeichmullerCharacter PP τ x ^ 3 = 0 := by
  have e : ∀ x : F, (t * x⁻¹)⁻¹ = x * t⁻¹ := fun x => by rw [mul_inv, inv_inv, mul_comm]
  simp_rw [e, invTeichmullerCharacter_mul, invTeichmullerCharacter_inv_eq_pow_62 PP τ hq]
  generalize InvTeichmullerCharacter PP τ t ^ 62 = c
  unfold TracePoly64
  ring_nf
  simp only [sum_add_distrib, ← sum_mul]
  simp (disch := norm_num) only [sum_invTeichmullerCharacter_pow_eq_zero PP τ g hg]
  simp

end G
end PadicSections
