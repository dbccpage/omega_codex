import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace QuadraticPolyCharacterMul

variable {F : Type} [Field F]

lemma a1_eq (f : F[X]) :
    (if 1 ≤ f.natDegree then f.coeff (f.natDegree - 1) else 0) = f.reverse.coeff 1 := by
  rw [coeff_reverse]
  split_ifs with h
  · rw [revAt_le h]
  · rw [revAt_eq_self_of_lt (by omega)]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma a2_eq (f : F[X]) :
    (if 2 ≤ f.natDegree then f.coeff (f.natDegree - 2) else 0) = f.reverse.coeff 2 := by
  rw [coeff_reverse]
  split_ifs with h
  · rw [revAt_le h]
  · rw [revAt_eq_self_of_lt (by omega)]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma lam_eq (ψ χ : F → AlgebraicClosure ℚ) (t₀ : F) (f : F[X]) :
    QuadraticPolyCharacter ψ χ t₀ f = ψ (f.reverse.coeff 1 ^ 2 - 2 * f.reverse.coeff 2 - t₀ * f.reverse.coeff 1) *
      χ ((-1) ^ f.natDegree * f.coeff 0) := by
  unfold QuadraticPolyCharacter
  dsimp only
  rw [a1_eq, a2_eq]

lemma rev_coeff1 (f g : F[X]) (hf : f.Monic) (hg : g.Monic) :
    (f * g).reverse.coeff 1 = f.reverse.coeff 1 + g.reverse.coeff 1 := by
  rw [reverse_mul_of_domain, coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp [coeff_zero_reverse, hf.leadingCoeff, hg.leadingCoeff]
  ring

lemma rev_coeff2 (f g : F[X]) (hf : f.Monic) (hg : g.Monic) :
    (f * g).reverse.coeff 2 =
      f.reverse.coeff 2 + g.reverse.coeff 2 + f.reverse.coeff 1 * g.reverse.coeff 1 := by
  rw [reverse_mul_of_domain, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ]
  simp [coeff_zero_reverse, hf.leadingCoeff, hg.leadingCoeff]
  ring

end QuadraticPolyCharacterMul

theorem quadraticPolyCharacter_mul {F : Type} [Field F] {ψ χ : F → AlgebraicClosure ℚ} (t₀ : F)
    (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b) (cmul : ∀ a b, χ (a * b) = χ a * χ b)
    (f g : F[X]) (hf : f.Monic) (hg : g.Monic) :
    QuadraticPolyCharacter ψ χ t₀ (f * g) = QuadraticPolyCharacter ψ χ t₀ f * QuadraticPolyCharacter ψ χ t₀ g := by
  rw [QuadraticPolyCharacterMul.lam_eq, QuadraticPolyCharacterMul.lam_eq, QuadraticPolyCharacterMul.lam_eq,
    QuadraticPolyCharacterMul.rev_coeff1 f g hf hg, QuadraticPolyCharacterMul.rev_coeff2 f g hf hg,
    hf.natDegree_mul hg, Polynomial.mul_coeff_zero]
  have e1 : (f.reverse.coeff 1 + g.reverse.coeff 1) ^ 2 -
      2 * (f.reverse.coeff 2 + g.reverse.coeff 2 + f.reverse.coeff 1 * g.reverse.coeff 1) -
      t₀ * (f.reverse.coeff 1 + g.reverse.coeff 1) =
      (f.reverse.coeff 1 ^ 2 - 2 * f.reverse.coeff 2 - t₀ * f.reverse.coeff 1) +
      (g.reverse.coeff 1 ^ 2 - 2 * g.reverse.coeff 2 - t₀ * g.reverse.coeff 1) := by ring
  have e2 : (-1 : F) ^ (f.natDegree + g.natDegree) * (f.coeff 0 * g.coeff 0) =
      ((-1) ^ f.natDegree * f.coeff 0) * ((-1) ^ g.natDegree * g.coeff 0) := by ring
  rw [e1, e2, hadd, cmul]
  ring

theorem quadraticPolyCharacter_one {F : Type} [Field F] {ψ χ : F → AlgebraicClosure ℚ} (t₀ : F)
    (h0 : ψ 0 = 1) (c1 : χ 1 = 1) : QuadraticPolyCharacter ψ χ t₀ 1 = 1 := by
  rw [QuadraticPolyCharacterMul.lam_eq]
  have h1 : (1 : F[X]).reverse = 1 := by
    simpa using Polynomial.reverse_C (1 : F)
  rw [h1]
  simp [h0, c1, Polynomial.coeff_one]

end G
end PadicSections
