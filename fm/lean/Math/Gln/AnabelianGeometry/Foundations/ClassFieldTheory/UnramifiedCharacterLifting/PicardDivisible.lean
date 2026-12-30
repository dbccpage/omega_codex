import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.TransportStatements
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.PicardDivisibility
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.RootsOfUnity

namespace PadicSections
namespace G

variable {E : Type} [Field E] {p : ℕ}

theorem frobenius_pow_pow_mul_eq_self_of_pow_pow_eq_self₂ {R : Type} [Monoid R] (x : R) (a : ℕ) (hx : x ^ (p ^ a) = x) :
    ∀ b : ℕ, x ^ (p ^ (a * b)) = x
  | 0 => by simp
  | b + 1 => by
      rw [Nat.mul_succ, pow_add, pow_mul, frobenius_pow_pow_mul_eq_self_of_pow_pow_eq_self₂ x a hx b, hx]

theorem closureConstantField_frobenius (hp : p.Prime) [CharP (HE.Cl E) p] :
    ∀ x ∈ ClosureConstantField (K := E) p, ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x := by
  have : Fact p.Prime := ⟨hp⟩
  intro x hx
  induction hx using Subfield.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨1, le_refl _, one_pow _⟩
  | add x y _ _ ihx ihy =>
      obtain ⟨a, ha, hxa⟩ := ihx
      obtain ⟨b, hb, hyb⟩ := ihy
      refine ⟨a * b, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
      rw [add_pow_char_pow, frobenius_pow_pow_mul_eq_self_of_pow_pow_eq_self₂ x a hxa b, mul_comm, frobenius_pow_pow_mul_eq_self_of_pow_pow_eq_self₂ y b hyb a]
  | neg x _ ihx =>
      obtain ⟨a, ha, hxa⟩ := ihx
      refine ⟨a, ha, ?_⟩
      rw [neg_eq_zero_sub, sub_pow_char_pow, hxa, zero_pow (pow_ne_zero _ hp.ne_zero)]
  | inv x _ ihx =>
      obtain ⟨a, ha, hxa⟩ := ihx
      exact ⟨a, ha, by rw [inv_pow, hxa]⟩
  | mul x y _ _ ihx ihy =>
      obtain ⟨a, ha, hxa⟩ := ihx
      obtain ⟨b, hb, hyb⟩ := ihy
      refine ⟨a * b, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
      rw [mul_pow, frobenius_pow_pow_mul_eq_self_of_pow_pow_eq_self₂ x a hxa b, mul_comm a b, frobenius_pow_pow_mul_eq_self_of_pow_pow_eq_self₂ y b hyb a]

theorem closureConstantField_isAlgebraicOverFiniteField (hp : p.Prime) [CharP (HE.Cl E) p] :
    PadicSections.V.IsAlgebraicOverFiniteField (ClosureConstantField (K := E) p) := by
  intro x
  obtain ⟨n, hn, hx⟩ := closureConstantField_frobenius (E := E) hp x.1 x.2
  have hx' : x ^ (p ^ n) = x := Subtype.ext (by simpa using hx)
  have hlt : (1 : ℕ) < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt
  refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.X, ?_, ?_⟩
  · apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_X]
    exact_mod_cast hlt
  · simp [hx']

end G
end PadicSections
