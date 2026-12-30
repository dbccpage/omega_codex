import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionPerfectnessResidues

universe u

namespace PadicSections
namespace O

theorem isAlgebraicOverFiniteField_of_pow_eq_self {k : Type u} [Field k] (q : ℕ) (hq : q.Prime)
    (hk : ∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) : PadicSections.V.IsAlgebraicOverFiniteField k := by
  intro x
  obtain ⟨n, hn, hx⟩ := hk x
  have h1 : (1 : ℕ) < q ^ n := Nat.one_lt_pow hn.ne' hq.one_lt
  refine ⟨Polynomial.X ^ (q ^ n) - Polynomial.X, ?_, ?_⟩
  · apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_X]
    exact_mod_cast h1
  · simp [Polynomial.eval₂_sub, hx]

theorem isCharZeroOrAlgOverFinite_of_pow_eq_self {k : Type} [Field k] (q : ℕ) (hq : q.Prime)
    (hk : ∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) : PadicSections.V.IsCharZeroOrAlgOverFinite k :=
  Or.inr (isAlgebraicOverFiniteField_of_pow_eq_self q hq hk)

end O
end PadicSections
