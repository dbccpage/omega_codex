import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.Uniqueness

noncomputable section

namespace PadicSections
namespace G

def frobeniusFixedRootSet (p : ℕ) (E : Type) [Field E] (n : ℕ) : Set (HE.Cl E) := {c | c ^ (p ^ n) = c}

theorem frobeniusFixedRootSet_finite_ncard_le (p : ℕ) [Fact p.Prime] (E : Type) [Field E] (n : ℕ) (hn : n ≠ 0) :
    (frobeniusFixedRootSet p E n).Finite ∧ (frobeniusFixedRootSet p E n).ncard ≤ p ^ n := by
  classical
  have h1 : 1 < p ^ n := Nat.one_lt_pow hn (Fact.out : p.Prime).one_lt
  let Q : Polynomial (HE.Cl E) := Polynomial.X ^ (p ^ n) - Polynomial.X
  have hQ : Q ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ h1
  have hs : frobeniusFixedRootSet p E n = (Q.roots.toFinset : Set (HE.Cl E)) := by
    ext c
    simp [frobeniusFixedRootSet, Q, Polynomial.mem_roots hQ, sub_eq_zero]
  rw [hs]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset]
  calc Q.roots.toFinset.card ≤ Multiset.card Q.roots := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ = p ^ n := FiniteField.X_pow_card_sub_X_natDegree_eq _ h1

theorem pow_pow_eq_pow_pow_mod₂ (p : ℕ) {R : Type} [Monoid R] (c : R) (m : ℕ) (hc : c ^ (p ^ m) = c) (i : ℕ) :
    c ^ (p ^ i) = c ^ (p ^ (i % m)) := by
  have hq : ∀ q, c ^ (p ^ (m * q)) = c := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hc]
  conv_lhs => rw [← Nat.div_add_mod i m, pow_add, pow_mul, hq]

theorem pow_pow_eq_self_of_dvd (p : ℕ) {R : Type} [Monoid R] (c : R) (m n : ℕ) (h : m ∣ n)
    (hc : c ^ (p ^ m) = c) : c ^ (p ^ n) = c := by
  rw [pow_pow_eq_pow_pow_mod₂ p c m hc n, Nat.mod_eq_zero_of_dvd h, pow_zero, pow_one]

end G
end PadicSections

end
