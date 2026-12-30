import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem pow_pow_mul_eq_self_of_pow_pow_eq_self₈ {R : Type} [Monoid R] (x : R) (a m : ℕ) (h : x ^ (a ^ m) = x) :
    ∀ k : ℕ, x ^ (a ^ (m * k)) = x
  | 0 => by simp
  | k + 1 => by
    rw [Nat.mul_succ, pow_add, pow_mul, pow_pow_mul_eq_self_of_pow_pow_eq_self₈ x a m h k, h]

theorem constSet_eq_setOf_pow_char_pow_eq_self (p : ℕ) (ka : Type) [Field ka] [Finite ka] [CharP ka p]
    (Om : Type) [Field Om] :
    constSet ka Om = {x : Om | ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x} := by
  letI := Fintype.ofFinite ka
  obtain ⟨e, -, he⟩ := FiniteField.card ka p
  have hq : Nat.card ka = p ^ (e : ℕ) := by rw [Nat.card_eq_fintype_card, he]
  have he1 : 1 ≤ (e : ℕ) := e.pos
  ext x
  simp only [constSet, Set.mem_setOf_eq, hq]
  constructor
  · rintro ⟨n, hn, hx⟩
    refine ⟨(e : ℕ) * n, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    rwa [pow_mul]
  · rintro ⟨m, hm, hx⟩
    refine ⟨m, hm, ?_⟩
    rw [← pow_mul, Nat.mul_comm]
    exact pow_pow_mul_eq_self_of_pow_pow_eq_self₈ x p m hx e

theorem constSet_eq_kSet (p : ℕ) (ka : Type) [Field ka] [Finite ka] [CharP ka p]
    (K : Type) [Field K] : constSet ka (HE.Cl K) = HE.kSet (K := K) p := by
  rw [constSet_eq_setOf_pow_char_pow_eq_self p ka]; rfl

end FunctionFieldLFunctionRoots
end G
end PadicSections
