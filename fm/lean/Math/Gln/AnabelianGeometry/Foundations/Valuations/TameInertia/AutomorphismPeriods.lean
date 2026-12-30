import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.IdempotentExponents

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem closureAut_pow_mul_apply_eq_self (σ : GaloisClosureAutGroup E A) {a : A} {d : ℕ} (h : (σ ^ d) a = a) :
    ∀ k : ℕ, (σ ^ (d * k)) a = a := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, AlgEquiv.mul_apply, h, ih]

theorem closureAut_pow_apply_eq_pow_mod (σ : GaloisClosureAutGroup E A) {a : A} {d : ℕ} (h : (σ ^ d) a = a) (x : ℕ) :
    (σ ^ x) a = (σ ^ (x % d)) a := by
  conv_lhs => rw [← Nat.mod_add_div x d, pow_add, AlgEquiv.mul_apply, closureAut_pow_mul_apply_eq_self σ h]

theorem closureAut_pow_apply_eq_of_modEq (σ : GaloisClosureAutGroup E A) {a : A} {d : ℕ} (h : (σ ^ d) a = a) {x y : ℕ}
    (hxy : x ≡ y [MOD d]) : (σ ^ x) a = (σ ^ y) a := by
  rw [closureAut_pow_apply_eq_pow_mod σ h x, closureAut_pow_apply_eq_pow_mod σ h y, hxy]

theorem exists_closureAut_pow_apply_eq_self [Algebra.IsAlgebraic E A] (σ : GaloisClosureAutGroup E A) (a : A) :
    ∃ d : ℕ, 1 ≤ d ∧ (σ ^ d) a = a := by
  by_contra hno
  push Not at hno
  have hint : IsIntegral E a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  have hne : minpoly E a ≠ 0 := minpoly.ne_zero hint
  have hmem : ∀ i : ℕ, (σ ^ i) a ∈ (minpoly E a).rootSet A := by
    intro i
    rw [Polynomial.mem_rootSet]
    refine ⟨hne, ?_⟩
    rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]
  have key : ∀ i j : ℕ, i < j → (σ ^ i) a = (σ ^ j) a → False := by
    intro i j h hij
    apply hno (j - i) (by omega)
    apply (σ ^ i).injective
    rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le]
    exact hij.symm
  have hinj : Function.Injective (fun i : ℕ => (σ ^ i) a) := by
    intro i j hij
    simp only at hij
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  exact (Set.infinite_of_injective_forall_mem hinj hmem) ((minpoly E a).rootSet_finite A)

end G
end PadicSections
