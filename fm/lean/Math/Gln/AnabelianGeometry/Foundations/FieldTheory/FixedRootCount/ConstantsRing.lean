import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.Statements

noncomputable section

namespace PadicSections
namespace G

theorem rc1KRing_iter {E : Type} [Field E] (p : ℕ) (a : E) (k : ℕ) (h : a ^ (p ^ k) = a) :
    ∀ r, a ^ (p ^ (k * r)) = a := by
  intro r
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem rc1KRing_holds : ConstantsFormRing := by
  intro p _ E _ _ a b ⟨k, hk, ha⟩ ⟨m, hm, hb⟩
  have hN : 1 ≤ k * m := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have ha' : a ^ (p ^ (k * m)) = a := rc1KRing_iter p a k ha m
  have hb' : b ^ (p ^ (k * m)) = b := by rw [Nat.mul_comm]; exact rc1KRing_iter p b m hb k
  have hf : ∀ y : E, iterateFrobenius E p (k * m) y = y ^ (p ^ (k * m)) :=
    fun y => iterateFrobenius_def (R := E) p (k * m) y
  refine ⟨⟨k * m, hN, ?_⟩, ⟨k * m, hN, ?_⟩, ⟨k * m, hN, ?_⟩⟩
  · rw [← hf, map_add, hf, hf, ha', hb']
  · rw [mul_pow, ha', hb']
  · rw [← hf, map_neg, hf, ha']

end G
end PadicSections

end
