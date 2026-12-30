import Mathlib

namespace PadicSections
namespace G

theorem compatibleRoots_add_pow {k : Type} [Field k] {l : ℕ} {z : ℕ → k}
    (hz : ∀ a : ℕ, IsPrimitiveRoot (z a) (l ^ a) ∧ z (a + 1) ^ l = z a) (a c : ℕ) :
    z (a + c) ^ (l ^ c) = z a := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ', pow_mul, ← add_assoc, (hz (a + c)).2, ih]

theorem compatibleRoots_ne_zero {k : Type} [Field k] {l : ℕ} {z : ℕ → k} (hl : 0 < l)
    (hz : ∀ a : ℕ, IsPrimitiveRoot (z a) (l ^ a) ∧ z (a + 1) ^ l = z a) (a : ℕ) : z a ≠ 0 :=
  (hz a).1.ne_zero (pow_ne_zero _ hl.ne')

theorem compatibleRoots_zpow_eq {k : Type} [Field k] {l : ℕ} {z : ℕ → k} (hl : 0 < l)
    (hz : ∀ a : ℕ, IsPrimitiveRoot (z a) (l ^ a) ∧ z (a + 1) ^ l = z a) {a b : ℕ} {j m : ℤ}
    (h : j * (l : ℤ) ^ a = (l : ℤ) ^ b * m) : z b ^ j = z a ^ m := by
  have ha : z a = z (a + b) ^ (l ^ b) := (compatibleRoots_add_pow hz a b).symm
  have hb : z b = z (a + b) ^ (l ^ a) := by rw [add_comm]; exact (compatibleRoots_add_pow hz b a).symm
  rw [ha, hb, ← zpow_natCast (z (a + b)) (l ^ a), ← zpow_natCast (z (a + b)) (l ^ b), ← zpow_mul,
    ← zpow_mul]
  congr 1
  push_cast
  linarith [h]

end G
end PadicSections
