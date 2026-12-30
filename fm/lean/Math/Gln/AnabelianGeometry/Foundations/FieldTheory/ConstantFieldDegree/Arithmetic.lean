import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Statement

noncomputable section

namespace PadicSections
namespace G

theorem pow_pow_mul_eq_self₃ {R : Type} [Monoid R] {c : R} {p d : ℕ} (h : c ^ (p ^ d) = c) (x : ℕ) :
    c ^ (p ^ (d * x)) = c := by
  induction x with
  | zero => simp
  | succ x ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem pow_pow_eq_pow_pow_mod₃ {R : Type} [Monoid R] {c : R} {p n : ℕ} (h : c ^ (p ^ n) = c) (j : ℕ) :
    c ^ (p ^ j) = c ^ (p ^ (j % n)) := by
  conv_lhs => rw [← Nat.div_add_mod j n, pow_add, pow_mul, pow_pow_mul_eq_self₃ h]

theorem constantDegree_mul {p : ℕ} [Fact p.Prime] {E : Type} [Field E] {g h : HE.GK E} {a b : ProfiniteInteger}
    (hg : HE.CDegIs p g a) (hh : HE.CDegIs p h b) : HE.CDegIs p (g * h) (ProfiniteInteger.add a b) := by
  intro n c hc hcn
  have h1 : (g * h) c = g (h c) := rfl
  have hc' : (c ^ (p ^ (b.1 n).val)) ^ (p ^ (n : ℕ)) = c ^ (p ^ (b.1 n).val) := by
    rw [← pow_mul, mul_comm, pow_mul, hcn]
  have hk : c ^ (p ^ (b.1 n).val) ∈ HE.kSet (K := E) p := ⟨n, n.2, hc'⟩
  rw [h1, hh n c hc hcn, hg n _ hk hc', ← pow_mul, ← pow_add]
  show _ = c ^ (p ^ (a.1 n + b.1 n).val)
  rw [ZMod.val_add, ← pow_pow_eq_pow_pow_mod₃ hcn, add_comm]

end G
end PadicSections

end
