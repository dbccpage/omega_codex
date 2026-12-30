import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.TorsionCyclic

noncomputable section

namespace PadicSections
namespace G

theorem natCast_val_nsmul_pruferInvPow (l : ℕ) [Fact l.Prime] (c n : ℕ) :
    ((n : ZMod (l ^ c)).val) • pruferInvPow l c = n • pruferInvPow l c := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div n (l ^ c)]
  rw [add_nsmul, mul_nsmul, pow_nsmul_pruferInvPow, nsmul_zero, add_zero]

theorem zmod_smul_eq_val_nsmul (Mc : Type) [AddCommGroup Mc] (n : ℕ) [Module (ZMod n) Mc] [NeZero n]
    (k : ZMod n) (m : Mc) : k • m = k.val • m := by
  conv_lhs => rw [← ZMod.natCast_zmod_val k]
  rw [Nat.cast_smul_eq_nsmul]

def zmodPowToPrufer (l : ℕ) [Fact l.Prime] (c : ℕ) : ZMod (l ^ c) →+ PadicQuotientInt l where
  toFun k := k.val • pruferInvPow l c
  map_zero' := by
    haveI : NeZero (l ^ c) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
    rw [ZMod.val_zero, zero_nsmul]
  map_add' a b := by
    haveI : NeZero (l ^ c) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
    have e : a + b = ((a.val + b.val : ℕ) : ZMod (l ^ c)) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [e, natCast_val_nsmul_pruferInvPow, add_nsmul]

theorem zmodPowToPrufer_mul (l : ℕ) [Fact l.Prime] (c : ℕ) (a k : ZMod (l ^ c)) :
    zmodPowToPrufer l c (a * k) = (a.val * k.val) • pruferInvPow l c := by
  haveI : NeZero (l ^ c) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have e : a * k = ((a.val * k.val : ℕ) : ZMod (l ^ c)) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  show (a * k).val • pruferInvPow l c = _
  rw [e, natCast_val_nsmul_pruferInvPow]

theorem smul_nsmul_pruferInvPow (l : ℕ) [Fact l.Prime] (c : ℕ) (a : ℤ_[l]) (n : ℕ) :
    a • (n • pruferInvPow l c) = ((PadicInt.toZModPow c a).val * n) • pruferInvPow l c := by
  rw [smul_comm, smul_pruferInvPow_eq_toZModPow_val_nsmul, smul_smul, mul_comm]

end G
end PadicSections
