import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.Model

universe u

namespace PadicSections
namespace O
open PadicSections.B

noncomputable section

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

def ConstantPreservingAutPowers.mul (s t : ConstantPreservingAut₃ k F) : ConstantPreservingAut₃ k F where
  σ := t.σ.trans s.σ
  keep c := by
    obtain ⟨c1, h1⟩ := t.keep c
    obtain ⟨c2, h2⟩ := s.keep c1
    exact ⟨c2, by simp [h1, h2]⟩
  keep_symm c := by
    obtain ⟨c1, h1⟩ := s.keep_symm c
    obtain ⟨c2, h2⟩ := t.keep_symm c1
    exact ⟨c2, by simp [RingEquiv.symm_trans_apply, h1, h2]⟩

def ConstantPreservingAutPowers.one : ConstantPreservingAut₃ k F where
  σ := RingEquiv.refl F
  keep c := ⟨c, rfl⟩
  keep_symm c := ⟨c, rfl⟩

def ConstantPreservingAutPowers.pow (s : ConstantPreservingAut₃ k F) : ℕ → ConstantPreservingAut₃ k F
  | 0 => ConstantPreservingAutPowers.one
  | n + 1 => ConstantPreservingAutPowers.mul s (ConstantPreservingAutPowers.pow s n)

theorem ConstantPreservingAutPowers.mul_apply (s t : ConstantPreservingAut₃ k F) (x : F) : (ConstantPreservingAutPowers.mul s t).σ x = s.σ (t.σ x) := rfl

theorem ConstantPreservingAutPowers.pow_succ_apply (s : ConstantPreservingAut₃ k F) (n : ℕ) (x : F) :
    (ConstantPreservingAutPowers.pow s (n + 1)).σ x = s.σ ((ConstantPreservingAutPowers.pow s n).σ x) := rfl

theorem ConstantPreservingAutPowers.pow_zero_apply (s : ConstantPreservingAut₃ k F) (x : F) : (ConstantPreservingAutPowers.pow s 0).σ x = x := rfl

theorem ConstantPreservingAutPowers.push_mul (s t : ConstantPreservingAut₃ k F) (V : HPlace k F) :
    HPlace.push (ConstantPreservingAutPowers.mul s t) V = HPlace.push s (HPlace.push t V) := by
  apply Subtype.ext
  ext x
  simp [HPlace.push, ConstantPreservingAutPowers.mul, ValuationSubring.mem_comap, RingEquiv.symm_trans_apply]

theorem ConstantPreservingAutPowers.push_one (V : HPlace k F) : HPlace.push (ConstantPreservingAutPowers.one (k := k) (F := F)) V = V := by
  apply Subtype.ext
  ext x
  simp [HPlace.push, ConstantPreservingAutPowers.one, ValuationSubring.mem_comap]

theorem ConstantPreservingAutPowers.pow_fix (s : ConstantPreservingAut₃ k F) (x : F) (hx : s.σ x = x) (n : ℕ) :
    (ConstantPreservingAutPowers.pow s n).σ x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ConstantPreservingAutPowers.pow_succ_apply, ih, hx]

theorem ConstantPreservingAutPowers.push_pow_fix (s : ConstantPreservingAut₃ k F) (V : HPlace k F) (hV : HPlace.push s V = V) (n : ℕ) :
    HPlace.push (ConstantPreservingAutPowers.pow s n) V = V := by
  induction n with
  | zero => exact ConstantPreservingAutPowers.push_one V
  | succ n ih =>
    change HPlace.push (ConstantPreservingAutPowers.mul s (ConstantPreservingAutPowers.pow s n)) V = V
    rw [ConstantPreservingAutPowers.push_mul, ih, hV]

namespace FrobeniusModel

variable {q : ℕ} (m : FrobeniusModel q k F)

theorem pow_const (n : ℕ) (c : k) :
    (ConstantPreservingAutPowers.pow m.pi n).σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ (m.s * n))) := by
  induction n with
  | zero => simp [ConstantPreservingAutPowers.pow_zero_apply]
  | succ n ih =>
    rw [ConstantPreservingAutPowers.pow_succ_apply, ih, m.const, ← pow_mul, ← pow_add, Nat.mul_succ]

def pow (n : ℕ) (hn : 0 < n) : FrobeniusModel q k F where
  s := m.s * n
  s_pos := Nat.mul_pos m.s_pos hn
  pi := ConstantPreservingAutPowers.pow m.pi n
  const := m.pow_const n
  gen := by
    rw [eq_top_iff, ← m.gen]
    exact IntermediateField.adjoin.mono _ _ _ fun x hx => ConstantPreservingAutPowers.pow_fix m.pi x hx n
  P0 := m.P0
  P0_rat := ConstantPreservingAutPowers.push_pow_fix m.pi m.P0 m.P0_rat n

theorem pow_pi_apply (n : ℕ) (hn : 0 < n) (x : F) : (m.pow n hn).pi.σ x = (ConstantPreservingAutPowers.pow m.pi n).σ x :=
  rfl

end FrobeniusModel

end

end O
end PadicSections
