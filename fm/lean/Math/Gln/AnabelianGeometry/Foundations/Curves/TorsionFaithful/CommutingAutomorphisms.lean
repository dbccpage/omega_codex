import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.Statement
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.FunctionsFixedByPower
import Gln.AnabelianGeometry.Foundations.Ordinarity.Automorphisms.Statements

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem aut_pow_eq_constantPreservingAut_pow (s : ConstantPreservingAut₃ k F) (n : ℕ) : e2PowK s n = ConstantPreservingAutPowers.pow s n := by
  induction n with
  | zero => exact functionFieldAut_ext fun x => rfl
  | succ n ih =>
    apply functionFieldAut_ext
    intro x
    change s.σ ((e2PowK s n).σ x) = s.σ ((ConstantPreservingAutPowers.pow s n).σ x)
    rw [ih]

theorem place_push_pow_add (s : ConstantPreservingAut₃ k F) (a b : ℕ) (V : HPlace k F) :
    HPlace.push (ConstantPreservingAutPowers.pow s (a + b)) V =
      HPlace.push (ConstantPreservingAutPowers.pow s a) (HPlace.push (ConstantPreservingAutPowers.pow s b) V) := by
  induction a with
  | zero => rw [Nat.zero_add]; exact (ConstantPreservingAutPowers.push_one _).symm
  | succ a ih =>
    rw [Nat.succ_add]
    change HPlace.push (ConstantPreservingAutPowers.mul s (ConstantPreservingAutPowers.pow s (a + b))) V =
      HPlace.push (ConstantPreservingAutPowers.mul s (ConstantPreservingAutPowers.pow s a)) (HPlace.push (ConstantPreservingAutPowers.pow s b) V)
    rw [ConstantPreservingAutPowers.push_mul, ConstantPreservingAutPowers.push_mul, ih]

theorem place_push_injective (s : ConstantPreservingAut₃ k F) {V W : HPlace k F}
    (h : HPlace.push s V = HPlace.push s W) : V = W := by
  rw [← HPlace.inv_push s V, h, HPlace.inv_push]

theorem aut_pow_comm_of_comm (s r : ConstantPreservingAut₃ k F) (h : ∀ y, r.σ (s.σ y) = s.σ (r.σ y)) (n : ℕ) :
    ∀ y, (ConstantPreservingAutPowers.pow r n).σ (s.σ y) = s.σ ((ConstantPreservingAutPowers.pow r n).σ y) := by
  induction n with
  | zero => intro y; rfl
  | succ n ih =>
    intro y
    rw [ConstantPreservingAutPowers.pow_succ_apply, ConstantPreservingAutPowers.pow_succ_apply, ih, h]

theorem place_push_comm_of_comm (s r : ConstantPreservingAut₃ k F) (h : ∀ y, r.σ (s.σ y) = s.σ (r.σ y))
    (V : HPlace k F) : HPlace.push r (HPlace.push s V) = HPlace.push s (HPlace.push r V) := by
  rw [← ConstantPreservingAutPowers.push_mul, ← ConstantPreservingAutPowers.push_mul]
  congr 1
  exact functionFieldAut_ext fun y => h y

end

end G
end PadicSections
