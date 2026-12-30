import Mathlib

namespace PadicSections
namespace G

def ZModValuedFunctions (Q : Type) (r : ℕ) : Type := Q → ZMod r

namespace ZModValuedFunctions

variable {Q : Type} {r : ℕ}

instance instAddCommGroup : AddCommGroup (ZModValuedFunctions Q r) := inferInstanceAs (AddCommGroup (Q → ZMod r))
instance : Module (ZMod r) (ZModValuedFunctions Q r) := inferInstanceAs (Module (ZMod r) (Q → ZMod r))

def ev (f : ZModValuedFunctions Q r) (x : Q) : ZMod r := f x

@[simp] theorem add_ev (f g : ZModValuedFunctions Q r) (x : Q) : (f + g).ev x = f.ev x + g.ev x := rfl
@[simp] theorem zero_ev (x : Q) : (0 : ZModValuedFunctions Q r).ev x = 0 := rfl

theorem ext' {f g : ZModValuedFunctions Q r} (h : ∀ x, f.ev x = g.ev x) : f = g := funext h

variable [Group Q]

instance instDistribMulAction : DistribMulAction Q (ZModValuedFunctions Q r) where
  smul c f := fun x => ZModValuedFunctions.ev f (x * c)
  one_smul f := funext fun x => by
    show ZModValuedFunctions.ev f (x * 1) = ZModValuedFunctions.ev f x
    rw [mul_one]
  mul_smul c d f := funext fun x => by
    show ZModValuedFunctions.ev f (x * (c * d)) = ZModValuedFunctions.ev f (x * c * d)
    rw [mul_assoc]
  smul_zero c := rfl
  smul_add c f g := rfl

@[simp] theorem smul_ev (c : Q) (f : ZModValuedFunctions Q r) (x : Q) : (c • f).ev x = f.ev (x * c) := rfl

end ZModValuedFunctions

variable {G : Type} [Group G] (N : Subgroup G) (r : ℕ)

theorem character_conj_eq_of_mem (be : G → ZMod r) (hbe : ∀ x ∈ N, ∀ y ∈ N, be (x * y) = be x + be y)
    (n z : G) (hn : n ∈ N) (hz : z ∈ N) : be (n * z * n⁻¹) = be z := by
  have h1 : be (n * z * n⁻¹) + be n = be (n * z) := by
    rw [← hbe _ (N.mul_mem (N.mul_mem hn hz) (N.inv_mem hn)) _ hn, inv_mul_cancel_right]
  rw [hbe _ hn _ hz] at h1
  have : be (n * z * n⁻¹) + be n = be z + be n := by rw [h1, add_comm]
  exact add_right_cancel this

noncomputable def conjCharFunction (be : G → ZMod r) (x : G) : ZModValuedFunctions (G ⧸ N) r :=
  fun ga => be (ga.out * x * ga.out⁻¹)

theorem conjCharFunction_ev (be : G → ZMod r) (x : G) (ga : G ⧸ N) :
    (conjCharFunction N r be x).ev ga = be (ga.out * x * ga.out⁻¹) := rfl

theorem conjCharFunction_ev_rep [N.Normal] (be : G → ZMod r) (hbe : ∀ x ∈ N, ∀ y ∈ N, be (x * y) = be x + be y)
    (x : G) (hx : x ∈ N) (g : G) :
    (conjCharFunction N r be x).ev (g : G ⧸ N) = be (g * x * g⁻¹) := by
  rw [conjCharFunction_ev]
  obtain ⟨⟨n, hn⟩, hgn⟩ := QuotientGroup.mk_out_eq_mul N g
  rw [hgn]
  have hz : n * x * n⁻¹ ∈ N := N.mul_mem (N.mul_mem hn hx) (N.inv_mem hn)
  have := character_conj_eq_of_mem N r be hbe (g * n * g⁻¹) (g * x * g⁻¹)
    (‹N.Normal›.conj_mem n hn g) (‹N.Normal›.conj_mem x hx g)
  rw [← this]
  congr 1
  group

end G
end PadicSections
