import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.ProRPartOfInertia

namespace PadicSections
namespace G

variable {M : Type} [Field M] {ζ : M} {n : ℕ} [NeZero n]

noncomputable def RootOfUnityDiscreteLog (hζ : IsPrimitiveRoot ζ n) (u : M) : ZMod n := by
  classical
  exact if hu : u ^ n = 1 then ((Classical.choose (hζ.eq_pow_of_pow_eq_one hu) : ℕ) : ZMod n)
    else 0

theorem pow_rootOfUnityDiscreteLog (hζ : IsPrimitiveRoot ζ n) {u : M} (hu : u ^ n = 1) :
    ζ ^ (RootOfUnityDiscreteLog hζ u).val = u := by
  classical
  unfold RootOfUnityDiscreteLog
  rw [dif_pos hu]
  obtain ⟨hlt, h⟩ := Classical.choose_spec (hζ.eq_pow_of_pow_eq_one hu)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  exact h

theorem eq_of_primitiveRoot_pow_val_eq (hζ : IsPrimitiveRoot ζ n) {a b : ZMod n}
    (h : ζ ^ a.val = ζ ^ b.val) : a = b :=
  ZMod.val_injective n (hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)

theorem rootOfUnityDiscreteLog_mul (hζ : IsPrimitiveRoot ζ n) {u v : M} (hu : u ^ n = 1) (hv : v ^ n = 1) :
    RootOfUnityDiscreteLog hζ (u * v) = RootOfUnityDiscreteLog hζ u + RootOfUnityDiscreteLog hζ v := by
  have huv : (u * v) ^ n = 1 := by rw [mul_pow, hu, hv, one_mul]
  apply eq_of_primitiveRoot_pow_val_eq hζ
  rw [pow_rootOfUnityDiscreteLog hζ huv, ZMod.val_add, ← pow_eq_pow_mod_of_pow_eq_one₇ hζ.pow_eq_one, pow_add,
    pow_rootOfUnityDiscreteLog hζ hu, pow_rootOfUnityDiscreteLog hζ hv]

theorem rootOfUnityDiscreteLog_one (hζ : IsPrimitiveRoot ζ n) : RootOfUnityDiscreteLog hζ (1 : M) = 0 := by
  apply eq_of_primitiveRoot_pow_val_eq hζ
  rw [pow_rootOfUnityDiscreteLog hζ (one_pow n), ZMod.val_zero, pow_zero]

end G
end PadicSections
