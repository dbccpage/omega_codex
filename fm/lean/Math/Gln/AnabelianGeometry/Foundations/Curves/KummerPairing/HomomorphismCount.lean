import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace HomZModCardBound

theorem card_hom_le {A : Type} [AddCommGroup A] [Finite A] {n : ℕ} [NeZero n]
    (hA : ∀ a : A, n • a = 0) : Nat.card (A →+ ZMod n) ≤ Nat.card A := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨u, hu⟩ : ∃ u : ℂˣ, IsPrimitiveRoot u n := by
    have h := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
    exact ⟨(h.isUnit (NeZero.ne n)).unit, IsPrimitiveRoot.coe_units_iff.1 (by simpa using h)⟩
  have hun : u ^ n = 1 := hu.pow_eq_one
  have hpm : ∀ m : ℕ, u ^ (m % n) = u ^ m := fun m => by
    conv_rhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, hun, one_pow, mul_one]
  let T : (A →+ ZMod n) → (Multiplicative A →* ℂˣ) := fun χ =>
    { toFun := fun a => u ^ (χ (Multiplicative.toAdd a)).val
      map_one' := by simp
      map_mul' := fun a b => by
        rw [toAdd_mul, map_add, ZMod.val_add, hpm, pow_add] }
  have hT : Function.Injective T := by
    intro χ χ' h
    ext a
    have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd a)
    simp only [T, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at h1
    exact ZMod.val_injective n (hu.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h1)
  have hexp : Monoid.exponent (Multiplicative A) ≠ 0 :=
    (Monoid.exponent_pos_of_exists n hn (fun a => by
      rw [← toAdd_eq_zero, toAdd_pow]; exact hA _)).ne'
  have : NeZero (Monoid.exponent (Multiplicative A) : ℂ) := ⟨by exact_mod_cast hexp⟩
  have hfin : Finite (Multiplicative A →* ℂˣ) := by
    have := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative A) ℂ
    exact Nat.finite_of_card_ne_zero (by rw [this]; exact Nat.card_pos.ne')
  calc Nat.card (A →+ ZMod n) ≤ Nat.card (Multiplicative A →* ℂˣ) :=
        Nat.card_le_card_of_injective T hT
    _ = Nat.card (Multiplicative A) :=
        CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative A) ℂ
    _ = Nat.card A := rfl

end HomZModCardBound
end G
end PadicSections
