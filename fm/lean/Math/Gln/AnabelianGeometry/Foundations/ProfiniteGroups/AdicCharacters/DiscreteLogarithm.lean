import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace RootOfUnityDlog

variable {F : Type} [Field F] {G : Type} [Group G]

theorem dlog_ex {L : ℕ} [NeZero L] {ζ : F} (hζ : IsPrimitiveRoot ζ L) {u : F} (hu : u ^ L = 1) :
    ∃ j : ℕ, u = ζ ^ j := by
  obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hu
  exact ⟨j, hj.symm⟩

def dlogValue {L : ℕ} [NeZero L] {ζ : F} (hζ : IsPrimitiveRoot ζ L) (la : G →* Fˣ)
    (hla : ∀ σ, ((la σ : Fˣ) : F) ^ L = 1) (σ : G) : ZMod L :=
  ((Classical.choose (dlog_ex hζ (hla σ)) : ℕ) : ZMod L)

theorem pow_cast_val {L : ℕ} [NeZero L] {ζ : F} (hζ : IsPrimitiveRoot ζ L) (j : ℕ) :
    ζ ^ ((j : ZMod L).val) = ζ ^ j := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div j L, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

theorem dlogValue_spec {L : ℕ} [NeZero L] {ζ : F} (hζ : IsPrimitiveRoot ζ L) (la : G →* Fˣ)
    (hla : ∀ σ, ((la σ : Fˣ) : F) ^ L = 1) (σ : G) :
    ((la σ : Fˣ) : F) = ζ ^ (dlogValue hζ la hla σ).val := by
  unfold dlogValue
  rw [pow_cast_val hζ]
  exact Classical.choose_spec (dlog_ex hζ (hla σ))

theorem dlogValue_eq_natCast {L : ℕ} [NeZero L] {ζ : F} (hζ : IsPrimitiveRoot ζ L) (la : G →* Fˣ)
    (hla : ∀ σ, ((la σ : Fˣ) : F) ^ L = 1) (σ : G) (n : ℕ) (h : ((la σ : Fˣ) : F) = ζ ^ n) :
    dlogValue hζ la hla σ = (n : ZMod L) := by
  have h1 := dlogValue_spec hζ la hla σ
  rw [h] at h1
  have hpos : 0 < L := NeZero.pos L
  have h3 : ζ ^ (n % L) = ζ ^ (dlogValue hζ la hla σ).val := by
    rw [← h1]
    conv_rhs => rw [← Nat.mod_add_div n L, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have h4 : n % L = (dlogValue hζ la hla σ).val :=
    hζ.pow_inj (Nat.mod_lt _ hpos) (ZMod.val_lt _) h3
  rw [← ZMod.natCast_mod n L, h4, ZMod.natCast_zmod_val]

def dlog {L : ℕ} [NeZero L] {ζ : F} (hζ : IsPrimitiveRoot ζ L) (la : G →* Fˣ)
    (hla : ∀ σ, ((la σ : Fˣ) : F) ^ L = 1) : G →* Multiplicative (ZMod L) where
  toFun σ := Multiplicative.ofAdd (dlogValue hζ la hla σ)
  map_one' := by
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
    congr 1
    rw [dlogValue_eq_natCast hζ la hla 1 0 (by simp), Nat.cast_zero]
  map_mul' σ τ := by
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
    congr 1
    simp only [toAdd_ofAdd]
    have h : ((la (σ * τ) : Fˣ) : F) =
        ζ ^ ((dlogValue hζ la hla σ).val + (dlogValue hζ la hla τ).val) := by
      rw [map_mul, Units.val_mul, dlogValue_spec hζ la hla σ, dlogValue_spec hζ la hla τ, pow_add]
    rw [dlogValue_eq_natCast hζ la hla _ _ h, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem dlog_eq {L : ℕ} [NeZero L] {ζ : F} (hζ : IsPrimitiveRoot ζ L) (la : G →* Fˣ)
    (hla : ∀ σ, ((la σ : Fˣ) : F) ^ L = 1) (σ : G) (n : ℕ) (h : ((la σ : Fˣ) : F) = ζ ^ n) :
    dlog hζ la hla σ = Multiplicative.ofAdd (n : ZMod L) := by
  show Multiplicative.ofAdd _ = _
  rw [dlogValue_eq_natCast hζ la hla σ n h]

theorem prim_of_pow {L : ℕ} {ζ : F} (hζL : ζ ^ L = 1) (v : ℕ) (h : IsPrimitiveRoot (ζ ^ v) L) :
    IsPrimitiveRoot ζ L := by
  have h1 : orderOf (ζ ^ v) = L := h.eq_orderOf.symm
  have h2 : orderOf (ζ ^ v) ∣ orderOf ζ := orderOf_pow_dvd v
  have h3 : orderOf ζ ∣ L := orderOf_dvd_of_pow_eq_one hζL
  have h4 : orderOf ζ = L := Nat.dvd_antisymm h3 (h1 ▸ h2)
  exact h4 ▸ IsPrimitiveRoot.orderOf ζ

end RootOfUnityDlog
end G
end PadicSections
