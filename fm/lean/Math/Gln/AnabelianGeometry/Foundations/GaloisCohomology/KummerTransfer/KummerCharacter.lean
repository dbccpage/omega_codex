import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.FieldStatements

namespace PadicSections
namespace G
namespace KummerCharacterOfRadical

variable {E : Type} [Field E] {r : ℕ} [NeZero r] {ζ : HE.Cl E} (hζ : IsPrimitiveRoot ζ r)

open Classical in
noncomputable def kummerExponent₂ (α : HE.Cl E) (σ : HE.GK E) : ZMod r :=
  if h : (σ α / α) ^ r = 1 then ((hζ.eq_pow_of_pow_eq_one h).choose : ZMod r) else 0

include hζ in
theorem pow_val (n : ℕ) : ζ ^ ((n : ZMod r).val) = ζ ^ n := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div n r, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

theorem pow_kummerChar_val_eq_div {α : HE.Cl E} {σ : HE.GK E} (h : (σ α / α) ^ r = 1) :
    ζ ^ (kummerExponent₂ hζ α σ).val = σ α / α := by
  unfold kummerExponent₂
  rw [dif_pos h]
  obtain ⟨hlt, heq⟩ := (hζ.eq_pow_of_pow_eq_one h).choose_spec
  rw [ZMod.val_cast_of_lt hlt]
  exact heq

theorem kummerChar_eq_of_apply_eq {α : HE.Cl E} (hα : α ≠ 0) {σ : HE.GK E} {n : ℕ} (h : σ α = ζ ^ n * α) :
    kummerExponent₂ hζ α σ = (n : ZMod r) := by
  have hq : σ α / α = ζ ^ n := by rw [h, mul_div_assoc, div_self hα, mul_one]
  have h1 : (σ α / α) ^ r = 1 := by rw [hq, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have h2 := pow_kummerChar_val_eq_div hζ h1
  rw [hq, ← pow_val hζ n] at h2
  exact ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h2)

theorem apply_eq_pow_kummerChar_mul {α : HE.Cl E} (hα : α ≠ 0) {σ : HE.GK E} (h : (σ α / α) ^ r = 1) :
    σ α = ζ ^ (kummerExponent₂ hζ α σ).val * α := by
  rw [pow_kummerChar_val_eq_div hζ h, div_mul_cancel₀ _ hα]

theorem ratio_pow {α : HE.Cl E} (hα : α ≠ 0) {σ : HE.GK E} (hf : σ (α ^ r) = α ^ r) :
    (σ α / α) ^ r = 1 := by
  rw [div_pow, ← map_pow, hf, div_self (pow_ne_zero _ hα)]

theorem kummerChar_mul {α : HE.Cl E} (hα : α ≠ 0) {σ τ : HE.GK E} (hσ : ∀ z : HE.Cl E, z ^ r = 1 → σ z = z)
    (hσf : σ (α ^ r) = α ^ r) (hτf : τ (α ^ r) = α ^ r) :
    kummerExponent₂ hζ α (σ * τ) = kummerExponent₂ hζ α σ + kummerExponent₂ hζ α τ := by
  have e1 := apply_eq_pow_kummerChar_mul hζ hα (ratio_pow hα hσf)
  have e2 := apply_eq_pow_kummerChar_mul hζ hα (ratio_pow hα hτf)
  have hz : σ (ζ ^ (kummerExponent₂ hζ α τ).val) = ζ ^ (kummerExponent₂ hζ α τ).val :=
    hσ _ (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
  have : (σ * τ) α = ζ ^ ((kummerExponent₂ hζ α σ).val + (kummerExponent₂ hζ α τ).val) * α := by
    rw [AlgEquiv.mul_apply, e2, map_mul, hz, e1, pow_add]
    ring
  rw [kummerChar_eq_of_apply_eq hζ hα this, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem kummerChar_eq_zero_iff {α : HE.Cl E} (hα : α ≠ 0) {σ : HE.GK E} (hσf : σ (α ^ r) = α ^ r) :
    kummerExponent₂ hζ α σ = 0 ↔ σ α = α := by
  constructor
  · intro h0
    rw [apply_eq_pow_kummerChar_mul hζ hα (ratio_pow hα hσf), h0, ZMod.val_zero, pow_zero, one_mul]
  · intro h
    have : σ α = ζ ^ 0 * α := by rw [pow_zero, one_mul]; exact h
    rw [kummerChar_eq_of_apply_eq hζ hα this, Nat.cast_zero]

end KummerCharacterOfRadical
end G
end PadicSections
