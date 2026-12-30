import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.IsotypicProjector

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

namespace LinearPullback

variable {Ω : Type} [Field Ω]

theorem down_lin {F F' V : Type} [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F'] [AddCommGroup V]
    [Module Ω V] (j : F →ₐ[Ω] F') (y : F') (hy : y ≠ 0) (z : ℤ) (M : Submodule Ω F)
    (Φ : V →ₗ[Ω] F') (hΦ : ∀ v, ∃ h ∈ M, Φ v = y ^ z * j h) :
    ∃ A : V →ₗ[Ω] F, ∀ v, A v ∈ M ∧ Φ v = y ^ z * j (A v) := by
  have hyz : y ^ z ≠ 0 := zpow_ne_zero _ hy
  have hj : Function.Injective j := (j : F →+* F').injective
  have hex : ∀ v, ∃ h, j h = (y ^ z)⁻¹ * Φ v := by
    intro v
    obtain ⟨h, -, hh⟩ := hΦ v
    exact ⟨h, by rw [hh, ← mul_assoc, inv_mul_cancel₀ hyz, one_mul]⟩
  let f : V → F := fun v => Function.invFun j ((y ^ z)⁻¹ * Φ v)
  have hf : ∀ v, j (f v) = (y ^ z)⁻¹ * Φ v := fun v => Function.invFun_eq (hex v)
  let A : V →ₗ[Ω] F :=
    { toFun := f
      map_add' := fun v w => hj (by rw [hf, map_add, map_add, hf, hf, mul_add])
      map_smul' := fun c v => hj (by
        rw [hf, map_smul, RingHom.id_apply, map_smul, hf, mul_smul_comm]) }
  refine ⟨A, fun v => ?_⟩
  obtain ⟨h, hM, hh⟩ := hΦ v
  have e : f v = h := hj (by rw [hf, hh, ← mul_assoc, inv_mul_cancel₀ hyz, one_mul])
  refine ⟨by show f v ∈ M; rw [e]; exact hM, ?_⟩
  show Φ v = y ^ z * j (f v)
  rw [e, hh]

theorem one_mul_pow_zsmul {α : Type} [AddCommGroup α] (p E : ℕ) (D : α) :
    ((1 : ℤ) * (p : ℤ) ^ E) • D = p ^ E • D := by
  rw [one_mul, ← Nat.cast_pow, natCast_zsmul]

theorem neg_one_mul_pow_zsmul {α : Type} [AddCommGroup α] (p E : ℕ) (D : α) :
    ((-1 : ℤ) * (p : ℤ) ^ E) • D = -(p ^ E • D) := by
  rw [neg_one_mul, neg_smul, ← Nat.cast_pow, natCast_zsmul]

theorem zpow_one_mul_natCast_pow {M : Type} [Group M] (p E : ℕ) (x : M) : x ^ ((1 : ℤ) * (p : ℤ) ^ E) = x ^ (p ^ E) := by
  rw [one_mul, ← Nat.cast_pow, zpow_natCast]

theorem zpow_neg_one_mul_pow {M : Type} [Group M] (p E : ℕ) (x : M) :
    x ^ ((-1 : ℤ) * (p : ℤ) ^ E) = (x ^ (p ^ E))⁻¹ := by
  rw [neg_one_mul, zpow_neg, ← Nat.cast_pow, zpow_natCast]

theorem zpow_one_mul_natCast_pow_field {F : Type} [Field F] (p E : ℕ) (x : F) : x ^ ((1 : ℤ) * (p : ℤ) ^ E) = x ^ (p ^ E) := by
  rw [one_mul, ← Nat.cast_pow, zpow_natCast]

theorem zpow_neg_one_mul_natCast_pow_field {F : Type} [Field F] (p E : ℕ) (x : F) :
    x ^ ((-1 : ℤ) * (p : ℤ) ^ E) = (x ^ (p ^ E))⁻¹ := by
  rw [neg_one_mul, zpow_neg, ← Nat.cast_pow, zpow_natCast]

end LinearPullback

end PadicSections.G.Mv
