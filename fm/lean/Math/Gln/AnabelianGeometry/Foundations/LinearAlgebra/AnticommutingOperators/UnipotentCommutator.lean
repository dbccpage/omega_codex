import Mathlib

namespace PadicSections.G.LocalCurveModels

namespace UnipotentCommutatorInverse

variable {F L : Type} [Field F] [AddCommGroup L] [Module F L]

theorem inv_left (u : (Module.End F L)ˣ) (x : L) : (u⁻¹ : (Module.End F L)ˣ).1 (u.1 x) = x := by
  rw [← Module.End.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply]

theorem inv_right (u : (Module.End F L)ˣ) (x : L) : u.1 ((u⁻¹ : (Module.End F L)ˣ).1 x) = x := by
  rw [← Module.End.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one, Module.End.one_apply]

theorem sub_inv (N : Submodule F L) (hN : N ≠ ⊥) (u : (Module.End F L)ˣ) (c : F)
    (hu : ∀ y ∈ N, u.1 y = c • y) : c ≠ 0 ∧ ∀ y ∈ N, (u⁻¹).1 y = c⁻¹ • y := by
  have hc : c ≠ 0 := by
    rintro rfl
    apply hN
    rw [eq_bot_iff]; intro y hy
    have := inv_left u y
    rw [hu y hy, zero_smul, map_zero] at this
    rw [Submodule.mem_bot, ← this]
  refine ⟨hc, fun y hy => ?_⟩
  have h1 : u.1 (c⁻¹ • y) = y := by
    rw [hu _ (N.smul_mem _ hy), smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [← h1, inv_left, h1]

theorem quo_inv (N : Submodule F L) (hN : N ≠ ⊤) (u : (Module.End F L)ˣ) (c : F)
    (hu : ∀ x, N.mkQ (u.1 x) = c • N.mkQ x) :
    c ≠ 0 ∧ ∀ x, N.mkQ ((u⁻¹).1 x) = c⁻¹ • N.mkQ x := by
  have hc : c ≠ 0 := by
    rintro rfl
    apply hN
    rw [eq_top_iff]; intro y _
    have := hu ((u⁻¹).1 y)
    rw [inv_right, zero_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
    exact this
  refine ⟨hc, fun x => ?_⟩
  have h1 := hu ((u⁻¹).1 x)
  rw [inv_right] at h1
  rw [h1, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem comm_unip (N : Submodule F L) (hb : N ≠ ⊥) (ht : N ≠ ⊤) (u v : (Module.End F L)ˣ)
    (c e c' e' : F) (hu : ∀ y ∈ N, u.1 y = c • y) (hv : ∀ y ∈ N, v.1 y = e • y)
    (hu' : ∀ x, N.mkQ (u.1 x) = c' • N.mkQ x) (hv' : ∀ x, N.mkQ (v.1 x) = e' • N.mkQ x) :
    ((u * v * u⁻¹ * v⁻¹).1 - 1) ^ 2 = 0 := by
  obtain ⟨hc, hui⟩ := sub_inv N hb u c hu
  obtain ⟨he, hvi⟩ := sub_inv N hb v e hv
  obtain ⟨hc', hui'⟩ := quo_inv N ht u c' hu'
  obtain ⟨he', hvi'⟩ := quo_inv N ht v e' hv'
  have hC : ∀ x, (u * v * u⁻¹ * v⁻¹).1 x = u.1 (v.1 ((u⁻¹).1 ((v⁻¹).1 x))) := fun x => by
    simp only [Units.val_mul, Module.End.mul_apply]
  have hN : ∀ y ∈ N, (u * v * u⁻¹ * v⁻¹).1 y = y := by
    intro y hy
    rw [hC, hvi y hy, hui _ (N.smul_mem _ hy), hv _ (N.smul_mem _ (N.smul_mem _ hy)),
      hu _ (N.smul_mem _ (N.smul_mem _ (N.smul_mem _ hy)))]
    simp only [smul_smul]
    rw [show c * (e * (c⁻¹ * e⁻¹)) = 1 by field_simp, one_smul]
  have hQ : ∀ x, N.mkQ ((u * v * u⁻¹ * v⁻¹).1 x) = N.mkQ x := by
    intro x
    rw [hC, hu', hv', hui', hvi']
    simp only [smul_smul]
    rw [show c' * (e' * (c'⁻¹ * e'⁻¹)) = 1 by field_simp, one_smul]
  refine LinearMap.ext fun x => ?_
  have key : ∀ w ∈ N, ((u * v * u⁻¹ * v⁻¹).1 - 1) w = 0 := by
    intro w hw
    rw [LinearMap.sub_apply, Module.End.one_apply, hN w hw, sub_self]
  have hz : ((u * v * u⁻¹ * v⁻¹).1 - 1) x ∈ N := by
    rw [LinearMap.sub_apply, Module.End.one_apply, ← Submodule.Quotient.mk_eq_zero,
      Submodule.Quotient.mk_sub, sub_eq_zero]
    exact hQ x
  rw [pow_two, Module.End.mul_apply, key _ hz, LinearMap.zero_apply]

end UnipotentCommutatorInverse
end PadicSections.G.LocalCurveModels
