import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.NonUnipotenceStatement
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels

section CNJn
variable {l : ℕ} [Fact l.Prime] {V W : Type} [AddCommGroup V] [Module ℚ_[l] V] [AddCommGroup W] [Module ℚ_[l] W]

def UnitsCompLeftRight (a : (Module.End ℚ_[l] W)ˣ) (c : (Module.End ℚ_[l] V)ˣ) : Module.End ℚ_[l] (V →ₗ[ℚ_[l]] W) where
  toFun j := a.1 ∘ₗ j ∘ₗ c.1
  map_add' j j' := by ext; simp
  map_smul' s j := by ext; simp

theorem unitsCompLeftRight_apply (a : (Module.End ℚ_[l] W)ˣ) (c : (Module.End ℚ_[l] V)ˣ) (j : V →ₗ[ℚ_[l]] W) :
    UnitsCompLeftRight a c j = a.1 ∘ₗ j ∘ₗ c.1 := rfl

theorem unitsCompLeftRight_mul (a a' : (Module.End ℚ_[l] W)ˣ) (c c' : (Module.End ℚ_[l] V)ˣ) :
    UnitsCompLeftRight a c * UnitsCompLeftRight a' c' = UnitsCompLeftRight (a * a') (c' * c) := by
  ext j v
  simp [unitsCompLeftRight_apply, Module.End.mul_apply]

theorem unitsCompLeftRight_one : UnitsCompLeftRight (1 : (Module.End ℚ_[l] W)ˣ) (1 : (Module.End ℚ_[l] V)ˣ) = 1 := by
  ext j v
  simp [unitsCompLeftRight_apply]

end CNJn

theorem LtL_nuA : CommutatorTwistNonUnipotenceLemma := by
  intro l _ V W _ _ _ _ N w₂ w₃ u₂ u₃ _hfin hN hT
  set C := UnitsCompLeftRight (w₂⁻¹ * w₃⁻¹ * w₂ * w₃) (u₃⁻¹ * u₂⁻¹ * u₃ * u₂) with hCdef
  set Ci := UnitsCompLeftRight (w₂⁻¹ * w₃⁻¹ * w₂ * w₃)⁻¹ (u₃⁻¹ * u₂⁻¹ * u₃ * u₂)⁻¹ with hCidef
  set Sm := UnitsCompLeftRight (w₂⁻¹ * w₃⁻¹) (u₃ * u₂) with hSdef
  set Si := UnitsCompLeftRight (w₃ * w₂) (u₂⁻¹ * u₃⁻¹) with hSidef
  set Tg := UnitsCompLeftRight (w₂ * w₃ * w₂⁻¹ * w₃⁻¹)⁻¹ (u₂ * u₃ * u₂⁻¹ * u₃⁻¹) with hTdef
  have hCiC : Ci * C = 1 := by
    rw [hCidef, hCdef, unitsCompLeftRight_mul, ← unitsCompLeftRight_one]; congr 1 <;> group
  have hSiS : Si * Sm = 1 := by
    rw [hSidef, hSdef, unitsCompLeftRight_mul, ← unitsCompLeftRight_one]; congr 1 <;> group
  have hSSi : Sm * Si = 1 := by
    rw [hSidef, hSdef, unitsCompLeftRight_mul, ← unitsCompLeftRight_one]; congr 1 <;> group
  have hTeq : Tg = Si * Ci * Sm := by
    rw [hTdef, hSidef, hCidef, hSdef, unitsCompLeftRight_mul, unitsCompLeftRight_mul]; congr 1 <;> group
  have hT2 : (Tg - 1) ^ 2 = Si * (Ci * Ci * (C - 1) ^ 2) * Sm := by
    have e1 : Tg - 1 = Si * (Ci - 1) * Sm := by rw [hTeq, mul_sub, sub_mul, mul_one, hSiS]
    have e2 : Ci * Ci * (C - 1) ^ 2 = (Ci - 1) ^ 2 := by
      have e3 : Ci * Ci * (C - 1) ^ 2 = Ci * (Ci * C) * C - Ci * (Ci * C) - Ci * (Ci * C) + Ci * Ci := by noncomm_ring
      rw [e3, hCiC, mul_one, hCiC]
      noncomm_ring
    rw [e1, e2, pow_two, pow_two]
    calc Si * (Ci - 1) * Sm * (Si * (Ci - 1) * Sm) = Si * (Ci - 1) * (Sm * Si) * (Ci - 1) * Sm := by noncomm_ring
      _ = Si * ((Ci - 1) * (Ci - 1)) * Sm := by rw [hSSi, mul_one]; noncomm_ring
  by_contra hC
  push Not at hC
  obtain ⟨j, hjN, hj⟩ := hT
  apply hj
  have hexp : ∀ m, ((w₂ * w₃ * w₂⁻¹ * w₃⁻¹)⁻¹).1 ∘ₗ (((w₂ * w₃ * w₂⁻¹ * w₃⁻¹)⁻¹).1 ∘ₗ m ∘ₗ (u₂ * u₃ * u₂⁻¹ * u₃⁻¹).1) ∘ₗ
      (u₂ * u₃ * u₂⁻¹ * u₃⁻¹).1 - 2 • (((w₂ * w₃ * w₂⁻¹ * w₃⁻¹)⁻¹).1 ∘ₗ m ∘ₗ (u₂ * u₃ * u₂⁻¹ * u₃⁻¹).1) + m =
      ((Tg - 1) ^ 2 : Module.End ℚ_[l] (V →ₗ[ℚ_[l]] W)) m := by
    intro m
    rw [hTdef, pow_two]
    simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, unitsCompLeftRight_apply, map_sub]
    rw [two_smul]; abel
  have hexpC : ∀ m, (w₂⁻¹ * w₃⁻¹ * w₂ * w₃).1 ∘ₗ ((w₂⁻¹ * w₃⁻¹ * w₂ * w₃).1 ∘ₗ m ∘ₗ (u₃⁻¹ * u₂⁻¹ * u₃ * u₂).1) ∘ₗ
      (u₃⁻¹ * u₂⁻¹ * u₃ * u₂).1 - 2 • ((w₂⁻¹ * w₃⁻¹ * w₂ * w₃).1 ∘ₗ m ∘ₗ (u₃⁻¹ * u₂⁻¹ * u₃ * u₂).1) + m =
      ((C - 1) ^ 2 : Module.End ℚ_[l] (V →ₗ[ℚ_[l]] W)) m := by
    intro m
    rw [hCdef, pow_two]
    simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, unitsCompLeftRight_apply, map_sub]
    rw [two_smul]; abel
  have hSj : Sm j ∈ N := by
    have h3 := (hN j hjN).2
    have h2 := (hN _ h3).1
    have e : Sm j = (w₂⁻¹).1 ∘ₗ ((w₃⁻¹).1 ∘ₗ j ∘ₗ u₃.1) ∘ₗ u₂.1 := by
      rw [hSdef, unitsCompLeftRight_apply]; ext v; simp
    rw [e]; exact h2
  rw [hexp, hT2, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
    ← hexpC, hC _ hSj, map_zero, map_zero, map_zero]

end PadicSections.G.LocalCurveModels
