import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.Clauses
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.UniformizerPowers

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties.RiemannRochSpaceTranslate

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem riemannRochSpace_add_principal {D Df : B.HDiv Ω F} {f : F} (hf : f ≠ 0) (hD : B.IsDivOf Ω F f Df) :
    B.LSp (D + Df) = (B.LSp D).map (LinearMap.mulLeft Ω f⁻¹) := by
  ext h
  rw [Submodule.mem_map, RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅, ← RiemannRochSpaceMembership₂.inL_mul_iff_inL_add_of_isDivOf hD]
  constructor
  · intro hh
    exact ⟨f * h, RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.2 hh, by simp [inv_mul_cancel_left₀ hf]⟩
  · rintro ⟨x, hx, rfl⟩
    have : f * (LinearMap.mulLeft Ω f⁻¹ x) = x := by simp [mul_inv_cancel_left₀ hf]
    rw [this]; exact RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.1 hx

theorem finrank_map {a : F} (ha : a ≠ 0) (P : Submodule Ω F) :
    Module.finrank Ω (P.map (LinearMap.mulLeft Ω a)) = Module.finrank Ω P :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (mul_right_injective₀ ha) P)).symm

theorem mul_map {a b : F} (hab : a * b = 1) (P Q : Submodule Ω F) :
    P.map (LinearMap.mulLeft Ω a) * Q.map (LinearMap.mulLeft Ω b) = P * Q := by
  apply le_antisymm
  · refine Submodule.mul_le.2 fun x hx z hz => ?_
    obtain ⟨x', hx', rfl⟩ := Submodule.mem_map.1 hx
    obtain ⟨z', hz', rfl⟩ := Submodule.mem_map.1 hz
    have : LinearMap.mulLeft Ω a x' * LinearMap.mulLeft Ω b z' = x' * z' := by
      simp only [LinearMap.mulLeft_apply]
      calc a * x' * (b * z') = (a * b) * (x' * z') := by ring
        _ = x' * z' := by rw [hab, one_mul]
    rw [this]; exact Submodule.mul_mem_mul hx' hz'
  · refine Submodule.mul_le.2 fun x hx z hz => ?_
    have e : x * z = LinearMap.mulLeft Ω a x * LinearMap.mulLeft Ω b z := by
      simp only [LinearMap.mulLeft_apply]
      calc x * z = (a * b) * (x * z) := by rw [hab, one_mul]
        _ = _ := by ring
    rw [e]
    exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hz)

theorem isDiv_inv {f : F} {Df : B.HDiv Ω F} (hD : B.IsDivOf Ω F f Df) : B.IsDivOf Ω F f⁻¹ (-Df) := by
  intro V t ht
  rw [map_inv₀, hD V t ht, Finsupp.neg_apply, zpow_neg]

end PadicSections.G.ThetaVarieties.RiemannRochSpaceTranslate
