import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Steps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros QuaternionForms QuaternionForms.Cone LanglandsGroupTheory
open GaussianFoundations.SlidingFunctions.Consequences (transform)
open scoped Classical ComplexConjugate ContDiff

noncomputable section
namespace GeneralLinearForms.B

theorem s_spec : St_spec := by
  intro Z S
  refine ⟨fun f _ _ => ?_, fun φ ψ m n h k f d c => ?_, fun φ n τ h f d c => ?_⟩
  · have z : S.τ 0 = 0 := by simpa using S.isTrace.2 0 (flowTestFunctions Z).zero_mem
    simp only [Pi.zero_apply, mul_zero, zero_re, Nat.cast_zero, zero_mul]
    exact ⟨(flowTestFunctions Z).zero_mem, by simpa [← Pi.zero_def, z] using hasSum_zero⟩
  · obtain ⟨h1, h2⟩ := h f d c
    obtain ⟨k1, k2⟩ := k f d c
    simp only [Pi.add_apply, mul_add, add_re, Nat.cast_add, add_mul]
    refine ⟨(flowTestFunctions Z).add_mem h1 k1, ?_⟩
    have := h2.add k2
    rwa [← mul_add, ← S.isTrace.1 h1 k1] at this
  · have e : ContDiff ℝ ∞ fun ξ : ℝ => exp (τ * ξ * I) :=
      ((contDiff_const.mul ofRealCLM.contDiff).mul contDiff_const).cexp
    obtain ⟨h1, h2⟩ := h (fun ξ => f ξ * exp (τ * ξ * I)) (d.mul e) c.mul_right
    simp only [← mul_assoc]
    refine ⟨h1, ?_⟩
    rw [← (Equiv.addRight τ).hasSum_iff]
    convert h2 using 2 with t
    simp only [Function.comp, Equiv.coe_addRight, add_sub_cancel_right, transform, mul_assoc, ← exp_add]
    congr 3; ext ξ; congr 2; push_cast; ring

end GeneralLinearForms.B
