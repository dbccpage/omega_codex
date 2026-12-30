import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.ParabolicInduction

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.FunctionalEquationScaling
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜]

theorem modulus_unit_pos (t : 𝕜ˣ) : 0 < md t.val := by
  unfold md; exact pow_pos (norm_pos_iff.mpr t.ne_zero) _

theorem mdmul (x y : 𝕜) : md (x * y) = md x * md y := by simp [md, mul_pow]

theorem mpr (t : 𝕜) (ht : 0 < md t) (s : ℝ) : mp t (s : ℂ) = ((md t ^ s : ℝ) : ℂ) := by
  rw [mp, Real.rpow_def_of_pos ht, Complex.ofReal_exp]; push_cast; ring_nf

theorem detUnit_val_eq_det {n : ℕ} (x : GL (Fin n) 𝕜) : (dt x).val = x.val.det := rfl

theorem powL (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (i l : ℕ) :
    (A * B) ^ ((((i + l : ℕ) : ℝ) - 1) / 2) * A⁻¹ ^ l = A ^ (-(l : ℝ) / 2) * B ^ ((i : ℝ) / 2) * (A ^ (((i : ℝ) - 1) / 2) * B ^ (((l : ℝ) - 1) / 2)) := by
  rw [Real.mul_rpow hA.le hB.le, ← Real.rpow_natCast, Real.inv_rpow hA.le, ← Real.rpow_neg hA.le]
  have e1 : A ^ ((((i + l : ℕ) : ℝ) - 1) / 2) * B ^ ((((i + l : ℕ) : ℝ) - 1) / 2) * A ^ (-(l : ℝ)) = A ^ ((((i + l : ℕ) : ℝ) - 1) / 2 + -(l : ℝ)) * B ^ ((((i + l : ℕ) : ℝ) - 1) / 2) := by
    rw [Real.rpow_add hA]; ring
  have e2 : A ^ (-(l : ℝ) / 2) * B ^ ((i : ℝ) / 2) * (A ^ (((i : ℝ) - 1) / 2) * B ^ (((l : ℝ) - 1) / 2)) = A ^ (-(l : ℝ) / 2 + ((i : ℝ) - 1) / 2) * B ^ ((i : ℝ) / 2 + ((l : ℝ) - 1) / 2) := by
    rw [Real.rpow_add hA, Real.rpow_add hB]; ring
  rw [e1, e2]
  congr 2 <;> (push_cast; ring)

theorem powR (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (i l : ℕ) :
    (A⁻¹ * B⁻¹) ^ (-(((i + l : ℕ) : ℝ) + 1) / 2) * B⁻¹ ^ i = A⁻¹ ^ (-(l : ℝ) / 2) * B⁻¹ ^ ((i : ℝ) / 2) * (A ^ (((i : ℝ) + 1) / 2) * B ^ (((l : ℝ) + 1) / 2)) := by
  have hA' := inv_pos.mpr hA
  have hB' := inv_pos.mpr hB
  rw [Real.mul_rpow hA'.le hB'.le, ← Real.rpow_natCast]
  simp only [Real.inv_rpow hA.le, Real.inv_rpow hB.le, ← Real.rpow_neg hA.le, ← Real.rpow_neg hB.le]
  have e1 : A ^ (-(-(((i + l : ℕ) : ℝ) + 1) / 2)) * B ^ (-(-(((i + l : ℕ) : ℝ) + 1) / 2)) * B ^ (-((i : ℕ) : ℝ)) = A ^ (-(-(((i + l : ℕ) : ℝ) + 1) / 2)) * B ^ (-(-(((i + l : ℕ) : ℝ) + 1) / 2) + -((i : ℕ) : ℝ)) := by
    rw [Real.rpow_add hB]; ring
  have e2 : A ^ (-(-(l : ℝ) / 2)) * B ^ (-((i : ℝ) / 2)) * (A ^ (((i : ℝ) + 1) / 2) * B ^ (((l : ℝ) + 1) / 2)) = A ^ (-(-(l : ℝ) / 2) + ((i : ℝ) + 1) / 2) * B ^ (-((i : ℝ) / 2) + ((l : ℝ) + 1) / 2) := by
    rw [Real.rpow_add hA, Real.rpow_add hB]; ring
  rw [e1, e2]
  congr 2 <;> (push_cast; ring)

theorem groupIntegral_mul_scalar [MeasurableSpace 𝕜] (μ : Measure 𝕜) {n : ℕ} (F : GL (Fin n) 𝕜 → ℂ) (c : ℂ) : GeneralLinearIntegral μ (fun x => F x * c) = GeneralLinearIntegral μ F * c := by
  unfold GeneralLinearIntegral
  rw [← integral_mul_const]
  congr 1; funext x
  unfold ex0
  split_ifs <;> ring

theorem functionalEquation_mul_const [MeasurableSpace 𝕜] (μ : Measure 𝕜) {n : ℕ} (kL kR : 𝕜ˣ → ℂ) (w : GL (Fin n) 𝕜 → ℂ) (c : ℂ) (a : 𝕜ˣ) (Ψ : 𝓢(Mx n 𝕜, ℂ))
    (h : FEk μ (MonoidHom.id _) kL kR w) : FEa μ (MonoidHom.id _) kL kR (fun x => w x * c) a Ψ 1 := by
  have := h a Ψ 1
  unfold FEa
  have e1 : (fun x : GL (Fin n) 𝕜 => Ψ x.val * (w (1 * (MonoidHom.id _) x) * c) * kL (a * dt x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ)) =
      fun x => (Ψ x.val * w (1 * (MonoidHom.id _) x) * kL (a * dt x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ)) * c := by funext x; ring
  have e2 : (fun y : GL (Fin n) 𝕜 => MatrixFourierTransform₂ μ Ψ y.val * (w (1 * (MonoidHom.id _) y⁻¹) * c) * kR (a / dt y) * (md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ)) =
      fun y => (MatrixFourierTransform₂ μ Ψ y.val * w (1 * (MonoidHom.id _) y⁻¹) * kR (a / dt y) * (md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ)) * c := by funext y; ring
  rw [e1, e2, groupIntegral_mul_scalar, groupIntegral_mul_scalar, this]

end GeneralLinearForms.Proofs₂.FunctionalEquationScaling
