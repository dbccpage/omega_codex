import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InductionInStages.BlockLieDerivative

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankTwoSectionExpansion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.LeviFunctionalBound

section seq
variable (ψ : ℕ → ℝ → ℂ) (h : ∀ k x, HasDerivAt (ψ k) (ψ (k + 1) x) x)
include h

theorem iteratedDeriv_zeroth_eq (j : ℕ) : iteratedDeriv j (ψ 0) = ψ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [iteratedDeriv_succ, ih]; funext x; exact (h j x).deriv

theorem cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ 0) := by
  refine contDiff_of_differentiable_iteratedDeriv fun m _ => ?_
  rw [iteratedDeriv_zeroth_eq ψ h]
  exact fun x => (h m x).differentiableAt

theorem iteratedDeriv_succ_id_mul_psi (j : ℕ) : iteratedDeriv (j + 1) (fun x : ℝ => (x : ℂ) * ψ 0 x) = fun x : ℝ => (x : ℂ) * ψ (j + 1) x + ((j : ℂ) + 1) * ψ j x := by
  have hx : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := fun x => (hasDerivAt_id x).ofReal_comp
  induction j with
  | zero =>
    rw [iteratedDeriv_succ, iteratedDeriv_zero]
    funext x
    rw [show (fun x : ℝ => (x : ℂ) * ψ 0 x) = (fun x : ℝ => (x : ℂ)) * ψ 0 from rfl, ((hx x).mul (h 0 x)).deriv]
    push_cast; ring
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [show (fun x : ℝ => (x : ℂ) * ψ (j + 1) x + ((j : ℂ) + 1) * ψ j x) = (fun x : ℝ => (x : ℂ)) * ψ (j + 1) + fun y => ((j : ℂ) + 1) * ψ j y from rfl,
      (((hx x).mul (h (j + 1) x)).add ((h j x).const_mul ((j : ℂ) + 1))).deriv]
    push_cast; ring

theorem contDiff_id_mul_psi : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => (x : ℂ) * ψ 0 x) :=
  Complex.ofRealCLM.contDiff.mul (cd ψ h)

end seq

theorem exp_z (r : ℝ) (hr : 0 < r) (k : ℤ) : Complex.exp ((k : ℂ) * (Real.log r : ℂ)) = (r : ℂ) ^ k := by
  rw [Complex.exp_int_mul, ← Complex.ofReal_exp, Real.exp_log hr]

theorem scal (a : ℕ) (z : ℂ) (y : ℝ) (hy : y ≠ 0) (h1 : -y⁻¹ ≠ 0) :
    (ch (((a : ℤ) + 1, z - (a : ℂ) / 2) : CharacterEntry) (Units.mk0 (-y⁻¹) h1) * mp (-y⁻¹) (1 / 2)) * (ch ((0, z + (a : ℂ) / 2) : CharacterEntry) (Units.mk0 y hy) * mp y (-1 / 2)) =
      (-1) ^ (a + 1) * (y : ℂ) ^ ((a : ℤ) - 1) := by
  have hr : 0 < |y| := abs_pos.2 hy
  have e1 : Real.log |(-y⁻¹)| = -Real.log |y| := by rw [abs_neg, abs_inv, Real.log_inv]
  have ex : Complex.exp ((z - (a : ℂ) / 2) * ((-Real.log |y| : ℝ) : ℂ)) * Complex.exp (1 / 2 * ((-Real.log |y| : ℝ) : ℂ)) *
      (Complex.exp ((z + (a : ℂ) / 2) * (Real.log |y| : ℂ)) * Complex.exp (-1 / 2 * (Real.log |y| : ℂ))) = ((|y| : ℝ) : ℂ) ^ ((a : ℤ) - 1) := by
    rw [← exp_z _ hr, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast; ring
  have sg : (cc (-y⁻¹) / ((‖(-y⁻¹)‖ : ℝ) : ℂ)) ^ ((a : ℤ) + 1) * ((|y| : ℝ) : ℂ) ^ ((a : ℤ) - 1) = (-1) ^ (a + 1) * (y : ℂ) ^ ((a : ℤ) - 1) := by
    have hc : cc (-y⁻¹) = -((y : ℂ))⁻¹ := by simp [cc]
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy
    rw [hc, Real.norm_eq_abs, abs_neg, abs_inv]
    rcases lt_or_gt_of_ne hy with hn | hp
    · rw [abs_of_neg hn]
      have : -((y : ℂ))⁻¹ / (((-y)⁻¹ : ℝ) : ℂ) = 1 := by push_cast; field_simp
      rw [this, _root_.one_zpow, one_mul]
      push_cast
      rw [show (-(y : ℂ)) = (-1) * y by ring, mul_zpow]
      congr 1
      have : ((a : ℤ) + 1) = ((a : ℤ) - 1) + 2 := by ring
      rw [← zpow_natCast (-1 : ℂ) (a + 1)]
      push_cast
      rw [this, zpow_add₀ (by norm_num)]
      norm_num
    · rw [abs_of_pos hp]
      have : -((y : ℂ))⁻¹ / ((y⁻¹ : ℝ) : ℂ) = -1 := by push_cast; field_simp
      rw [this, ← zpow_natCast (-1 : ℂ) (a + 1)]
      push_cast
      rfl
  simp only [ArchimedeanWhittaker.ch, mp, modulus_real_eq_abs, Units.val_mk0, e1, zpow_zero, one_mul]
  rw [← sg, ← ex]
  ring

end GeneralLinearForms.Proofs₂.RankTwoSectionExpansion
