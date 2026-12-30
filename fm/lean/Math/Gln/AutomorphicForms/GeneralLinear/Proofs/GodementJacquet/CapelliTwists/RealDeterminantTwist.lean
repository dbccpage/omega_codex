import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.CapelliTwists.ReductionToRealGroup

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.DeterminantTwistCapelli
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives (V U vl uv ex ex_zero ex_deriv rep_of elemDeriv_eq_deriv Rep Rep.chain smooth_smul_add smooth_elemDeriv)
open GeneralLinearForms.GodementJacquet.RealDeterminantSmooth (det_ne contDiff_det_of₃ det_ex fo cap_eq fo_cons_eq_dE_add smo_fo)

variable {n : ℕ}

def absDetPowMatrix (c : ℂ) (x : V n) : ℂ := Complex.exp (c * Real.log (Matrix.of x).det)
def cC (c : ℂ) (h : GL (Fin n) ℝ) : ℂ := Complex.exp (c * Real.log h.val.det)

theorem cC_eq (c : ℂ) (h : GL (Fin n) ℝ) : cC c h = absDetPowMatrix c (vl h) := rfl

theorem cC_one (c : ℂ) : cC c (1 : GL (Fin n) ℝ) = 1 := by simp [cC]

theorem cC_mul (c : ℂ) (x y : GL (Fin n) ℝ) : cC c (x * y) = cC c x * cC c y := by
  unfold cC
  rw [Units.val_mul, Matrix.det_mul, Real.log_mul (det_ne x) (det_ne y), ← Complex.exp_add]
  congr 1; push_cast; ring

theorem cCv_smooth (c : ℂ) : ContDiffOn ℝ ∞ (absDetPowMatrix (n := n) c) (U n) := by
  intro x hx
  have hx0 : (Matrix.of x).det ≠ 0 := hx
  have h1 : ContDiffAt ℝ ∞ (fun x : V n => Real.log (Matrix.of x).det) x :=
    (Real.contDiffAt_log.2 hx0).comp x contDiff_det_of₃.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun x : V n => ((Real.log (Matrix.of x).det : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x h1
  exact (Complex.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul h2)).contDiffWithinAt

theorem cC_ex (c : ℂ) (a b : Fin n) (t : ℝ) :
    cC c (ex (single a b 1) t) = Complex.exp (c * ((if a = b then t else 0 : ℝ) : ℂ)) := by
  unfold cC; rw [det_ex]; split_ifs <;> simp [Real.log_exp]

theorem hasDeriv_cC (c : ℂ) (a b : Fin n) :
    HasDerivAt (fun t : ℝ => cC c (ex (single a b 1) t)) (if a = b then c else 0) 0 := by
  simp only [cC_ex]
  by_cases h : a = b
  · simp only [h, if_true]
    have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) (c * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul c
    simpa using h1.cexp
  · simp only [h, if_false, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    exact hasDerivAt_const _ _

theorem lieDeriv_twC {G : GL (Fin n) ℝ → ℂ} (hG : IsSmoothOnRealGroup G) (A c : ℂ) (a b : Fin n) (x : GL (Fin n) ℝ) :
    elementaryLieDerivative (MonoidHom.id _) a b (fun h => A * cC c h * G h) x =
      A * cC c x * (elementaryLieDerivative (MonoidHom.id _) a b G x + (if a = b then c else 0) * G x) := by
  obtain ⟨Φ, hΦ⟩ := rep_of hG x
  have hd : HasDerivAt (fun t => G (x * ex (single a b 1) t))
      (fderiv ℝ Φ (vl (ex (single a b 1) 0)) (uv (single a b 1))) 0 := hΦ.chain (ex_deriv _)
  have key : HasDerivAt (fun t => A * cC c x * (cC c (ex (single a b 1) t) * G (x * ex (single a b 1) t)))
      (A * cC c x * ((if a = b then c else 0) * G (x * ex (single a b 1) 0) +
        cC c (ex (single a b 1) 0) * fderiv ℝ Φ (vl (ex (single a b 1) 0)) (uv (single a b 1)))) 0 :=
    ((hasDeriv_cC c a b).mul hd).const_mul (A * cC c x)
  have e1 : (fun t => A * cC c (x * ex (single a b 1) t) * G (x * ex (single a b 1) t)) =
      fun t => (A * cC c x) * (cC c (ex (single a b 1) t) * G (x * ex (single a b 1) t)) := by
    funext t; rw [cC_mul]; ring
  simp only [elemDeriv_eq_deriv]
  rw [e1, key.deriv, hd.deriv, ex_zero, mul_one, cC_one]
  ring

theorem fo_twist_eq_shift (σ : Equiv.Perm (Fin n)) (u : ℂ) (L : List (Fin n)) {F : GL (Fin n) ℝ → ℂ} (hF : IsSmoothOnRealGroup F)
    (A c : ℂ) :
    fo σ u L (fun h => A * cC c h * F h) = fun h => A * cC c h * fo σ (u + c) L F h := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [fo_cons_eq_dE_add, fo_cons_eq_dE_add, ih]
    funext x
    rw [lieDeriv_twC (smo_fo σ _ L hF)]
    split_ifs <;> ring

theorem capelli_mul_cC {F : GL (Fin n) ℝ → ℂ} (hF : IsSmoothOnRealGroup F) (A c : ℂ) (u : ℂ) (x : GL (Fin n) ℝ) :
    capelli (MonoidHom.id _) u (fun h => A * cC c h * F h) x =
      A * cC c x * capelli (MonoidHom.id _) (u + c) F x := by
  rw [cap_eq, cap_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [fo_twist_eq_shift σ u _ hF]
  ring

end GeneralLinearForms.GodementJacquet.DeterminantTwistCapelli
