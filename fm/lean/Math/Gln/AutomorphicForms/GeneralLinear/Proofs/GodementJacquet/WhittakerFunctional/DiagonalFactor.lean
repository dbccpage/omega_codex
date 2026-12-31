import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.WhittakerFunctional.BaseCaseLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.WhittakerFunctionalBaseCase
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {n : ℕ}

theorem wl_val_apply (a b : Fin n) : (wl n : GL (Fin n) ℝ).val a b = if Fin.rev a = b then 1 else 0 := by
  show (1 : Matrix (Fin n) (Fin n) ℝ) (Fin.revPerm a) b = _
  rw [Fin.revPerm_apply, one_apply]

theorem wl_mul_apply_eq_rev (M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) : ((wl n : GL (Fin n) ℝ).val * M) a b = M (Fin.rev a) b := by
  rw [mul_apply]; simp only [wl_val_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem mul_longWeyl_apply₂ (M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) : (M * (wl n : GL (Fin n) ℝ).val) a b = M a (Fin.rev b) := by
  rw [mul_apply]
  rw [Finset.sum_eq_single (Fin.rev b)]
  · rw [wl_val_apply, Fin.rev_rev, if_pos rfl, mul_one]
  · intro k _ hk
    rw [wl_val_apply, if_neg (fun h => hk (by rw [← h, Fin.rev_rev])), mul_zero]
  · intro hn; exact absurd (Finset.mem_univ _) hn

theorem conj_apply (γ : GL (Fin n) ℝ) (a b : Fin n) : (wl n * γ * wl n : GL (Fin n) ℝ).val a b = γ.val (Fin.rev a) (Fin.rev b) := by
  rw [Units.val_mul, Units.val_mul, mul_longWeyl_apply₂, wl_mul_apply_eq_rev]

def om1 (c : ℕ × ℂ) (i : Fin n) (x : ℝ) : ℂ :=
  if h : x ≠ 0 then realQuasiCharacter₂ c (Units.mk0 x h) * ((‖x‖ ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ) else 0

def diagonalCharacterProduct₂ (c : ℕ → ℕ × ℂ) (γ : GL (Fin n) ℝ) : ℂ := ∏ i : Fin n, om1 (c i) i (γ.val (Fin.rev i) (Fin.rev i))

theorem torusCharacter_one (c : ℕ → ℕ × ℂ) : diagonalCharacterProduct₂ (n := n) c 1 = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  show om1 (c i) i ((1 : Matrix (Fin n) (Fin n) ℝ) (Fin.rev i) (Fin.rev i)) = 1
  rw [one_apply_eq, om1, dif_pos one_ne_zero]
  simp [realQuasiCharacter₂]

theorem sign_eq (y : ℝ) (hy : y ≠ 0) : ((SignType.sign y : ℝ)) = y / |y| := by
  rw [eq_div_iff (abs_ne_zero.2 hy), sign_mul_abs]

theorem continuousAt_om1 (c : ℕ × ℂ) (i : Fin n) {x : ℝ} (hx : x ≠ 0) : ContinuousAt (om1 (n := n) c i) x := by
  have heq : (fun y : ℝ => (((y / |y| : ℝ) : ℂ) ^ c.1 * exp (c.2 * Real.log |y|)) *
      ((|y| ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ)) =ᶠ[𝓝 x] om1 c i := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [om1, dif_pos hy, realQuasiCharacter₂, Real.norm_eq_abs]
    simp only [Units.val_mk0, sign_eq y hy]
  refine ContinuousAt.congr ?_ heq
  have h1 : ContinuousAt (fun y : ℝ => y / |y|) x := continuousAt_id.div continuous_abs.continuousAt (abs_ne_zero.2 hx)
  have h2 : ContinuousAt (fun y : ℝ => Real.log |y|) x :=
    (Real.continuousAt_log (abs_ne_zero.2 hx)).comp continuous_abs.continuousAt
  have h3 : ContinuousAt (fun y : ℝ => |y| ^ (((n : ℝ) - 1) / 2 - i.val)) x :=
    (Real.continuousAt_rpow_const _ _ (Or.inl (abs_ne_zero.2 hx))).comp continuous_abs.continuousAt
  exact (((continuous_ofReal.continuousAt.comp h1).pow _).mul
    (continuous_exp.continuousAt.comp (continuousAt_const.mul (continuous_ofReal.continuousAt.comp h2)))).mul
    (continuous_ofReal.continuousAt.comp h3)
end

end GeneralLinearForms.GodementJacquet.WhittakerFunctionalBaseCase
