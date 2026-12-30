import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.CapelliOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.RealDerivatives.InducedFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.LieAlgebraActionDerivative
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives

variable {n : ℕ}

abbrev ElementaryMatrixAction (a b : Fin n) : V n →L[ℝ] V n := mulL 1 (single a b 1)

theorem Lm_vl_eq_uv_mul_single (a b : Fin n) (x : GL (Fin n) ℝ) : ElementaryMatrixAction a b (vl x) = uv (x.val * single a b 1) := by
  rw [mulL_apply]
  show uv (1 * x.val * single a b 1) = _
  rw [one_mul]

theorem Lm_uv_eq_uv_mul_single (a b : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) : ElementaryMatrixAction a b (uv X) = uv (X * single a b 1) := by
  rw [mulL_apply]
  show uv (1 * X * single a b 1) = _
  rw [one_mul]

theorem rep_dE_fderiv {f : GL (Fin n) ℝ → ℂ} {Φ : V n → ℂ} (H : Rep f Φ) (a b : Fin n) :
    Rep (elementaryLieDerivative (MonoidHom.id _) a b f) (fun y => fderiv ℝ Φ y (ElementaryMatrixAction a b y)) := by
  refine ⟨?_, fun h => ?_⟩
  · exact (H.sm.fderiv_of_isOpen U_open (m := ∞) (by simp)).clm_apply (mulL 1 (single a b 1)).contDiff.contDiffOn
  · rw [H.dEq, Lm_vl_eq_uv_mul_single]

theorem two {f : GL (Fin n) ℝ → ℂ} {Φ : V n → ℂ} (H : Rep f Φ) (a b c d : Fin n) (x : GL (Fin n) ℝ) :
    wd [(a, b), (c, d)] f x = fderiv ℝ (fderiv ℝ Φ) (vl x) (ElementaryMatrixAction a b (vl x)) (ElementaryMatrixAction c d (vl x))
      + fderiv ℝ Φ (vl x) (uv (x.val * (single a b 1 * single c d 1))) := by
  show elementaryLieDerivative (MonoidHom.id _) a b (elementaryLieDerivative (MonoidHom.id _) c d f) x = _
  rw [(rep_dE_fderiv H c d).dEq, ← Lm_vl_eq_uv_mul_single]
  have h1 : DifferentiableAt ℝ (fderiv ℝ Φ) (vl x) :=
    ((H.sm.fderiv_of_isOpen U_open (m := ∞) (by simp)).differentiableOn (by simp)).differentiableAt (U_open.mem_nhds (mem_U x))
  have h2 := h1.hasFDerivAt.clm_apply (ElementaryMatrixAction c d).hasFDerivAt
  rw [h2.fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [add_comm]
  simp only [Lm_uv_eq_uv_mul_single, mul_assoc]

theorem one {f : GL (Fin n) ℝ → ℂ} {Φ : V n → ℂ} (H : Rep f Φ) (a b : Fin n) (x : GL (Fin n) ℝ) :
    wd [(a, b)] f x = fderiv ℝ Φ (vl x) (uv (x.val * single a b 1)) := H.dEq a b x

theorem main : ConverseTheoremPreliminaries.St_r1 → St_lie := by
  intro _ n f hf a b c d x
  obtain ⟨Φ, H⟩ := rep_one hf
  have hc : ContDiffAt ℝ ∞ Φ (vl x) := H.sm.contDiffAt (U_open.mem_nhds (mem_U x))
  have hs : IsSymmSndFDerivAt ℝ Φ (vl x) := hc.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)
  rw [two H, two H, hs (ElementaryMatrixAction c d (vl x)) (ElementaryMatrixAction a b (vl x)), one H, one H]
  have z : fderiv ℝ Φ (vl x) (uv 0) = 0 := by
    have : uv 0 = (0 : V n) := by ext i j; simp
    rw [this, map_zero]
  by_cases h1 : b = c <;> by_cases h2 : d = a
  · subst h1; subst h2; simp
  · subst h1; rw [single_mul_single_same, single_mul_single_of_ne _ _ _ _ h2]; simp [h2, z]
  · subst h2; rw [single_mul_single_same, single_mul_single_of_ne _ _ _ _ h1]; simp [h1, z]
  · rw [single_mul_single_of_ne _ _ _ _ h1, single_mul_single_of_ne _ _ _ _ h2]; simp [h1, h2, z]

end GeneralLinearForms.GodementJacquet.LieAlgebraActionDerivative
