import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.TranslationContinuity
import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.BorelEquivariantFunctionals

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LieDerivativeBound
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.LieDerivativeTranslation GeneralLinearForms.Proofs₂.SmoothTranslationBounds GeneralLinearForms.Proofs₂.FrechetLieDerivative GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

local notation "ω'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

abbrev Lr (X : Matrix (Fin n) (Fin n) 𝕜) : V 𝕜 n →L[ℝ] V 𝕜 n := mulL 1 X

theorem rightMulOperator_matrixCoordinates (X : Matrix (Fin n) (Fin n) 𝕜) (x : GL (Fin n) 𝕜) : Lr X (vl x) = uv (x.val * X) := by
  rw [mulL_apply]
  show uv (1 * x.val * X) = _
  rw [one_mul]

theorem rightMulOperator_apply_coordinates (X Y : Matrix (Fin n) (Fin n) 𝕜) : Lr X (uv Y) = uv (Y * X) := by
  rw [mulL_apply]
  show uv (1 * Y * X) = _
  rw [one_mul]

theorem representative_lieDeriv {f : GL (Fin n) 𝕜 → ℂ} {Φ : V 𝕜 n → ℂ} (H : Rep f Φ) (X : Matrix (Fin n) (Fin n) 𝕜) : Rep (li X f) (fun y => fderiv ℝ Φ y (Lr X y)) := by
  refine ⟨?_, fun h => ?_⟩
  · exact (H.sm.fderiv_of_isOpen U_open (m := ω') (by simp)).clm_apply (mulL 1 X).contDiff.contDiffOn
  · rw [H.lieDeriv_eq_fderiv_of_rep, rightMulOperator_matrixCoordinates]

theorem two {f : GL (Fin n) 𝕜 → ℂ} {Φ : V 𝕜 n → ℂ} (H : Rep f Φ) (X Y : Matrix (Fin n) (Fin n) 𝕜) (x : GL (Fin n) 𝕜) :
    li X (li Y f) x = fderiv ℝ (fderiv ℝ Φ) (vl x) (Lr X (vl x)) (Lr Y (vl x)) + fderiv ℝ Φ (vl x) (uv (x.val * (X * Y))) := by
  rw [(representative_lieDeriv H Y).lieDeriv_eq_fderiv_of_rep, ← rightMulOperator_matrixCoordinates]
  have h1 : DifferentiableAt ℝ (fderiv ℝ Φ) (vl x) :=
    ((H.sm.fderiv_of_isOpen U_open (m := ω') (by simp)).differentiableOn (by simp)).differentiableAt (U_open.mem_nhds (mem_U x))
  have h2 := h1.hasFDerivAt.clm_apply (Lr Y).hasFDerivAt
  rw [h2.fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [add_comm]
  simp only [rightMulOperator_matrixCoordinates, rightMulOperator_apply_coordinates, Matrix.mul_assoc]

theorem lieDeriv_add_left₂ {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (X Y : Matrix (Fin n) (Fin n) 𝕜) : li (X + Y) f = li X f + li Y f := by
  obtain ⟨Φ, H⟩ := rep_one hf
  funext x
  simp only [Pi.add_apply, H.lieDeriv_eq_fderiv_of_rep]
  have : uv (x.val * (X + Y)) = uv (x.val * X) + uv (x.val * Y) := by
    show (x.val * (X + Y) : Matrix _ _ 𝕜) = x.val * X + x.val * Y
    rw [mul_add]
  rw [this, map_add]

theorem comm {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (X Y : Matrix (Fin n) (Fin n) 𝕜) : li X (li Y f) = li Y (li X f) + li (X * Y - Y * X) f := by
  obtain ⟨Φ, H⟩ := rep_one hf
  funext x
  have hc : ContDiffAt ℝ ω' Φ (vl x) := H.sm.contDiffAt (U_open.mem_nhds (mem_U x))
  have hs : IsSymmSndFDerivAt ℝ Φ (vl x) := hc.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)
  rw [Pi.add_apply, two H, two H, hs (Lr Y (vl x)) (Lr X (vl x)), H.lieDeriv_eq_fderiv_of_rep]
  have : uv (x.val * (X * Y)) = uv (x.val * (Y * X)) + uv (x.val * (X * Y - Y * X)) := by
    show (x.val * (X * Y) : Matrix _ _ 𝕜) = x.val * (Y * X) + x.val * (X * Y - Y * X)
    rw [← mul_add, add_sub_cancel]
  rw [this, map_add]; ring

theorem lieDeriv_eq_sum_smul_basisField {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (Z : Matrix (Fin n) (Fin n) 𝕜) : li Z f = ∑ p : Fin n × Fin n × Bool, ((LieDerivativeTranslation.co p Z : ℝ) : ℂ) • fld p f := by
  funext x
  rw [lieDeriv_apply_eq_sum_basisField hf, Finset.sum_apply]
  rfl

theorem PBk_li_of_norm_apply_le {N : ℕ} {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) {B : ℝ} (hB : PBk (N + 1) f B) (Z : Matrix (Fin n) (Fin n) 𝕜) (η : ℝ) (hZ : ∀ a b, ‖Z a b‖ ≤ η) :
    PBk N (li Z f) ((Fintype.card (Fin n × Fin n × Bool) : ℝ) * (η * B)) := by
  intro w hw x hx
  have hB0 := derivBound_nonneg₂ hB
  rw [lieDeriv_eq_sum_smul_basisField hf, (Sm_sum_and_wdk_sum_smul _ _ _ (fun p => Sm_fld_of_Sm₂ hf p)).2 w, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => η * B) fun p _ => ?_).trans (by simp)
  rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul ((co_le p Z).trans (hZ _ _)) (derivBound_basisField hB p w hw x hx) (norm_nonneg _) ((abs_nonneg _).trans ((co_le p Z).trans (hZ _ _)))

end GeneralLinearForms.Proofs₂.LieDerivativeBound
