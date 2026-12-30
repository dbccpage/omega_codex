import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Restriction.ElementaryMatrixCommutation
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.HolomorphicSections.HolomorphicFamilies
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Preliminaries.CharacterSmoothness
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BigCell.OppositeCellSmoothness

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RestrictionLieDerivative
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.LieDerivativeTranslation GeneralLinearForms.Proofs₂.LieDerivativeBound GeneralLinearForms.Proofs₂.BigCellCoordinateEquivariance GeneralLinearForms.Proofs₂.ElementaryMatrixCommutation GeneralLinearForms.Proofs₂.HolomorphicSectionFamilies GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

local notation "ω'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "ι'" => inc 𝕜 (n + 1) n

def mulR (P : Matrix (Fin (n + 1)) (Fin n) 𝕜) (Q : Matrix (Fin n) (Fin (n + 1)) 𝕜) : V 𝕜 n →L[ℝ] V 𝕜 (n + 1) := LinearMap.toContinuousLinearMap
  { toFun := fun y => uv (P * Matrix.of y * Q)
    map_add' := fun y y' => by
      show P * (Matrix.of y + Matrix.of y') * Q = P * Matrix.of y * Q + P * Matrix.of y' * Q
      rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun c y => by
      show P * (c • Matrix.of y) * Q = c • (P * Matrix.of y * Q)
      rw [Matrix.mul_smul, Matrix.smul_mul] }

lemma up_mul_val (k : GL (Fin n) 𝕜) (g₁ : GL (Fin (n + 1)) 𝕜) : (up (Nat.le_succ n) k * g₁).val = ι' * k.val * (ι'ᵀ * g₁.val) + (1 - ι' * ι'ᵀ) * g₁.val := by
  rw [Units.val_mul, up_val, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc (ι' * k.val)]
  abel

theorem smooth_comp_upperBlock_mul {G : GL (Fin (n + 1)) 𝕜 → ℂ} (hG : Sm G) (g₁ : GL (Fin (n + 1)) 𝕜) : Sm fun h : GL (Fin n) 𝕜 => G (up (Nat.le_succ n) h * g₁) := by
  obtain ⟨Φ, H⟩ := rep_one hG
  refine smooth_of_forall_exists_representative fun g0 => ⟨fun y => Φ (mulR (ι' * g0.val) (ι'ᵀ * g₁.val) y + uv ((1 - ι' * ι'ᵀ) * g₁.val)), ?_, fun h => ?_⟩
  · refine H.sm.comp ((mulR (ι' * g0.val) (ι'ᵀ * g₁.val)).contDiff.add contDiff_const).contDiffOn ?_
    intro y hy
    let k : GL (Fin n) 𝕜 := ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy)).unit
    have hM : ι' * g0.val * k.val * (ι'ᵀ * g₁.val) + (1 - ι' * ι'ᵀ) * g₁.val = (up (Nat.le_succ n) (g0 * k) * g₁).val := by
      rw [up_mul_val, Units.val_mul, ← Matrix.mul_assoc ι']
    have : mulR (ι' * g0.val) (ι'ᵀ * g₁.val) y + uv ((1 - ι' * ι'ᵀ) * g₁.val) = vl (up (Nat.le_succ n) (g0 * k) * g₁) := hM
    show mulR (ι' * g0.val) (ι'ᵀ * g₁.val) y + uv ((1 - ι' * ι'ᵀ) * g₁.val) ∈ U 𝕜 (n + 1)
    rw [this]; exact mem_U _
  · rw [H.eq]
    have hM : (up (Nat.le_succ n) (g0 * h) * g₁).val = ι' * g0.val * h.val * (ι'ᵀ * g₁.val) + (1 - ι' * ι'ᵀ) * g₁.val := by
      rw [up_mul_val, Units.val_mul, ← Matrix.mul_assoc ι']
    have hM' : vl (up (Nat.le_succ n) (g0 * h) * g₁) = mulR (ι' * g0.val) (ι'ᵀ * g₁.val) (vl h) + uv ((1 - ι' * ι'ᵀ) * g₁.val) := hM
    rw [hM']

def ConjugatedBlockEmbedding (g₁ : GL (Fin (n + 1)) 𝕜) (X : Matrix (Fin n) (Fin n) 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := g₁⁻¹.val * (ι' * X * ι'ᵀ) * g₁.val

theorem li_comp_up_mul_eq_li_Yp {G : GL (Fin (n + 1)) 𝕜 → ℂ} (hG : Sm G) (g₁ : GL (Fin (n + 1)) 𝕜) (X : Matrix (Fin n) (Fin n) 𝕜) :
    li X (fun h : GL (Fin n) 𝕜 => G (up (Nat.le_succ n) h * g₁)) = fun h => li (ConjugatedBlockEmbedding g₁ X) G (up (Nat.le_succ n) h * g₁) := by
  obtain ⟨Φ, H⟩ := rep_one hG
  funext h
  have hz : HasDerivAt (fun t : ℝ => vl (up (Nat.le_succ n) (h * oneParameterExp X t) * g₁)) (uv ((up (Nat.le_succ n) h * g₁).val * ConjugatedBlockEmbedding g₁ X)) 0 := by
    have h1 := ((mulR ι' (ι'ᵀ * g₁.val)).hasFDerivAt.comp_hasDerivAt 0 (curve1 h X)).add_const (uv ((1 - ι' * ι'ᵀ) * g₁.val))
    have e1 : mulR ι' (ι'ᵀ * g₁.val) (uv (h.val * X)) = uv ((up (Nat.le_succ n) h * g₁).val * ConjugatedBlockEmbedding g₁ X) := by
      show (ι' * (h.val * X) * (ι'ᵀ * g₁.val) : Matrix _ _ 𝕜) = (up (Nat.le_succ n) h * g₁).val * ConjugatedBlockEmbedding g₁ X
      unfold ConjugatedBlockEmbedding
      rw [Units.val_mul]
      calc (ι' * (h.val * X) * (ι'ᵀ * g₁.val) : Matrix _ _ 𝕜) = (ι' * (h.val * X) * ι'ᵀ) * g₁.val := by rw [Matrix.mul_assoc _ ι'ᵀ]
        _ = (up (Nat.le_succ n) h).val * (ι' * X * ι'ᵀ) * g₁.val := by rw [up_mul_D]
        _ = (up (Nat.le_succ n) h).val * (g₁.val * g₁⁻¹.val) * (ι' * X * ι'ᵀ) * g₁.val := by rw [Units.mul_inv, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [e1] at h1
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    exact up_mul_val _ _
  have hc := H.chain hz
  simp only [oneParameterCurve_zero, mul_one] at hc
  rw [← H.lieDeriv_eq_fderiv_of_rep] at hc
  exact hc.deriv

def md' (s : ℂ) (h : GL (Fin n) 𝕜) : ℂ := mp h.val.det s

theorem gl_det_val_ne_zero {k : ℕ} (h : GL (Fin k) 𝕜) : h.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit).ne_zero

theorem detModulusPow_mul (s : ℂ) (h k : GL (Fin n) 𝕜) : md' s (h * k) = md' s h * md' s k := by
  unfold md'
  rw [Units.val_mul, Matrix.det_mul]
  exact (GeneralLinearForms.Proofs₂.JacquetCharacterSmoothness.main 𝕜 0 s).2.2.1 _ _ (gl_det_val_ne_zero h) (gl_det_val_ne_zero k)

theorem Sm_md₂ (s : ℂ) : Sm (md' (𝕜 := 𝕜) (n := n) s) := by
  have hA := (GeneralLinearForms.Proofs₂.JacquetCharacterSmoothness.main 𝕜 0 s).1
  refine smooth_of_forall_exists_representative fun g0 => ⟨fun y => (fun v : 𝕜 => if h : v = 0 then 0 else ArchimedeanWhittaker.ch 0 (Units.mk0 v h) * mp v s) (g0.val * Matrix.of y).det, ?_, fun h => ?_⟩
  · refine hA.comp (ContDiff.contDiffOn ?_) ?_
    · refine contDiff_iff_contDiffAt.mpr fun y => GeneralLinearForms.Proofs₂.CellBlockDeterminant.contDiffAt_det_of_entries (fun y : V 𝕜 n => g0.val * Matrix.of y) y fun a b => ?_
      simp only [Matrix.mul_apply]
      exact (ContDiff.sum fun c _ => contDiff_const.mul (contDiff_apply_apply ℝ 𝕜 c b)).contDiffAt
    · intro y hy
      show (g0.val * Matrix.of y).det ≠ 0
      rw [Matrix.det_mul]; exact mul_ne_zero (gl_det_val_ne_zero g0) hy
  · have h0 : (g0.val * Matrix.of (vl h)).det ≠ 0 := by
      rw [Matrix.det_mul]; exact mul_ne_zero (gl_det_val_ne_zero g0) (gl_det_val_ne_zero h)
    show mp (g0 * h).val.det s = _
    simp only [dif_neg h0]
    rw [Units.val_mul]
    simp [ArchimedeanWhittaker.ch]
    rfl

theorem li_md_eq (s : ℂ) (X : Matrix (Fin n) (Fin n) 𝕜) : li X (md' (𝕜 := 𝕜) s) = li X (md' s) 1 • md' s := by
  funext h
  simp only [Pi.smul_apply, smul_eq_mul, lieDeriv_eq_deriv, detModulusPow_mul, one_mul]
  rw [deriv_const_mul_field, mul_comm]

lemma res_eq (G : GL (Fin (n + 1)) 𝕜 → ℂ) (x : Fin n → 𝕜) : JacquetFunctionals.res G x = (fun h : GL (Fin n) 𝕜 => G (up (Nat.le_succ n) h * (sg (n + 1) * ur x))) * md' (-1 / 2) := by
  funext h
  show G _ * _ = G _ * _
  rw [mul_assoc]; rfl

theorem smooth_restriction {G : GL (Fin (n + 1)) 𝕜 → ℂ} (hG : Sm G) (x : Fin n → 𝕜) : Sm (JacquetFunctionals.res G x) := by
  rw [res_eq]; exact smooth_mul_of_smooth (smooth_comp_upperBlock_mul hG _) (Sm_md₂ _)

theorem lieDeriv_restriction {G : GL (Fin (n + 1)) 𝕜 → ℂ} (hG : Sm G) (x : Fin n → 𝕜) (X : Matrix (Fin n) (Fin n) 𝕜) :
    li X (JacquetFunctionals.res G x) = li X (md' (𝕜 := 𝕜) (-1 / 2)) 1 • JacquetFunctionals.res G x + JacquetFunctionals.res (li (ConjugatedBlockEmbedding (sg (n + 1) * ur x) X) G) x := by
  rw [res_eq, res_eq, li_mul_eq_leibniz (smooth_comp_upperBlock_mul hG _) (Sm_md₂ _), li_comp_up_mul_eq_li_Yp hG]
  conv_lhs => rw [li_md_eq]
  funext h
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring

end GeneralLinearForms.Proofs₂.RestrictionLieDerivative
