import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.JacquetIntegrals.SphericalBlockFactorization
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InducedSections.SmoothFunctions

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.LeviFunctionalBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.JacquetIntegralConvergence GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries

variable {n₁ n₂ : ℕ}

theorem modulus_real_eq_abs (x : ℝ) : md x = |x| := by simp [md, dd]

theorem mp_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (s : ℂ) : mp (x * y) s = mp x s * mp y s := by
  simp only [mp, modulus_real_eq_abs, abs_mul]
  rw [Real.log_mul (abs_ne_zero.2 hx) (abs_ne_zero.2 hy), ← Complex.exp_add]; congr 1; push_cast; ring

def TopLeftBlockEmbedding (X : Matrix (Fin n₁) (Fin n₁) ℝ) : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ := reindex finSumFinEquiv finSumFinEquiv (fromBlocks X 0 0 0)

theorem Xt_single_eq_single_castAdd (a b : Fin n₁) (c : ℝ) : (TopLeftBlockEmbedding (single a b c) : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ) = single (Fin.castAdd n₂ a) (Fin.castAdd n₂ b) c := by
  ext x y
  induction x using Fin.addCases with
  | left x => induction y using Fin.addCases with
    | left y => simp [TopLeftBlockEmbedding, Matrix.single_apply, Fin.ext_iff]
    | right y =>
      simp only [TopLeftBlockEmbedding, Matrix.single_apply]; rw [if_neg]; · simp
      rintro ⟨-, h⟩; have := congrArg Fin.val h; simp at this; omega
  | right x =>
    simp only [TopLeftBlockEmbedding, Matrix.single_apply]; rw [if_neg]
    · induction y using Fin.addCases with
      | left y => simp
      | right y => simp
    rintro ⟨h, -⟩; have := congrArg Fin.val h; simp at this; omega

theorem hasDerivAt_bl_ex_left (X : Matrix (Fin n₁) (Fin n₁) ℝ) : HasDerivAt (fun t : ℝ => vl (bl (ex X t) (1 : GL (Fin n₂) ℝ))) (uv (TopLeftBlockEmbedding X)) 0 := by
  refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => ?_
  induction a using Fin.addCases with
  | left x => induction b using Fin.addCases with
    | left y =>
      have hx : (TopLeftBlockEmbedding X : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ) (Fin.castAdd n₂ x) (Fin.castAdd n₂ y) = X x y := by simp [TopLeftBlockEmbedding]
      show HasDerivAt (fun t : ℝ => (bl (SmoothFunctionsOfMatrixEntries.ex X t) (1 : GL (Fin n₂) ℝ)).val (Fin.castAdd n₂ x) (Fin.castAdd n₂ y)) (TopLeftBlockEmbedding X (Fin.castAdd n₂ x) (Fin.castAdd n₂ y)) 0
      simp only [blockDiag_castAdd_castAdd₃, hx]
      exact exp_entry X x y
    | right y => simpa [vl, uv, blockDiag_castAdd_natAdd, TopLeftBlockEmbedding] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | right x => induction b using Fin.addCases with
    | left y => simpa [vl, uv, blockDiag_natAdd_castAdd₃, TopLeftBlockEmbedding] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    | right y => simpa [vl, uv, blockDiag_natAdd_natAdd₃, TopLeftBlockEmbedding] using hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin n₂) (Fin n₂) ℝ) x y)

theorem qD {Q : GL (Fin (n₁ + n₂)) ℝ → ℂ} (hQ : Sm Q) (b : GL (Fin n₂) ℝ) (X : Matrix (Fin n₁) (Fin n₁) ℝ) (m : GL (Fin n₁) ℝ) :
    HasDerivAt (fun t : ℝ => Q (bl (m * ex X t) 1 * bl 1 b)) (li (TopLeftBlockEmbedding X) Q (bl m 1 * bl 1 b)) 0 := by
  obtain ⟨Φ, H⟩ := rep_one hQ
  have e : ∀ t : ℝ, bl (m * ex X t) (1 : GL (Fin n₂) ℝ) * bl 1 b = bl m b * bl (ex X t) 1 := fun t => by simp [blockDiag_mul₃]
  have e0 : bl m (1 : GL (Fin n₂) ℝ) * bl 1 b = bl m b := by simp [blockDiag_mul₃]
  have hz : HasDerivAt (fun t : ℝ => vl (bl m b * bl (ex X t) (1 : GL (Fin n₂) ℝ))) (uv ((bl m b).val * TopLeftBlockEmbedding X)) 0 := by
    have h := (mulL (bl m b).val 1).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_bl_ex_left (n₂ := n₂) X)
    have e1 : (fun t : ℝ => vl (bl m b * bl (SmoothFunctionsOfMatrixEntries.ex X t) (1 : GL (Fin n₂) ℝ))) = (mulL (bl m b).val 1) ∘ fun t : ℝ => vl (bl (SmoothFunctionsOfMatrixEntries.ex X t) (1 : GL (Fin n₂) ℝ)) := by
      funext t
      show uv ((bl m b).val * (bl (SmoothFunctionsOfMatrixEntries.ex X t) (1 : GL (Fin n₂) ℝ)).val) = uv ((bl m b).val * (bl (SmoothFunctionsOfMatrixEntries.ex X t) (1 : GL (Fin n₂) ℝ)).val * 1)
      rw [Matrix.mul_one]
    have e2 : uv ((bl m b).val * TopLeftBlockEmbedding X) = mulL (bl m b).val 1 (uv (TopLeftBlockEmbedding X)) := by
      show uv ((bl m b).val * TopLeftBlockEmbedding X) = uv ((bl m b).val * TopLeftBlockEmbedding X * 1)
      rw [Matrix.mul_one]
    rw [e1, e2]; exact h
  have := H.chain hz
  simp only [e, e0, H.lieDerivative_eq_fderiv_of_rep]
  rw [ex_zero, show bl (1 : GL (Fin n₁) ℝ) (1 : GL (Fin n₂) ℝ) = 1 by apply Units.ext; simp [bl], mul_one] at this
  exact this

def cX (s : ℂ) (X : Matrix (Fin n₁) (Fin n₁) ℝ) : ℂ := deriv (fun t : ℝ => mp (SmoothFunctionsOfMatrixEntries.ex X t).val.det s) 0

theorem det_ne (m : GL (Fin n₁) ℝ) : m.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det m.val).1 m.isUnit).ne_zero

theorem cD0 (s : ℂ) (X : Matrix (Fin n₁) (Fin n₁) ℝ) : DifferentiableAt ℝ (fun t : ℝ => mp (SmoothFunctionsOfMatrixEntries.ex X t).val.det s) 0 := by
  have h1 : DifferentiableAt ℝ (fun t : ℝ => (SmoothFunctionsOfMatrixEntries.ex X t).val.det) 0 := by
    simp only [Matrix.det_apply]
    refine DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.const_smul ?_ _
    exact DifferentiableAt.fun_finsetProd fun i _ => (exp_entry X (σ i) i).differentiableAt
  have h2 : DifferentiableAt ℝ (fun t : ℝ => Real.log (SmoothFunctionsOfMatrixEntries.ex X t).val.det) 0 := h1.log (det_ne _)
  simp only [mp, modulus_real_eq_abs, Real.log_abs]
  exact ((h2.hasDerivAt.ofReal_comp.differentiableAt).const_mul s).cexp

theorem cD (s : ℂ) (X : Matrix (Fin n₁) (Fin n₁) ℝ) (m : GL (Fin n₁) ℝ) :
    HasDerivAt (fun t : ℝ => mp (m * SmoothFunctionsOfMatrixEntries.ex X t).val.det s) (mp m.val.det s * cX s X) 0 := by
  have e : ∀ t : ℝ, mp (m * SmoothFunctionsOfMatrixEntries.ex X t).val.det s = mp m.val.det s * mp (SmoothFunctionsOfMatrixEntries.ex X t).val.det s := fun t => by
    rw [Units.val_mul, Matrix.det_mul, mp_mul (det_ne _) (det_ne _)]
  simp only [e]
  exact (cD0 s X).hasDerivAt.const_mul _

theorem liD {Q : GL (Fin (n₁ + n₂)) ℝ → ℂ} (hQ : Sm Q) (b : GL (Fin n₂) ℝ) (s : ℂ) (X : Matrix (Fin n₁) (Fin n₁) ℝ) (m : GL (Fin n₁) ℝ) :
    li X (fun m : GL (Fin n₁) ℝ => Q (bl m 1 * bl 1 b) * mp m.val.det s) m =
      li (TopLeftBlockEmbedding X) Q (bl m 1 * bl 1 b) * mp m.val.det s + cX s X * (Q (bl m 1 * bl 1 b) * mp m.val.det s) := by
  have h := ((qD hQ b X m).mul (cD s X m)).deriv
  simp only [ex_zero, mul_one] at h
  show deriv (fun t : ℝ => Q (bl (m * SmoothFunctionsOfMatrixEntries.ex X t) 1 * bl 1 b) * mp (m * SmoothFunctionsOfMatrixEntries.ex X t).val.det s) 0 = _
  rw [show (fun t : ℝ => Q (bl (m * SmoothFunctionsOfMatrixEntries.ex X t) 1 * bl 1 b) * mp (m * SmoothFunctionsOfMatrixEntries.ex X t).val.det s) =
    (fun t : ℝ => Q (bl (m * SmoothFunctionsOfMatrixEntries.ex X t) 1 * bl 1 b)) * fun t : ℝ => mp (m * SmoothFunctionsOfMatrixEntries.ex X t).val.det s from rfl, h]
  ring

end GeneralLinearForms.Proofs₂.LeviFunctionalBound
