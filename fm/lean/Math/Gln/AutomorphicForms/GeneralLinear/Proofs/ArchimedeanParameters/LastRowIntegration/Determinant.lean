import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.LocalRankinSelberg
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.UnipotentFolding
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IwasawaDecomposition.DeterminantDensity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}

theorem gm_val {M : Mx n 𝕜} (h : IsUnit (of M)) : (gm M).val = of M := by
  rw [gm, dif_pos h]; rfl
theorem gm_eq (g : GL (Fin n) 𝕜) {M : Mx n 𝕜} (h : of M = g.val) : gm M = g := by
  have hu : IsUnit (of M) := h ▸ g.isUnit
  exact Units.ext (by rw [gm_val hu, h])
theorem gm_not {M : Mx n 𝕜} (h : ¬ IsUnit (of M)) : gm M = 1 := by rw [gm, dif_neg h]
theorem gm_r (M : Mx n 𝕜) : gm M = GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration.r M := by
  by_cases h : IsUnit (of M)
  · exact gm_eq _ (congrArg of (GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration.e_r h)).symm
  · rw [gm_not h, GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration.r, Function.extend_apply']
    rintro ⟨g, hg⟩
    exact h (by rw [← hg]; exact g.isUnit)
theorem gm_meas [MeasurableSpace 𝕜] [BorelSpace 𝕜] : Measurable (gm : Mx n 𝕜 → GL (Fin n) 𝕜) := by
  have : (gm : Mx n 𝕜 → GL (Fin n) 𝕜) = GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration.r := funext gm_r
  rw [this]; exact GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration.meas_r

theorem up_cc (g : GL (Fin m) 𝕜) (i j : Fin m) : (up m.le_succ g).val i.castSucc j.castSucc = g.val i j := by
  simp [up, inc, Matrix.mul_apply, Matrix.one_apply, Matrix.sub_apply, Fin.val_inj]
theorem up_cl (g : GL (Fin m) 𝕜) (i : Fin m) : (up m.le_succ g).val i.castSucc (Fin.last m) = 0 := by
  have : ∀ k : Fin m, m ≠ k.val := fun k => k.2.ne'
  have h2 : i.val ≠ m := i.2.ne
  simp [up, inc, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff, this, h2]
theorem up_lc (g : GL (Fin m) 𝕜) (j : Fin m) : (up m.le_succ g).val (Fin.last m) j.castSucc = 0 := by
  have : ∀ k : Fin m, m ≠ k.val := fun k => k.2.ne'
  simp [up, inc, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff, this]
theorem upper_left_embedding_last_last (g : GL (Fin m) 𝕜) : (up m.le_succ g).val (Fin.last m) (Fin.last m) = 1 := by
  have : ∀ k : Fin m, m ≠ k.val := fun k => k.2.ne'
  simp [up, inc, Matrix.mul_apply, Matrix.one_apply, this]

def AppendLastRow (y : Fin (m + 1) → 𝕜) (Z : Fin m → Fin (m + 1) → 𝕜) : Mx (m + 1) 𝕜 := fun a => Fin.lastCases (motive := fun _ => Fin (m + 1) → 𝕜) y Z a
def AppendLastColumn₂ (x : Mx m 𝕜) (b : Fin m → 𝕜) : Fin m → Fin (m + 1) → 𝕜 := fun i j => Fin.lastCases (motive := fun _ => 𝕜) (b i) (x i) j
def el : Fin (m + 1) → 𝕜 := Pi.single (Fin.last m) 1
def lastRowMatrix₃ (y : Fin (m + 1) → 𝕜) : Mx (m + 1) 𝕜 := fun a b => if a = Fin.last m then y b else if a = b then 1 else 0

@[simp] theorem Rw_l (y : Fin (m + 1) → 𝕜) (Z) : AppendLastRow y Z (Fin.last m) = y := by simp [AppendLastRow]
@[simp] theorem Rw_c (y : Fin (m + 1) → 𝕜) (Z) (i : Fin m) : AppendLastRow y Z i.castSucc = Z i := by simp [AppendLastRow]
@[simp] theorem Zx_last (x : Mx m 𝕜) (b) (i : Fin m) : AppendLastColumn₂ x b i (Fin.last m) = b i := by simp [AppendLastColumn₂]
@[simp] theorem Zx_castSucc (x : Mx m 𝕜) (b) (i j : Fin m) : AppendLastColumn₂ x b i j.castSucc = x i j := by simp [AppendLastColumn₂]

theorem Rw_mul (Z : Fin m → Fin (m + 1) → 𝕜) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) :
    of (AppendLastRow el Z) * M = of (AppendLastRow (M (Fin.last m)) (of.symm (of Z * M))) := by
  ext a b
  refine Fin.lastCases ?_ (fun i => ?_) a
  · simp [Matrix.mul_apply, el, Pi.single_apply]
  · simp [Matrix.mul_apply]

theorem det_eta (y : Fin (m + 1) → 𝕜) : (of (lastRowMatrix₃ y)).det = y (Fin.last m) := by
  rw [Matrix.det_of_isLowerTriangular, Fin.prod_univ_castSucc]
  · have : ∀ i : Fin m, i.val ≠ m := fun i => i.2.ne
    simp [lastRowMatrix₃, Fin.ext_iff, this]
  · intro a b hab
    have hab' : a < b := hab
    have h1 : a ≠ Fin.last m := fun h => by rw [h] at hab'; exact absurd (Fin.le_last b) (not_le.2 hab')
    simp [lastRowMatrix₃, h1, hab'.ne]

theorem eta_val {y : Fin (m + 1) → 𝕜} (h : y (Fin.last m) ≠ 0) : (eta y).val = of (lastRowMatrix₃ y) :=
  gm_val ((Matrix.isUnit_iff_isUnit_det _).2 (by show IsUnit (of (lastRowMatrix₃ y)).det; rw [det_eta]; exact h.isUnit))

theorem det_E (x : Mx m 𝕜) (b : Fin m → 𝕜) : (of (AppendLastRow el (AppendLastColumn₂ x b))).det = (of x).det := by
  rw [Matrix.det_succ_row _ (Fin.last m), Fin.sum_univ_castSucc]
  have h : (of (AppendLastRow el (AppendLastColumn₂ x b))).submatrix (Fin.last m).succAbove (Fin.last m).succAbove = of x := by
    ext i j; simp [Fin.succAbove_last]
  rw [h]
  have : ∀ i : Fin m, i.val ≠ m := fun i => i.2.ne
  simp [el, Pi.single_apply, Fin.ext_iff, ← two_mul, this]
end GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
