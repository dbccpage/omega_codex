import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HeightsConstantTerms

open Matrix RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.GodementJacquet.RapidDecayOnBands
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

lemma ln_one_eq_zero (hL : IdeleLogNormProperties k) : ln (1 : (Ad k)ˣ) = 0 := by
  have h := hL.mul 1 1
  rw [mul_one] at h
  linarith

lemma logNorm_idele_inv (hL : IdeleLogNormProperties k) (a : (Ad k)ˣ) : ln a⁻¹ = -ln a := by
  have h := hL.mul a a⁻¹
  rw [mul_inv_cancel, ln_one_eq_zero hL] at h
  linarith

lemma ln_pow_eq_natCast_mul (hL : IdeleLogNormProperties k) (a : (Ad k)ˣ) (m : ℕ) : ln (a ^ m) = m * ln a := by
  induction m with
  | zero => simp [ln_one_eq_zero hL]
  | succ m ih => rw [pow_succ, hL.mul, ih]; push_cast; ring

lemma lnd_mul_eq_add₂ (hL : IdeleLogNormProperties k) (g h : G k n) : lnd (g * h) = lnd g + lnd h := by
  simp only [lnd, map_mul, hL.mul]

lemma det_dia_adelic_eq_pow (t : (Ad k)ˣ) : GeneralLinearGroup.det (blockScalarDiagonal n t : G k n) = t ^ n := by
  apply Units.ext
  simp [blockScalarDiagonal, Matrix.det_diagonal, Fin.is_lt]

lemma lnd_dia_eq_natCast_mul_ln (hL : IdeleLogNormProperties k) (t : (Ad k)ˣ) : lnd (blockScalarDiagonal n t : G k n) = n * ln t := by
  rw [lnd, det_dia_adelic_eq_pow, ln_pow_eq_natCast_mul hL]

lemma adelic_scalar_mul_comm (t : (Ad k)ˣ) (h : G k n) : blockScalarDiagonal n t * h = h * blockScalarDiagonal n t := by
  apply Units.ext
  ext i j
  simp [blockScalarDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.is_lt, mul_comm]

lemma dia_eq_dg_const (t : (Ad k)ˣ) : (blockScalarDiagonal n t : G k n) = dg (fun _ => t) := by
  apply Units.ext
  ext i j
  simp [blockScalarDiagonal, dg, Fin.is_lt]

lemma tinv_rat_eq_rat_tinv (hW : ConverseTheoremPreliminaries.InverseTransposeLongWeylRules) (γ : GL (Fin n) k) : transposeInverse₃ (rat γ : G k n) = rat (transposeInverse₃ γ) :=
  (((hW k n).2.2.2.2.2 (Ad k) (algebraMap k (Ad k))).2 γ).symm

lemma lnd_tinv_eq_neg_lnd (hL : IdeleLogNormProperties k) (hW : ConverseTheoremPreliminaries.InverseTransposeLongWeylRules) (g : G k n) : lnd (transposeInverse₃ g) = -lnd g := by
  rw [lnd, ((hW (Ad k) n).1 g g).2.2, logNorm_idele_inv hL]
  rfl

end GeneralLinearForms.GodementJacquet.RapidDecayOnBands
