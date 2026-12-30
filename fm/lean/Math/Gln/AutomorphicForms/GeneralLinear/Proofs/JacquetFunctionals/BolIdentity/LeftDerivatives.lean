import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BolIdentity.ScalarIdentity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.BolIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {n : ℕ}

theorem val_exp_single_eq_one_add (el : ElementaryMatricesGenerateUnipotent) {a b : Fin n} (h : a ≠ b) (z : ℂ) : (ex (single a b z)).val = 1 + single a b z := (el ℂ n).1 a b z h

theorem ex_add (el : ElementaryMatricesGenerateUnipotent) {a b : Fin n} (h : a ≠ b) (z z' : ℂ) : ex (single a b z) * ex (single a b z') = ex (single a b (z + z')) := by
  apply Units.ext
  rw [Units.val_mul, val_exp_single_eq_one_add el h, val_exp_single_eq_one_add el h, val_exp_single_eq_one_add el h, mul_add, add_mul, add_mul, single_mul_single_of_ne _ _ _ _ h.symm, single_add]
  simp only [one_mul, mul_one, add_zero]; abel

theorem ex_zero (el : ElementaryMatricesGenerateUnipotent) {a b : Fin n} (h : a ≠ b) : ex (single a b (0 : ℂ)) = 1 := by
  apply Units.ext
  rw [val_exp_single_eq_one_add el h]; simp

def LeftExpTranslate (q p : Fin n) (f : GL (Fin n) ℂ → ℂ) (g : GL (Fin n) ℂ) (w : ℂ) : ℂ := f (ex (single q p w) * g)

theorem so_Fg (el : ElementaryMatricesGenerateUnipotent) {q p : Fin n} (h : q ≠ p) {f : GL (Fin n) ℂ → ℂ} (hf : Sm f) (g : GL (Fin n) ℂ) : SO Set.univ (LeftExpTranslate q p f g) := by
  obtain ⟨Φ, hΦ, hfΦ⟩ := hf 1
  have e : LeftExpTranslate q p f g = fun w => Φ ((g.val : Fin n → Fin n → ℂ) + w • ((single q p (1 : ℂ) * g.val : Matrix (Fin n) (Fin n) ℂ) : Fin n → Fin n → ℂ)) := by
    funext w
    have := hfΦ (ex (single q p w) * g)
    simp only [one_mul, MonoidHom.id_apply] at this
    rw [LeftExpTranslate, this, Units.val_mul, val_exp_single_eq_one_add el h, add_mul, one_mul]
    congr 1
    have : single q p w = w • single q p (1 : ℂ) := by simp
    rw [this, smul_mul_assoc]; rfl
  have ho : IsOpen {x : Fin n → Fin n → ℂ | (Matrix.of x).det ≠ 0} := by
    refine isOpen_ne_fun ?_ continuous_const
    exact Continuous.matrix_det (continuous_id)
  intro w _
  rw [e]
  have hmem : ((g.val : Fin n → Fin n → ℂ) + w • ((single q p (1 : ℂ) * g.val : Matrix (Fin n) (Fin n) ℂ) : Fin n → Fin n → ℂ)) ∈ {x : Fin n → Fin n → ℂ | (Matrix.of x).det ≠ 0} := by
    have h1 : (ex (single q p w) * g).val = Matrix.of ((g.val : Fin n → Fin n → ℂ) + w • ((single q p (1 : ℂ) * g.val : Matrix (Fin n) (Fin n) ℂ) : Fin n → Fin n → ℂ)) := by
      rw [Units.val_mul, val_exp_single_eq_one_add el h, add_mul, one_mul]
      have : single q p w = w • single q p (1 : ℂ) := by simp
      rw [this, smul_mul_assoc]; rfl
    show (Matrix.of _).det ≠ 0
    rw [← h1]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (ex (single q p w) * g).isUnit).ne_zero
  refine ((hΦ.contDiffAt (ho.mem_nhds hmem))).comp w ?_
  exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt

theorem leftField_single_exp_mul_eq_fderiv (el : ElementaryMatricesGenerateUnipotent) {q p : Fin n} (h : q ≠ p) (hf : GL (Fin n) ℂ → ℂ) (H : ℂ → ℂ) (g : GL (Fin n) ℂ) (hH : ∀ w, hf (ex (single q p w) * g) = H w)
    (w v : ℂ) (hd : DifferentiableAt ℝ H w) : lfl (single q p v) hf (ex (single q p w) * g) = fderiv ℝ H w v := by
  rw [← hd.lineDeriv_eq_fderiv]
  unfold lfl lineDeriv
  congr 1
  funext t
  have : (Matrix.isUnit_exp ((t : ℂ) • single q p v)).unit = ex (single q p ((t : ℂ) * v)) := by
    unfold ex; congr 1; simp
  rw [this, ← mul_assoc, ex_add el h, hH]
  congr 1
  simp [add_comm]

theorem lEb_eq (el : ElementaryMatricesGenerateUnipotent) {q p : Fin n} (h : q ≠ p) (hf : GL (Fin n) ℂ → ℂ) (H : ℂ → ℂ) (g : GL (Fin n) ℂ) (hH : ∀ w, hf (ex (single q p w) * g) = H w)
    (w : ℂ) (hd : DifferentiableAt ℝ H w) : antiholomorphicLeftField q p hf (ex (single q p w) * g) = db H w := by
  unfold antiholomorphicLeftField db
  rw [leftField_single_exp_mul_eq_fderiv el h hf H g hH w 1 hd, leftField_single_exp_mul_eq_fderiv el h hf H g hH w I hd]

theorem iterate_antiholomorphicLeftField_eq_iterate_dbar (el : ElementaryMatricesGenerateUnipotent) {q p : Fin n} (h : q ≠ p) {f : GL (Fin n) ℂ → ℂ} (hf : Sm f) (g : GL (Fin n) ℂ) (k : ℕ) (w : ℂ) :
    ((antiholomorphicLeftField q p)^[k] f) (ex (single q p w) * g) = db^[k] (LeftExpTranslate q p f g) w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact lEb_eq el h _ _ g ih w (((so_Fg el h hf g).it k).diff trivial)

theorem D_eq (el : ElementaryMatricesGenerateUnipotent) {q p : Fin n} (h : q ≠ p) {f : GL (Fin n) ℂ → ℂ} (hf : Sm f) (g : GL (Fin n) ℂ) (k : ℕ) :
    ((antiholomorphicLeftField q p)^[k] f) g = db^[k] (LeftExpTranslate q p f g) 0 := by
  rw [← iterate_antiholomorphicLeftField_eq_iterate_dbar el h hf g k 0, ex_zero el h, one_mul]

end GeneralLinearForms.Proofs₂.BolIdentity
