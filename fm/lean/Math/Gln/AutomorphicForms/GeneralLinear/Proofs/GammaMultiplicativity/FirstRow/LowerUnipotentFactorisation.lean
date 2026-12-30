import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FirstRowBlockMatrices
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InductiveStep.SeriesRelation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.RowBlockIntegralFirstPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.SupportCuttingStep GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

open GeneralLinearForms.Proofs₂.GammaInductiveStep

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

section pure
variable {K : Type} [CommRing K] {m : ℕ}

@[simp] theorem borderedMatrix_zero_zero (a : K) (r w : Fin m → K) (x : Mx m K) : bk a r w x 0 0 = a := rfl
@[simp] theorem borderedMatrix_zero_succ (a : K) (r w : Fin m → K) (x : Mx m K) (j : Fin m) : bk a r w x 0 j.succ = r j := rfl
@[simp] theorem borderedMatrix_succ_zero (a : K) (r w : Fin m → K) (x : Mx m K) (i : Fin m) : bk a r w x i.succ 0 = w i := rfl
@[simp] theorem borderedMatrix_succ_succ (a : K) (r w : Fin m → K) (x : Mx m K) (i j : Fin m) : bk a r w x i.succ j.succ = x i j := rfl

theorem blockMatrix_mul₈ (a a' : K) (r w r' w' : Fin m → K) (x x' : Mx m K) :
    of (bk a r w x) * of (bk a' r' w' x') = of (bk (a * a' + r ⬝ᵥ w') (a • r' + r ᵥ* of x') (a' • w + of x *ᵥ w') (of.symm (vecMulVec w r' + of x * of x'))) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, dotProduct, Matrix.vecMul, Matrix.mulVec, vecMulVec_apply, mul_comm]

theorem blockMatrix_one₇ : of (bk (1 : K) (0 : Fin m → K) 0 (of.symm 1)) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp [Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem trace_blockMatrix₂ (a : K) (r w : Fin m → K) (x : Mx m K) : (of (bk a r w x)).trace = a + (of x).trace := by
  simp [Matrix.trace, Fin.sum_univ_succ]

theorem det_bk_upperTriangular (a : K) (r : Fin m → K) (x : Mx m K) : (of (bk a r 0 x)).det = a * (of x).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [of_apply, borderedMatrix_succ_zero, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, borderedMatrix_zero_zero, Fin.val_zero, pow_zero, one_mul]
  congr 2

theorem det_bk_lowerUnipotent (w : Fin m → K) : (of (bk (1 : K) 0 w (of.symm 1))).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [of_apply, borderedMatrix_zero_succ, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, borderedMatrix_zero_zero, Fin.val_zero, pow_zero, one_mul]
  have : (of (bk (1 : K) 0 w (of.symm 1))).submatrix Fin.succ (Fin.succAbove 0) = 1 := by
    ext i j; simp [Matrix.one_apply]
  rw [this, det_one]

theorem bk_eq_upper_mul_lowerUnipotent (τ : K) (r u : Fin m → K) (x : Mx m K) : of (bk (τ + r ⬝ᵥ u) r (of x *ᵥ u) x) = of (bk τ r 0 x) * of (bk (1 : K) 0 u (of.symm 1)) := by
  rw [blockMatrix_mul₈]; simp

theorem det_blockMatrix₃ (τ : K) (r u : Fin m → K) (x : Mx m K) : (of (bk (τ + r ⬝ᵥ u) r (of x *ᵥ u) x)).det = τ * (of x).det := by
  rw [bk_eq_upper_mul_lowerUnipotent, det_mul, det_bk_upperTriangular, det_bk_lowerUnipotent, mul_one]

def Lw (u : Fin m → K) : GL (Fin (m + 1)) K :=
  ⟨of (bk (1 : K) 0 u (of.symm 1)), of (bk (1 : K) 0 (-u) (of.symm 1)), by rw [blockMatrix_mul₈, ← blockMatrix_one₇]; simp, by rw [blockMatrix_mul₈, ← blockMatrix_one₇]; simp⟩

theorem val_dia_one_eq_bk (τ : Kˣ) : (blockScalarDiagonal 1 τ : GL (Fin (m + 1)) K).val = of (bk τ.val 0 0 (of.symm 1)) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp [blockScalarDiagonal, Matrix.diagonal_apply, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem lowerBlock_eq_blockMatrix (g : GL (Fin m) K) : (lo (Nat.add_comm 1 m) g).val = of (bk (1 : K) 0 0 (of.symm g.val)) := by
  ext i j
  rw [lo_val]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp [Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem unipotent_eq_blockMatrix (y : Fin m → K) : (uni (i := 1) (fun p : Blk (m + 1) 1 => y ⟨p.1.2.val - 1, by have := p.2.2; have := p.1.2.2; omega⟩) : GL (Fin (m + 1)) K).val = of (bk (1 : K) y 0 (of.symm 1)) := by
  ext i j
  rw [uni_val]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp [Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem fac (τ : Kˣ) (r u : Fin m → K) (g : GL (Fin m) K) : ∃ y : Blk (m + 1) 1 → K,
    of (bk (τ.val + r ⬝ᵥ u) r (g.val *ᵥ u) (of.symm g.val)) = (uni y * (blockScalarDiagonal 1 τ * lo (Nat.add_comm 1 m) g * Lw u)).val := by
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin m) (Fin m) K, G * g.val = 1 := ⟨g⁻¹.val, by rw [← Units.val_mul, inv_mul_cancel]; rfl⟩
  refine ⟨fun p : Blk (m + 1) 1 => (r ᵥ* G) ⟨p.1.2.val - 1, by have := p.2.2; have := p.1.2.2; omega⟩, ?_⟩
  rw [Units.val_mul, Units.val_mul, Units.val_mul, unipotent_eq_blockMatrix (r ᵥ* G), val_dia_one_eq_bk, lowerBlock_eq_blockMatrix]
  show _ = _ * (_ * _ * of (bk (1 : K) 0 u (of.symm 1)))
  rw [blockMatrix_mul₈, blockMatrix_mul₈, blockMatrix_mul₈]
  have e1 : (r ᵥ* G) ᵥ* g.val = r := by rw [Matrix.vecMul_vecMul, hG, Matrix.vecMul_one]
  have e2 : (r ᵥ* G) ⬝ᵥ (g.val *ᵥ u) = r ⬝ᵥ u := by rw [Matrix.dotProduct_mulVec, e1]
  simp [e1, e2]

end pure
end GeneralLinearForms.Proofs₂.RowBlockIntegralFirstPart
