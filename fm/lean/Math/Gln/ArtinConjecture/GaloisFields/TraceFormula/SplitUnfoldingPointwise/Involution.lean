import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfoldingPointwise.ChangeOfVariables
import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitMean.TwoSidedAverage
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitUnfolding
open ArtinGalois.EllipticWhittakerLocal

theorem cont_inv {α K : Type} [TopologicalSpace α] [NormedField K] {n : ℕ} {N : α → Matrix (Fin n) (Fin n) K}
    (hN : Continuous N) (hd : ∀ p, (N p).det ≠ 0) : Continuous fun p => (N p)⁻¹ := by
  have e : (fun p => (N p)⁻¹) = fun p => ((N p).det)⁻¹ • (N p).adjugate := funext fun p => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact (hN.matrix_det.inv₀ hd).smul hN.matrix_adjugate

section
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

theorem continuous_upperLeftBlockEmbed₃ (n r : ℕ) : Continuous fun a : Matrix (Fin r) (Fin r) Q.x.K => upperLeftBlockEmbed n a := by
  refine continuous_matrix fun i j => ?_
  simp only [upperLeftBlockEmbed, Matrix.of_apply]
  split_ifs <;> fun_prop

theorem continuous_splitLocalYElement (n r : ℕ) : Continuous fun y : (QL.InertMiddleCoordinates n r → Q.x.K) × (QL.OffBlockIndex n r → Q.x.K) => Q.splitLocalYElement n r y.1 y.2 := by
  refine continuous_matrix fun i j => ?_
  simp only [QS.splitLocalYElement, Matrix.of_apply]
  split_ifs <;> fun_prop

theorem continuous_splitUnipotentSection_prod (n r : ℕ) : Continuous fun p : (QL.TA n r → Q.x.K) × ((QL.UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K)) =>
    Q.splitUnipotentSection n r p.1 p.2.1 p.2.2 := by
  refine continuous_matrix fun i j => ?_
  simp only [QS.splitUnipotentSection, Matrix.of_apply]
  split_ifs <;> fun_prop

theorem nUp_cont (n r : ℕ) : Continuous fun z : Fin r → Q.x.K => Q.nUp n r r z := by
  refine continuous_matrix fun i j => ?_
  simp only [QS.nUp, Matrix.of_apply]
  split_ifs <;> fun_prop

theorem det_splitLocalYElement₂ {n r : ℕ} (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF : QL.OffBlockIndex n r → Q.x.K) : (Q.splitLocalYElement n r bM bF).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [QS.splitLocalYElement]
  · intro i j hij
    have : j.val < i.val := hij
    simp only [QS.splitLocalYElement, Matrix.of_apply]
    rw [if_neg (by intro e; subst e; exact lt_irrefl _ hij), dif_neg (by intro hh; exact absurd hh.1 (not_lt.2 hij.le))]

theorem det_orbitPoint_representative {n r : ℕ} (h : 2 * r < n) : (Q.sX n r (Q.eRS n r)).det = 1 := by
  rw [sX_eRS_eq_fromBlocks Q h, det_submatrix_equiv_self, det_fromBlocks_zero₁₂]; simp

theorem s0_sq {n r : ℕ} (h : 2 * r < n) : (blockSwapMatrix n r : Matrix (Fin n) (Fin n) Q.x.K) * blockSwapMatrix n r = 1 := by
  rw [s0_rep h, submatrix_mul_equiv, ← submatrix_one_equiv (e3 n r h.le)]
  congr 1
  rw [fromBlocks_multiply]
  simp only [fromBlocks_multiply, zeroPaddedColumnBlock_mul_zeroPaddedRowBlock, fromBlocks_mul_zeroPaddedColumnBlock, zeroPaddedRowBlock_mul_fromBlocks, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_one, Matrix.one_mul]
  rw [← fromBlocks_one]
  congr 1
  · ext p q; rcases p with i | i <;> rcases q with j | j <;> simp [Matrix.one_apply]
  · ext p c; rcases p with i | i <;> simp [zeroPaddedColumnBlock]
  · ext c p; rcases p with i | i <;> simp [zeroPaddedRowBlock]
  · ext c d; simp [Matrix.mul_apply, Fintype.sum_sum_type, zeroPaddedRowBlock, zeroPaddedColumnBlock, Matrix.one_apply]

end
end ArtinGaloisProofs.SplitUnfolding
