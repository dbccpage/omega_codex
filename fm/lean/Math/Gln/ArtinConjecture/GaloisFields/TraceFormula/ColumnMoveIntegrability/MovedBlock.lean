import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMoveIntegrability.NilpotentRows
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ColumnMoveIntegrability
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

section
variable {n r j : ℕ} (h2r : 2 * r < n) (hr0 : 0 < r) (hrj : r < j) (hjn : j < n) (hnj : n < j + r)
include h2r hr0 hrj hjn hnj

theorem I3 (c : Fin (j - 1 + r - n + 1) → Q.x.K) (q : MixedParameterSpace Q n r j) :
    SectionStrictUpperPart Q n r j (Tm Q c q).2.1 q.2.2.1.1 = SectionStrictUpperPart Q n r j q.2.1 q.2.2.1.1 - SectionLowerLeftBlock Q n r j q.1 * NCm Q n r j (-(cHat Q r c)) -
      SectionLowerLeftBlock Q n r j q.1 * (NCm Q n r j (-(cHat Q r c)) * SectionStrictUpperPart Q n r j q.2.1 q.2.2.1.1) := by
  refine Matrix.ext fun i k => ?_
  rw [Matrix.sub_apply, Matrix.sub_apply, Lx_mul Q h2r hr0 hrj hjn hnj, Lx_mul Q h2r hr0 hrj hjn hnj]
  simp only [nilpotentColumn_mul_apply Q h2r hr0 hrj hjn hnj, Fin.coe_castLE, Fin.is_lt, dite_true]
  simp only [SectionStrictUpperPart, Tm, NCm, wB, QS.splitBlockSectionMatrix, Matrix.of_apply, Fin.coe_castLE, Fin.is_lt, and_true, Pi.neg_apply,
    mul_neg, neg_mul, Finset.sum_neg_distrib, ← mul_assoc, ← Finset.sum_mul, Fin.ext_iff]
  split_ifs <;> first | (exfalso; omega) | skip
  all_goals simp only [Fin.eta, mul_zero, mul_one, Finset.sum_const_zero, mul_neg, Finset.sum_neg_distrib, sub_zero,
    neg_zero, sub_neg_eq_add, add_zero, zero_add, neg_neg]
  all_goals first | rfl | ring1 | (congr 2; exact apply_index_congr _ _ _ _ _ _ _ rfl (by dsimp only; omega))
end

end ArtinGaloisProofs.ColumnMoveIntegrability
