import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusContraction.LinearMap
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusContraction.Filtration

noncomputable section

namespace PadicSections
namespace G
namespace PolynomialDegree

open Polynomial StableImageTrace

variable {R : Type} [CommRing R] {Y : Finset R} {q : ℕ} [NeZero q]

theorem psi_poly (D : PsiSemilinearData.Dat (A0 R Y) q) (h1 : D.si (yA R Y) = yA R Y ^ q)
    (h2 : ∀ r : R, D.si (algebraMap R[X] (A0 R Y) (C r)) = algebraMap R[X] (A0 R Y) (C r))
    (hy : D.y = yA R Y) (B : ℕ) (Q : R[X]) (hQ : Q.natDegree ≤ q * B) :
    ∃ Q' : R[X], Q'.natDegree ≤ B ∧
      PsiSemilinearData.psi D (algebraMap R[X] (A0 R Y) Q) = algebraMap R[X] (A0 R Y) Q' := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  refine ⟨∑ i ∈ Finset.range (Q.natDegree + 1),
    if i % q = 0 then C (Q.coeff i) * X ^ (i / q) else 0, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
    have hi' := Finset.mem_range.mp hi
    have hb : i / q ≤ B := by
      rw [Nat.div_le_iff_le_mul_add_pred hq]; nlinarith
    split_ifs
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans hb)
    · simp
  · have hQ' := as_sum_range_C_mul_X_pow Q
    have e1 : PsiSemilinearData.psi D (algebraMap R[X] (A0 R Y) Q) =
        PsiLinearMap.psiL D h2 (algebraMap R[X] (A0 R Y) Q) := rfl
    rw [e1]
    conv_lhs => rw [hQ']
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have e2 : algebraMap R[X] (A0 R Y) (C (Q.coeff i) * X ^ i) = Q.coeff i • yA R Y ^ i := by
      rw [DenominatorFiltration.smul_eq, map_mul, map_pow]
    rw [e2, map_smul]
    have e3 : PsiLinearMap.psiL D h2 (yA R Y ^ i) = PsiSemilinearData.psi D (yA R Y ^ i) := rfl
    rw [e3, PsiLinearMap.psi_pow D h1 hy]
    split_ifs
    · rw [DenominatorFiltration.smul_eq, map_mul, map_pow]
    · simp

end PolynomialDegree
end G
end PadicSections
