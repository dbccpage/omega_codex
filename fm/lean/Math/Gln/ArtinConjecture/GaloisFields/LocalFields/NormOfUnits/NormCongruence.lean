import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Analysis.Normed.Field.Ultra
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.normUnit
open Polynomial IntermediateField

theorem eval_sub_one {K : Type*} [NormedField K] [IsUltrametricDist K] (Q : K[X])
    (h0 : Q.coeff 0 = 1) (hc : ∀ n, ‖Q.coeff n‖ ≤ 1) {s : K} (hs : ‖s‖ ≤ 1) :
    ‖Q.eval s - 1‖ ≤ ‖s‖ := by
  have hQ := Polynomial.divX_mul_X_add Q
  have e : Q.eval s - 1 = (Q.divX).eval s * s := by
    conv_lhs => rw [← hQ]
    simp [h0]
  rw [e, norm_mul]
  have hle : ‖Q.divX.eval s‖ ≤ 1 := by
    rw [Polynomial.eval_eq_sum_range]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro i _
    rw [norm_mul, norm_pow, Polynomial.coeff_divX]
    exact mul_le_one₀ (hc _) (by positivity) (pow_le_one₀ (norm_nonneg _) hs)
  calc ‖Q.divX.eval s‖ * ‖s‖ ≤ 1 * ‖s‖ := by gcongr
    _ = ‖s‖ := one_mul _

theorem pow_sub_one {K : Type*} [NormedField K] [IsUltrametricDist K] {a : K} {ε : ℝ} (hε : ε ≤ 1)
    (ha : ‖a - 1‖ ≤ ε) (r : ℕ) : ‖a ^ r - 1‖ ≤ ε := by
  have ha1 : ‖a‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (a - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le (ha.trans hε) le_rfl)
  induction r with
  | zero => rw [pow_zero, sub_self, norm_zero]; exact (norm_nonneg _).trans ha
  | succ r ih =>
    have e : a ^ (r + 1) - 1 = a * (a ^ r - 1) + (a - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ha)
    rw [norm_mul]
    calc ‖a‖ * ‖a ^ r - 1‖ ≤ 1 * ε := by gcongr
      _ = ε := one_mul _

theorem norm_one_add {K L : Type*} [NormedField K] [IsUltrametricDist K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (u : L) (hu : ∀ n, ‖(minpoly K u).coeff n‖ ≤ 1) {t : K} (ht : ‖t‖ ≤ 1) :
    ‖Algebra.norm K (1 + algebraMap K L t * u) - 1‖ ≤ ‖t‖ := by
  have hint : IsIntegral K u := Algebra.IsIntegral.isIntegral u
  let pb := IntermediateField.adjoin.powerBasis hint
  let A := Algebra.leftMulMatrix pb.basis pb.gen
  let y : K⟮u⟯ := 1 + algebraMap K K⟮u⟯ t * IntermediateField.AdjoinSimple.gen K u
  have hy : algebraMap K⟮u⟯ L y = 1 + algebraMap K L t * u := by simp [y]
  have h1 : Algebra.norm K (1 + algebraMap K L t * u) = Algebra.norm K y ^ Module.finrank K⟮u⟯ L := by
    rw [← hy, ← Algebra.norm_norm (S := K⟮u⟯), Algebra.norm_algebraMap, map_pow]
  have e1 : Algebra.leftMulMatrix pb.basis y = 1 + t • A := by
    have hg : pb.gen = IntermediateField.AdjoinSimple.gen K u := IntermediateField.adjoin.powerBasis_gen hint
    simp only [y, A, hg, map_add, map_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      map_smul]
  have e2 : (Polynomial.evalRingHom (-t)).mapMatrix (1 - (X : K[X]) • A.map C) = 1 + t • A := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.one_apply, coe_evalRingHom, eval_sub, smul_eq_mul, eval_mul, eval_X,
      eval_C]
    split_ifs <;> simp
  have h2 : Algebra.norm K y = (A.charpolyRev).eval (-t) := by
    rw [Algebra.norm_eq_matrix_det pb.basis, e1, ← e2, ← RingHom.map_det]
    rfl
  have hQ : A.charpolyRev = (minpoly K u).reverse := by
    rw [← Matrix.reverse_charpoly, charpoly_leftMulMatrix, IntermediateField.adjoin.powerBasis_gen hint,
      IntermediateField.minpoly_gen]
  have hmon : (minpoly K u).Monic := minpoly.monic hint
  have h3 : ‖Algebra.norm K y - 1‖ ≤ ‖t‖ := by
    rw [h2, hQ, ← norm_neg t]
    refine eval_sub_one _ ?_ (fun n => ?_) (by rw [norm_neg]; exact ht)
    · rw [coeff_zero_reverse, hmon.leadingCoeff]
    · rw [coeff_reverse]; exact hu _
  rw [h1]
  exact pow_sub_one ht h3 _

end ArtinGaloisProofs.normUnit
