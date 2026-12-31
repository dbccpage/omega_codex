import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.UnipotentConvergence

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.BlockGramMatrix
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : St_gram := by
  intro 𝕜 _ n y t o j hy ho
  set B : Matrix {a : Fin n // j ≤ a.val} {a : Fin n // j ≤ a.val} 𝕜 := fun a b => y.val a.1 b.1 * (t b.1).val with hB
  have hyd : ∀ a c, (y * dg t).val a c = y.val a c * (t c).val := by
    intro a c
    simp [dg, Matrix.mul_apply, Matrix.diagonal_apply]
  have hgg : (y * dg t * o).val * (y * dg t * o).val.conjTranspose = (y * dg t).val * (y * dg t).val.conjTranspose := by
    have ho' : o.val * o.val.conjTranspose = 1 := ho
    rw [Units.val_mul (y * dg t) o, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc o.val, ho', Matrix.one_mul]
  have hsub : ((y * dg t).val * (y * dg t).val.conjTranspose).submatrix (Subtype.val : {a : Fin n // j ≤ a.val} → Fin n) Subtype.val = B * B.conjTranspose := by
    ext a b
    have e1 : (((y * dg t).val * (y * dg t).val.conjTranspose).submatrix (Subtype.val : {a : Fin n // j ≤ a.val} → Fin n) Subtype.val) a b =
        ∑ c : Fin n, y.val a.1 c * (t c).val * star (y.val b.1 c * (t c).val) := by
      rw [Matrix.submatrix_apply, Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, hyd]
    have e2 : (B * B.conjTranspose) a b = ∑ c : {a : Fin n // j ≤ a.val}, y.val a.1 c.1 * (t c.1).val * star (y.val b.1 c.1 * (t c.1).val) := by
      rw [Matrix.mul_apply]; rfl
    rw [e1, e2, ← Finset.sum_subtype (Finset.univ.filter fun c : Fin n => j ≤ c.val) (fun x => by simp) (fun c => y.val a.1 c * (t c).val * star (y.val b.1 c * (t c).val))]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
    have hc' : c.val < j := by simpa using hc
    have hca : c < a.1 := Fin.lt_def.mpr (lt_of_lt_of_le hc' a.2)
    rw [hy a.1 c (le_of_lt hca), if_neg (ne_of_gt hca)]; simp
  have dB : B.det = ∏ l : {a : Fin n // j ≤ a.val}, (t l.1).val := by
    rw [Matrix.det_of_upperTriangular (M := B) (fun a b hab => by
      have hab' : b.1 < a.1 := hab
      have : y.val a.1 b.1 = 0 := by
        rw [hy a.1 b.1 (le_of_lt hab'), if_neg (ne_of_gt hab')]
      simp [hB, this])]
    refine Finset.prod_congr rfl fun l _ => ?_
    simp [hB, hy l.1 l.1 le_rfl]
  rw [hgg, hsub, Matrix.det_mul, Matrix.det_conjTranspose, dB, star_prod, ← Finset.prod_mul_distrib]
  push_cast
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [RCLike.star_def, RCLike.mul_conj]

end GeneralLinearForms.Proofs₂.BlockGramMatrix
