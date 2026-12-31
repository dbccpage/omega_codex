import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Majorants
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Iwasawa.EntryBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.DescentGroupMeasure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.Proofs₂.IwasawaEntryBound

theorem main : IwasawaMaximalMinorBound := by
  intro 𝕜 _ n X y o t j e hy ho hX
  set B : Matrix {a : Fin n // j ≤ a.val} {a : Fin n // j ≤ a.val} 𝕜 := fun a b => y.val a.1 b.1 * (t b.1).val with hB
  set O : Matrix {a : Fin n // j ≤ a.val} {a : Fin n // j ≤ a.val} 𝕜 := fun a b => o.val a.1 (e b) with hO
  have hyd : ∀ a c, (y * dg t).val a c = y.val a c * (t c).val := by
    intro a c
    simp [dg, Matrix.mul_apply, Matrix.diagonal_apply]
  have hMB : X.val.submatrix Subtype.val e = B * O := by
    ext a b
    rw [Matrix.mul_apply, Matrix.submatrix_apply]
    simp only [hB, hO]
    rw [hX, Units.val_mul, Matrix.mul_apply]
    simp only [hyd]
    rw [← Finset.sum_subtype (Finset.univ.filter fun c : Fin n => j ≤ c.val) (by simp) (fun c => y.val a.1 c * (t c).val * o.val c (e b))]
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
  have dO : ‖O.det‖ ≤ n.factorial := by
    refine (det_bd O fun a b => ent_le o ho _ _).trans ?_
    have : Fintype.card {a : Fin n // j ≤ a.val} ≤ n := by
      simpa using Fintype.card_subtype_le (fun l : Fin n => j ≤ l.val)
    exact_mod_cast Nat.factorial_le this
  rw [hMB, Matrix.det_mul, norm_mul, dB, norm_prod, mul_comm]
  exact mul_le_mul_of_nonneg_right dO (Finset.prod_nonneg fun _ _ => norm_nonneg _)

end GeneralLinearForms.Proofs₂.DescentGroupMeasure
