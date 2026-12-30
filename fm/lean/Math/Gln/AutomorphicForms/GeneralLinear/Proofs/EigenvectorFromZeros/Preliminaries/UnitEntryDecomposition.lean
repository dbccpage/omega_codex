import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AlgebraicAnalyticLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.MirabolicDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnitEntryDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation

section
variable {R : Type} [CommRing R] {m : ℕ}

theorem row_val (x : Fin m → R) : (row x).val = (col m x : GL (Fin (m + 1)) R).valᵀ := by
  show ((col m (-x) : GL (Fin (m + 1)) R)⁻¹).valᵀ = _
  rw [GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance.col_inv, neg_neg]

theorem row_inv (x : Fin m → R) : (row x)⁻¹ = row (-x) := by
  apply Units.ext
  rw [row_val]
  rfl

theorem mul_row (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (x : Fin m → R) (a : Fin (m + 1)) :
    (∀ j : Fin m, (M * (row x).val) a j.castSucc = M a j.castSucc + M a (Fin.last m) * x j) ∧
    (M * (row x).val) a (Fin.last m) = M a (Fin.last m) := by
  have hne : ∀ i : Fin m, ¬ (i.val = m) := fun i => i.2.ne
  have hne' : ∀ i : Fin m, ¬ (m = i.val) := fun i => i.2.ne'
  refine ⟨fun j => ?_, ?_⟩
  · rw [row_val, mul_apply, Fin.sum_univ_castSucc]
    simp [GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.col_apply, hne, hne', Fin.ext_iff, mul_add]
    simp [← Fin.ext_iff]
  · rw [row_val, mul_apply, Fin.sum_univ_castSucc]
    simp [GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.col_apply, hne, hne', Fin.ext_iff]

theorem scalarMatrix_val_eq_smul_one₄ (d : Rˣ) : (blockScalarDiagonal (m + 1) d : GL (Fin (m + 1)) R).val = (d : R) • 1 := by
  show diagonal _ = _
  ext a b
  simp [diagonal_apply, one_apply, Nat.lt_succ_iff.1 a.2]

theorem scalar_inv_val (d : Rˣ) : ((blockScalarDiagonal (m + 1) d : GL (Fin (m + 1)) R)⁻¹).val = ((d⁻¹ : Rˣ) : R) • 1 := by
  show diagonal _ = _
  ext a b
  simp [diagonal_apply, one_apply, Nat.lt_succ_iff.1 a.2]

theorem scalarMatrix_succ_mul_comm (d : Rˣ) (g : GL (Fin (m + 1)) R) : blockScalarDiagonal (m + 1) d * g = g * blockScalarDiagonal (m + 1) d := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, scalarMatrix_val_eq_smul_one₄]
  simp
end

theorem main : St_dec := by
  intro R _ m γ d hd
  set c : Fin m → R := fun j => γ.val (Fin.last m) j.castSucc / d with hc
  have hd0 : (d : R) ≠ 0 := d.ne_zero
  set p : GL (Fin (m + 1)) R := (blockScalarDiagonal (m + 1) d)⁻¹ * (γ * row (-c)) with hp
  have pv : ∀ a b, p.val a b = (d : R)⁻¹ * (γ.val * (row (-c)).val) a b := by
    intro a b
    rw [hp, Units.val_mul, scalar_inv_val, Units.val_mul]
    simp
  have hq : IsUnipotentFromRow m p := by
    intro a b ha hb
    have ea : a = Fin.last m := Fin.ext (by have := a.2; simp; omega)
    subst ea
    rw [pv]
    induction b using Fin.lastCases with
    | last => rw [(mul_row _ _ _).2, hd]; simp [hd0]
    | cast j =>
      rw [(mul_row _ _ _).1, hd, if_neg (Fin.castSucc_lt_last j).ne']
      simp only [hc, Pi.neg_apply]; field_simp; ring
  obtain ⟨h0, x, e, eh, -, ex⟩ := GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance.dec (GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main R (m + 1)) p hq
  refine ⟨h0, fun i j => ?_, ?_⟩
  · rw [eh, pv, (mul_row _ _ _).1]
    simp only [hc, Pi.neg_apply]; field_simp; ring
  · have ex' : x = fun i => γ.val i.castSucc (Fin.last m) / d := by
      funext i
      rw [ex, pv, (mul_row _ _ _).2]; field_simp
    rw [← ex', ← mul_assoc, ← scalarMatrix_succ_mul_comm, mul_assoc (blockScalarDiagonal _ _), ← e, hp, ← row_inv]
    group

end GeneralLinearForms.Proofs₂.UnitEntryDecomposition
