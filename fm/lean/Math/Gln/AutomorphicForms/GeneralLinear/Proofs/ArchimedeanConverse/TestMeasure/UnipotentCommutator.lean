import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.RamifiedOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SphericalHeckeAlgebra.DoubleCosets

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestMeasureDualVanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanConverse

variable {R : Type} [CommRing R] {n : ℕ}

lemma partialScalar_inv₂ (p : ℕ) (s : Rˣ) : (blockScalarDiagonal p s⁻¹ : GL (Fin n) R) = (blockScalarDiagonal p s)⁻¹ := by
  apply Units.ext; rfl

lemma diagonalElement_mul_apply (p : ℕ) (s : Rˣ) (a b : Fin n) (Y : Matrix (Fin n) (Fin n) R) :
    ((blockScalarDiagonal p s : GL (Fin n) R).val * Y) a b = (if a.val < p then s.val else 1) * Y a b := by
  show ((diagonal fun a : Fin n => if a.val < p then s.val else 1) * Y) a b = _
  rw [Matrix.diagonal_mul]

lemma mul_partialScalar_apply (p : ℕ) (s : Rˣ) (a b : Fin n) (Y : Matrix (Fin n) (Fin n) R) :
    (Y * (blockScalarDiagonal p s : GL (Fin n) R).val) a b = Y a b * (if b.val < p then s.val else 1) := by
  show (Y * (diagonal fun a : Fin n => if a.val < p then s.val else 1)) a b = _
  rw [Matrix.mul_diagonal]

lemma blockEmbed_mul_partialScalar_comm (M : MatApi R n) (p : ℕ) (h : p ≤ n) (A : GL (Fin p) R) (s : Rˣ) : up h A * blockScalarDiagonal p s = blockScalarDiagonal p s * up h A := by
  apply Units.ext
  ext a b
  show ((up h A).val * (blockScalarDiagonal p s : GL (Fin n) R).val) a b = ((blockScalarDiagonal p s : GL (Fin n) R).val * (up h A).val) a b
  rw [diagonalElement_mul_apply, mul_partialScalar_apply, (M.up p h A).2.2.2.2 a b]
  by_cases e : a.val < p ∧ b.val < p
  · rw [dif_pos e, if_pos e.1, if_pos e.2, mul_comm]
  · rw [dif_neg e]
    by_cases hab : a = b
    · subst hab; rw [mul_comm]
    · simp [hab]

lemma superdiagonal_conj_partialScalar (p : ℕ) (s : Rˣ) (Y : GL (Fin n) R) : sup p (blockScalarDiagonal p s * Y * (blockScalarDiagonal p s)⁻¹) = sup p Y := by
  unfold sup
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hh
  · rw [← partialScalar_inv₂]
    show (((blockScalarDiagonal p s : GL (Fin n) R).val * Y.val) * (blockScalarDiagonal p s⁻¹ : GL (Fin n) R).val) a b = _
    rw [mul_partialScalar_apply, diagonalElement_mul_apply, if_neg (by omega), if_neg (by omega), one_mul, mul_one]
  · rfl

lemma sup_one (M : MatApi R n) (p : ℕ) : sup p (1 : GL (Fin n) R) = 0 := by
  have h1 : Uni (1 : GL (Fin n) R) := (M.zs 0).1.1
  have := M.sup p 1 1 h1 h1
  rw [mul_one] at this
  exact (add_eq_left.mp this.symm)

lemma commutator_unipotent_dia_mem_and_sup_eq_zero (M : MatApi R n) (p : ℕ) (h : p ≤ n) (U : GL (Fin n) R) (hU : Uni U) (s : Rˣ) :
    IsUnipotentTrivialColumns₂ p (U * blockScalarDiagonal p s * U⁻¹ * (blockScalarDiagonal p s)⁻¹) ∧ sup p (U * blockScalarDiagonal p s * U⁻¹ * (blockScalarDiagonal p s)⁻¹) = 0 := by
  have hq : IsUnipotentFromRow p U := fun a b _ hab => hU a b hab
  obtain ⟨Z, A, hZ, rfl⟩ := (M.qz p h U).1 hq
  have e : Z * up h A * blockScalarDiagonal p s * (Z * up h A)⁻¹ * (blockScalarDiagonal p s)⁻¹ = Z * (blockScalarDiagonal p s * Z⁻¹ * (blockScalarDiagonal p s)⁻¹) := by
    rw [mul_assoc Z, blockEmbed_mul_partialScalar_comm M p h A s]; group
  have hZi : IsUnipotentTrivialColumns₂ p Z⁻¹ := (M.zs p).2.2 Z hZ
  have hW : IsUnipotentTrivialColumns₂ p (blockScalarDiagonal p s * Z⁻¹ * (blockScalarDiagonal p s)⁻¹) := by
    have := M.dg.2.2.2 p (fun j => if j.val < p then s⁻¹ else 1) Z⁻¹ hZi
    rw [← M.dg.2.2.1 p s⁻¹, partialScalar_inv₂, inv_inv] at this
    exact this
  rw [e]
  refine ⟨(M.zs p).2.1 _ _ hZ hW, ?_⟩
  rw [M.sup p _ _ hZ.1 hW.1, superdiagonal_conj_partialScalar, ← M.sup p _ _ hZ.1 hZi.1, mul_inv_cancel, sup_one M]

lemma zs_and_superdiagonal_blockUnipotent {p : ℕ} (y : Blk n p → R) : IsUnipotentTrivialColumns₂ p (uni y : GL (Fin n) R) ∧ sup p (uni y : GL (Fin n) R) = 0 := by
  have hv : ∀ a b : Fin n, (uni y : GL (Fin n) R).val a b = (if a = b then 1 else 0) + if h : a.val < p ∧ p ≤ b.val then y ⟨(a, b), h⟩ else 0 := by
    intro a b
    show ((1 : Matrix (Fin n) (Fin n) R) + blk y) a b = _
    simp [blk, Matrix.one_apply]
  refine ⟨⟨fun a b hab => ?_, fun a b hb hab => ?_⟩, ?_⟩
  · rw [hv, dif_neg, add_zero]
    rintro ⟨h1, h2⟩
    have : b.val ≤ a.val := hab
    omega
  · rw [hv, dif_neg (by omega), if_neg hab, add_zero]
  · unfold sup
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs with hh
    · rw [hv, dif_neg (by omega), if_neg, add_zero]
      intro e; rw [e] at hh; omega
    · rfl

end GeneralLinearForms.Proofs₂.TestMeasureDualVanishing
