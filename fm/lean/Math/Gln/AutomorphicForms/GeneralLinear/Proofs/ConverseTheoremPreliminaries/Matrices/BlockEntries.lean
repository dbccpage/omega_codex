import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.WhittakerSumBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.Convergence
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.ColumnEntries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanIwasawaBlocks
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem lastRow_eq_val_last₂ {R : Type} [CommRing R] {m : ℕ} (g : GL (Fin (m + 1)) R) : lastRow₄ g = g.val (Fin.last m) := by
  simp only [lastRow₄, lastEntry]
  rw [Finset.sum_eq_single (Fin.last m)]
  · simp
  · intro b _ hb
    have : b.val ≠ m := fun e => hb (Fin.ext (by rw [Fin.val_last]; exact e))
    simp [this]
  · simp

theorem norm_le_ent {k : Type} [Field k] [NumberField k] {n : ℕ} (A : Matrix (Fin n) (Fin n) (EE k)) {c : ℝ} (c0 : 0 ≤ c)
    (h : ∀ a b, ‖A a b‖ ≤ c) : ‖A‖ ≤ n * c := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ∀ i, ∑ j, ‖A i j‖₊ ≤ ∑ _j : Fin n, c.toNNReal := fun i =>
    Finset.sum_le_sum fun j _ => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ c0]; exact h i j
  have h2 := Finset.sup_le (s := Finset.univ) (f := fun i => ∑ j, ‖A i j‖₊) fun i _ => h1 i
  have h3 := NNReal.coe_le_coe.2 h2
  simpa [Real.coe_toNNReal _ c0] using h3

theorem blk_val {R : Type} [CommRing R] {m : ℕ} (u : GL (Fin (m + 1)) R) (hh : GL (Fin m) R) (hu : IsUnipotentTrivialColumns₂ m u)
    (i j : Fin m) : (u * up m.le_succ hh).val i.castSucc j.castSucc = hh.val i j := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i.castSucc]
  · rw [hu.1 _ _ le_rfl, if_pos rfl, one_mul, GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.up_apply, dif_pos ⟨i.isLt, j.isLt⟩]; rfl
  · intro c _ hc
    by_cases hcm : c.val < m
    · rw [hu.2 _ _ hcm (Ne.symm hc), zero_mul]
    · rw [GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.up_apply, dif_neg (fun e => hcm e.1), if_neg, mul_zero]
      intro e; apply hcm; rw [e]; exact j.isLt
  · simp

theorem blk_inv {R : Type} [CommRing R] {m : ℕ} (M : MatApi R (m + 1)) (u : GL (Fin (m + 1)) R) (hh : GL (Fin m) R)
    (hu : IsUnipotentTrivialColumns₂ m u) (i j : Fin m) : (u * up m.le_succ hh).inv i.castSucc j.castSucc = hh.inv i j := by
  have hu' : IsUnipotentTrivialColumns₂ m u⁻¹ := (M.zs m).2.2 u hu
  show ((u * up m.le_succ hh)⁻¹).val _ _ = _
  rw [_root_.mul_inv_rev, ← map_inv, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single j.castSucc]
  · rw [hu'.1 _ _ le_rfl, if_pos rfl, mul_one, GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.up_apply, dif_pos ⟨i.isLt, j.isLt⟩]; rfl
  · intro c _ hc
    rw [hu'.2 _ _ j.isLt hc, mul_zero]
  · simp

end GeneralLinearForms.Proofs₂.ArchimedeanIwasawaBlocks
