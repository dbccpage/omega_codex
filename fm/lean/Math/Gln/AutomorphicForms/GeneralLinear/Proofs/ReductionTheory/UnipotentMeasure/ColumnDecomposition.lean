import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.HaarMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.ColumnEntries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentUniqueRepresentatives
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation (col_apply)

section pure
variable {R : Type} [CommRing R] {n l : ℕ} (hm : MatApi R n)
include hm

theorem col_zero : (RankinSelbergDefinitions.col l (0 : Fin l → R) : GL (Fin n) R) = 1 := by
  have h := (hm.col l (0 : Fin l → R) 0).2.1
  rw [add_zero] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem col_inv (x : Fin l → R) : (RankinSelbergDefinitions.col l x : GL (Fin n) R)⁻¹ = RankinSelbergDefinitions.col l (-x) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← (hm.col l x (-x)).2.1, add_neg_cancel, col_zero hm]

theorem columnUnipotent_of_columnUnipotent_succ {g : GL (Fin n) R} (h : IsUnipotentTrivialColumns₂ (l + 1) g) : IsUnipotentTrivialColumns₂ l g := ⟨h.1, fun a b hb hab => h.2 a b (by omega) hab⟩

theorem col_eq_zero (hl : l < n) (w : Fin l → R) (h : IsUnipotentTrivialColumns₂ (l + 1) (RankinSelbergDefinitions.col l w : GL (Fin n) R)) : w = 0 := by
  funext i
  have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨l, hl⟩ := by intro e; have := congrArg Fin.val e; simp at this; omega
  have := h.2 ⟨i.val, by omega⟩ ⟨l, hl⟩ (by simp) hne
  rw [GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.col_apply, if_neg hne, zero_add, dif_pos ⟨i.2, rfl⟩] at this
  exact this

theorem conj (w : Fin l → R) {y : GL (Fin n) R} (hy : IsUnipotentTrivialColumns₂ (l + 1) y) :
    IsUnipotentTrivialColumns₂ (l + 1) (RankinSelbergDefinitions.col l w * y * (RankinSelbergDefinitions.col l w)⁻¹) := by
  have q : IsUnipotentFromRow 0 (RankinSelbergDefinitions.col l w : GL (Fin n) R)⁻¹ :=
    (hm.qs 0).2.2 _ ((hm.z0 _).1.1 (hm.col l w w).1.1)
  have := (hm.nor 0 (l + 1) _ y (Nat.zero_le _) q hy).1
  rwa [inv_inv] at this

theorem dec (w x : Fin l → R) (y : GL (Fin n) R) :
    RankinSelbergDefinitions.col l w * y * RankinSelbergDefinitions.col l x = (RankinSelbergDefinitions.col l w * y * (RankinSelbergDefinitions.col l w)⁻¹) * RankinSelbergDefinitions.col l (w + x) := by
  rw [(hm.col l w x).2.1]; group

theorem dec_uniq (hl : l < n) {Y Y' : GL (Fin n) R} {a b : Fin l → R} (hY : IsUnipotentTrivialColumns₂ (l + 1) Y) (hY' : IsUnipotentTrivialColumns₂ (l + 1) Y')
    (e : Y * RankinSelbergDefinitions.col l a = Y' * RankinSelbergDefinitions.col l b) : a = b ∧ Y = Y' := by
  have e2 : Y'⁻¹ * Y = RankinSelbergDefinitions.col l b * (RankinSelbergDefinitions.col l a)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, e, ← mul_assoc, inv_mul_cancel, one_mul]
  have hz : IsUnipotentTrivialColumns₂ (l + 1) (Y'⁻¹ * Y) := (hm.zs (l + 1)).2.1 _ _ ((hm.zs (l + 1)).2.2 _ hY') hY
  rw [e2, col_inv hm, ← (hm.col l b (-a)).2.1] at hz
  have h0 := col_eq_zero hm hl _ hz
  have hab : a = b := by rw [← sub_eq_add_neg] at h0; exact (sub_eq_zero.1 h0).symm
  subst hab
  exact ⟨rfl, mul_right_cancel e⟩

end pure

end GeneralLinearForms.Proofs₂.UnipotentUniqueRepresentatives
