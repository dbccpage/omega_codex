import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.ThreeLinesBanachRepresentations
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.MirabolicDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.TranslateDifferenceBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.BumpFunctionInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

variable {R : Type} [CommRing R] {l : ℕ}

theorem mt (R : Type) [CommRing R] (n : ℕ) : MatApi R n := GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main R n

def LastColumnEntries (q : GL (Fin (l + 1)) R) : Fin l → R := fun i => q.val i.castSucc (Fin.last l)
def MirabolicLeviPart (q : GL (Fin (l + 1)) R) : GL (Fin l) R :=
  if hq : IsUnipotentFromRow l q then (GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance.dec (mt R (l + 1)) q hq).choose else 1

theorem spec (q : GL (Fin (l + 1)) R) (hq : IsUnipotentFromRow l q) : q = col l (LastColumnEntries q) * up l.le_succ (MirabolicLeviPart q) ∧
    ∀ i j, (MirabolicLeviPart q).val i j = q.val i.castSucc j.castSucc := by
  obtain ⟨x, e, eh, -, ex⟩ := (GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance.dec (mt R (l + 1)) q hq).choose_spec
  have : x = LastColumnEntries q := funext ex
  rw [MirabolicLeviPart, dif_pos hq]
  exact ⟨this ▸ e, eh⟩

theorem qs_col_mul_up (y : Fin l → R) (h : GL (Fin l) R) : IsUnipotentFromRow l (col l y * up l.le_succ h : GL (Fin (l + 1)) R) :=
  ((mt R (l + 1)).qz l l.le_succ _).2 ⟨_, h, GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.columnUnipotent_col l y, rfl⟩

theorem ent (y : Fin l → R) (h : GL (Fin l) R) :
    (∀ i j : Fin l, (col l y * up l.le_succ h : GL (Fin (l + 1)) R).val i.castSucc j.castSucc = h.val i j) ∧
    ∀ i : Fin l, (col l y * up l.le_succ h : GL (Fin (l + 1)) R).val i.castSucc (Fin.last l) = y i := by
  have hne : ∀ i : Fin l, ¬ (i.val = l) := fun i => i.2.ne
  have hne' : ∀ i : Fin l, ¬ (l = i.val) := fun i => i.2.ne'
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · rw [Units.val_mul, mul_apply, Fin.sum_univ_castSucc]
    simp [GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.col_apply, GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.up_apply, hne, hne', Fin.ext_iff]
    simp [← Fin.ext_iff]
  · rw [Units.val_mul, mul_apply, Fin.sum_univ_castSucc]
    simp [GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.col_apply, GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.up_apply, hne, hne', Fin.ext_iff]

theorem uniq (y : Fin l → R) (h : GL (Fin l) R) :
    MirabolicLeviPart (col l y * up l.le_succ h : GL (Fin (l + 1)) R) = h ∧ LastColumnEntries (col l y * up l.le_succ h : GL (Fin (l + 1)) R) = y :=
  ⟨Units.ext (Matrix.ext fun i j => ((spec _ (qs_col_mul_up y h)).2 i j).trans ((ent y h).1 i j)), funext (ent y h).2⟩

theorem column_blockEmbed_mul (y y' : Fin l → R) (h h' : GL (Fin l) R) : (col l y * up l.le_succ h * (col l y' * up l.le_succ h') : GL (Fin (l + 1)) R) =
    col l (y + h.val *ᵥ y') * up l.le_succ (h * h') := by
  rw [GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.col_add, map_mul, mul_assoc, ← mul_assoc (up _ h), ((mt R (l + 1)).cj l l.le_succ h y').1]
  simp only [mul_assoc]

theorem lst_add_eq_add (y y' : Fin l → R) : lastEntry (y + y') = lastEntry y + lastEntry y' := by
  simp only [lastEntry, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp

theorem lastRow_mirabolic_mul {q : GL (Fin (l + 1)) R} (hq : IsUnipotentFromRow l q) (s : GL (Fin (l + 1)) R) : lastRow₄ (q * s) = lastRow₄ s := by
  have M := mt R (l + 1)
  rw [M.lrow, ((M.z0 q).2.2.2.2.2.1 l.succ_pos).1 hq, ← M.lrow, one_mul]

theorem mirabolic_of_unipotent {n : ℕ} (p : ℕ) {g : GL (Fin n) R} (h : Uni g) : IsUnipotentFromRow p g := fun a b _ hb => h a b hb

theorem uni_nf (u : GL (Fin (l + 1)) R) (hu : Uni u) : ∃ (y0 : Fin l → R) (u0 : GL (Fin l) R), u = col l y0 * up l.le_succ u0 ∧ Uni u0 ∧
    sup 0 u = lastEntry y0 + sup 0 u0 ∧ ∀ y, lastEntry (u0.val *ᵥ y) = lastEntry y := by
  have M := mt R (l + 1)
  obtain ⟨e, eh⟩ := spec u (mirabolic_of_unipotent l hu)
  have u0 : Uni (MirabolicLeviPart u) := fun a b hab => by
    rw [eh, hu _ _ (Fin.castSucc_le_castSucc_iff.2 hab)]; simp
  refine ⟨LastColumnEntries u, MirabolicLeviPart u, e, u0, ?_, fun y => ?_⟩
  · conv_lhs => rw [e]
    rw [M.sup 0 _ _ (GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.columnUnipotent_col l _).1 ((M.up l _ _).2.2.1 0 (((mt R l).z0 _).2.1.1 u0)).1, (M.col l (LastColumnEntries u) 0).2.2,
      (M.up l _ _).2.2.2.1]
    rcases Nat.eq_zero_or_pos l with rfl | h
    · simp [lastEntry]
    · simp [h]
  · rw [(M.cj l l.le_succ (MirabolicLeviPart u) y).2]
    have : lastRow₄ (MirabolicLeviPart u) = lastRow₄ 1 := by
      rcases Nat.eq_zero_or_pos l with rfl | h
      · exact funext fun a => a.elim0
      · exact (((mt R l).z0 _).2.2.2.2.2.1 h).1 (mirabolic_of_unipotent _ u0)
    rw [this, ← (M.cj l l.le_succ 1 y).2]; simp

def sg (x : Fin (l + 1) → R) : Matrix (Fin (l + 1)) (Fin (l + 1)) R := 1 + vecMulVec (lastRow₄ 1) (x - lastRow₄ 1)
def RowSectionUnit (x : Fin (l + 1) → R) : GL (Fin (l + 1)) R := if hu : IsUnit (sg x) then hu.unit else 1
def LastRowNormalForm (g : GL (Fin (l + 1)) R) : GL (Fin (l + 1)) R := g * (RowSectionUnit (lastRow₄ g))⁻¹

theorem e1 : (lastRow₄ 1 : Fin (l + 1) → R) = Pi.single (.last l) 1 :=
  (GeneralLinearForms.Proofs₂.NearIdentityTestVectors.lst_eq_apply_last₂ _).trans (by ext1 i; simp [Matrix.one_apply, Pi.single_apply, eq_comm])
theorem val_Sx_eq_sg_of_isUnit {x : Fin (l + 1) → R} (hu : IsUnit (sg x)) : (RowSectionUnit x).val = sg x := by rw [RowSectionUnit, dif_pos hu]; rfl
theorem sg_lrow_one : sg (lastRow₄ 1 : Fin (l + 1) → R) = 1 := by simp [sg]
theorem Sx_lrow_one : RowSectionUnit (lastRow₄ 1 : Fin (l + 1) → R) = 1 := Units.ext (by rw [val_Sx_eq_sg_of_isUnit (by rw [sg_lrow_one]; exact isUnit_one), sg_lrow_one]; rfl)
theorem lrow_Sx_of_isUnit {x : Fin (l + 1) → R} (hu : IsUnit (sg x)) : lastRow₄ (RowSectionUnit x) = x := by
  rw [← one_mul (RowSectionUnit x), (mt R (l + 1)).lrow, val_Sx_eq_sg_of_isUnit hu]
  simp [sg, vecMul_add, vecMul_vecMulVec, e1]

theorem nf (g : GL (Fin (l + 1)) R) (hu : IsUnit (sg (lastRow₄ g))) : IsUnipotentFromRow l (LastRowNormalForm g) ∧ ∃ (y : Fin l → R) (h : GL (Fin l) R), g = RankinSelbergDefinitions.col l y * up l.le_succ h * RowSectionUnit (lastRow₄ g) := by
  have M := mt R (l + 1)
  have hq : IsUnipotentFromRow l (LastRowNormalForm g) := ((M.z0 _).2.2.2.2.2.1 l.succ_pos).2 (by
    have ls : lastRow₄ 1 ᵥ* (RowSectionUnit (lastRow₄ g)).val = lastRow₄ g := by rw [← M.lrow, one_mul, lrow_Sx_of_isUnit hu]
    rw [LastRowNormalForm, M.lrow]
    calc _ = (lastRow₄ 1 ᵥ* (RowSectionUnit (lastRow₄ g)).val) ᵥ* ((RowSectionUnit (lastRow₄ g))⁻¹).val := by rw [ls]
      _ = _ := by rw [vecMul_vecMul, Units.mul_inv, vecMul_one])
  exact ⟨hq, _, _, by rw [← (spec _ hq).1, LastRowNormalForm, inv_mul_cancel_right]⟩

theorem lrow_and_Fq_col_mul_up_mul_Sx (y : Fin l → R) (h : GL (Fin l) R) {x : Fin (l + 1) → R} (hu : IsUnit (sg x)) :
    lastRow₄ (col l y * up l.le_succ h * RowSectionUnit x) = x ∧ LastRowNormalForm (col l y * up l.le_succ h * RowSectionUnit x) = col l y * up l.le_succ h := by
  have a : lastRow₄ (col l y * up l.le_succ h * RowSectionUnit x) = x := (lastRow_mirabolic_mul (qs_col_mul_up y h) _).trans (lrow_Sx_of_isUnit hu)
  exact ⟨a, by rw [LastRowNormalForm, a, mul_inv_cancel_right]⟩

end GeneralLinearForms.Proofs₂.BumpFunctionInduction
