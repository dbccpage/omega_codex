import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.HeckeTranslateVanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.ColumnEntries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CutoffFinitePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation

variable {R : Type} [CommRing R] {m : ℕ}

theorem up_cc (g : GL (Fin m) R) (i j : Fin m) : (up m.le_succ g).val i.castSucc j.castSucc = g.val i j := by
  simp [up, inc, Matrix.mul_apply, Matrix.one_apply, Matrix.sub_apply, Fin.val_inj]
theorem up_cl (g : GL (Fin m) R) (i : Fin m) : (up m.le_succ g).val i.castSucc (Fin.last m) = 0 := by
  have : ∀ k : Fin m, m ≠ k.val := fun k => k.2.ne'
  have h2 : i.val ≠ m := i.2.ne
  simp [up, inc, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff, this, h2]
theorem up_lc (g : GL (Fin m) R) (j : Fin m) : (up m.le_succ g).val (Fin.last m) j.castSucc = 0 := by
  have : ∀ k : Fin m, m ≠ k.val := fun k => k.2.ne'
  simp [up, inc, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff, this]
theorem blockEmbed_last_last (g : GL (Fin m) R) : (up m.le_succ g).val (Fin.last m) (Fin.last m) = 1 := by
  have : ∀ k : Fin m, m ≠ k.val := fun k => k.2.ne'
  simp [up, inc, Matrix.mul_apply, Matrix.one_apply, this]

theorem col_cc (x : Fin m → R) (i j : Fin m) : (RankinSelbergDefinitions.col m x : GL (Fin (m + 1)) R).val i.castSucc j.castSucc = if i = j then 1 else 0 := by
  rw [GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.col_apply, dif_neg (fun h => j.2.ne h.2), add_zero]; simp [Fin.ext_iff]
theorem col_cl (x : Fin m → R) (i : Fin m) : (RankinSelbergDefinitions.col m x : GL (Fin (m + 1)) R).val i.castSucc (Fin.last m) = x i := by
  rw [GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.col_apply, dif_pos ⟨i.2, rfl⟩, if_neg (Fin.castSucc_lt_last i).ne, zero_add]; rfl
theorem col_lc (x : Fin m → R) (j : Fin m) : (RankinSelbergDefinitions.col m x : GL (Fin (m + 1)) R).val (Fin.last m) j.castSucc = 0 := by
  rw [GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.col_apply, dif_neg (fun h => j.2.ne h.2), if_neg (Fin.castSucc_lt_last j).ne', add_zero]

theorem col_mul_blockEmbed_castSucc (x : Fin m → R) (a : GL (Fin m) R) (i j : Fin m) : ((RankinSelbergDefinitions.col m x : GL (Fin (m + 1)) R) * up m.le_succ a).val i.castSucc j.castSucc = a.val i j := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, up_lc, mul_zero, add_zero]
  simp only [col_cc, up_cc]; simp
theorem col_mul_up_apply_castSucc_last (x : Fin m → R) (a : GL (Fin m) R) (i : Fin m) : ((RankinSelbergDefinitions.col m x : GL (Fin (m + 1)) R) * up m.le_succ a).val i.castSucc (Fin.last m) = x i := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, blockEmbed_last_last, mul_one, col_cl]
  simp only [up_cl]; simp
theorem blockEmbed_mul_col_castSucc (x : Fin m → R) (a : GL (Fin m) R) (i j : Fin m) : (up m.le_succ a * (RankinSelbergDefinitions.col m x : GL (Fin (m + 1)) R)).val i.castSucc j.castSucc = a.val i j := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, col_lc, mul_zero, add_zero]
  simp only [col_cc, up_cc]; simp

theorem col_mul_up_inj {x x' : Fin m → R} {a a' : GL (Fin m) R} (h : (RankinSelbergDefinitions.col m x : GL (Fin (m + 1)) R) * up m.le_succ a = RankinSelbergDefinitions.col m x' * up m.le_succ a') : x = x' ∧ a = a' :=
  ⟨funext fun i => by rw [← col_mul_up_apply_castSucc_last x a i, h, col_mul_up_apply_castSucc_last], Units.ext (Matrix.ext fun i j => by rw [← col_mul_blockEmbed_castSucc x a i j, h, col_mul_blockEmbed_castSucc])⟩

theorem dec (hM : MatApi R (m + 1)) {g : GL (Fin (m + 1)) R} (hg : IsUnipotentFromRow m g) : ∃ x a, g = RankinSelbergDefinitions.col m x * up m.le_succ a := by
  obtain ⟨y, a, hy, rfl⟩ := (hM.qz m m.le_succ g).1 hg
  obtain ⟨x, y', hy', rfl⟩ := hM.zc m y hy
  rw [((hM.z0 y').2.2.2.1).1 hy', one_mul]
  exact ⟨x, a, rfl⟩

theorem dec_uni (hM : MatApi R (m + 1)) {g : GL (Fin (m + 1)) R} (hg : Uni g) : ∃ x a, Uni a ∧ g = RankinSelbergDefinitions.col m x * up m.le_succ a := by
  obtain ⟨x, a, rfl⟩ := dec hM (g := g) fun a b _ hab => hg a b hab
  refine ⟨x, a, fun i j hij => ?_, rfl⟩
  have := hg i.castSucc j.castSucc (by simpa using hij)
  rw [col_mul_blockEmbed_castSucc] at this
  rw [this]; simp [Fin.ext_iff]

theorem col_zero₂ : (RankinSelbergDefinitions.col m (0 : Fin m → R) : GL (Fin (m + 1)) R) = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.col_apply]; simp [Matrix.one_apply]

theorem eq_of_col_mul_blockEmbed_eq_one {x : Fin m → R} {a : GL (Fin m) R} (h : (RankinSelbergDefinitions.col m x : GL (Fin (m + 1)) R) * up m.le_succ a = 1) : x = 0 ∧ a = 1 :=
  col_mul_up_inj (x' := 0) (a' := 1) (by rw [h, col_zero₂, map_one, one_mul])

end GeneralLinearForms.Proofs₂.CutoffFinitePlaces
