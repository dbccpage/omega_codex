import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Integrability.Measurability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Iwasawa.CompactSets
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.ColumnEntries
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Preparation.EmbeddingNorms
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Factorization.MaximalCompact

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestFunctionGauge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

section mat
variable {R R' : Type} [CommRing R] [CommRing R'] {m n : ℕ}

def sp (f : R →+* R') (s : Fin m → Rˣ) (t' : Fin n → R'ˣ) : Fin n → R'ˣ :=
  fun i => if hi : i.val < m then Units.map f.toMonoidHom (s ⟨i, hi⟩) else t' i

theorem diagonalGL_val₇ (t : Fin n → Rˣ) : (dg t).val = diagonal fun i => (t i).val := rfl
theorem diagonalGL_inv_val₂ (t : Fin n → Rˣ) : ((dg t)⁻¹).val = diagonal fun i => ((t i)⁻¹).val := rfl

theorem up_comm (hmat : St_mat) (h : m ≤ n) (a : GL (Fin m) R') (t' : Fin n → R'ˣ) :
    up h a * (dg fun i => if i.val < m then 1 else t' i) = (dg fun i => if i.val < m then 1 else t' i) * up h a := by
  apply Units.ext; ext i j
  rw [Units.val_mul, Units.val_mul, diagonalGL_val₇, Matrix.mul_diagonal, Matrix.diagonal_mul, ((hmat R' n).up m h a).2.2.2.2 i j]
  by_cases e : i.val < m ∧ j.val < m
  · simp [e.1, e.2]
  · rw [dif_neg e]
    by_cases e' : i = j
    · subst e'; ring
    · simp [e']

theorem blockEmbedding_map_diagonal_mul_diagonal (hmat : St_mat) (h : m ≤ n) (f : R →+* R') (s : Fin m → Rˣ) (t' : Fin n → R'ˣ) :
    up h (GeneralLinearGroup.map f (dg s)) * (dg fun i => if i.val < m then 1 else t' i) = dg (sp f s t') := by
  apply Units.ext; ext i j
  rw [Units.val_mul, diagonalGL_val₇, diagonalGL_val₇, Matrix.mul_diagonal, GeneralLinearForms.Proofs₂.RankinSelbergFieldExtension.upperBlock_map_val_apply hmat, diagonalGL_val₇]
  by_cases e : i.val < m ∧ j.val < m
  · rw [dif_pos e]
    by_cases e' : i = j
    · subst e'; simp [sp, e.1]
    · have : (⟨i.val, e.1⟩ : Fin m) ≠ ⟨j.val, e.2⟩ := fun q => e' (Fin.ext (Fin.mk.inj_iff.1 q))
      simp [Matrix.diagonal_apply_ne _ this, Matrix.diagonal_apply_ne _ e']
  · rw [dif_neg e]
    by_cases e' : i = j
    · subst e'
      have : ¬ i.val < m := fun q => e ⟨q, q⟩
      simp [sp, this]
    · simp [e']

theorem lastRow_eq_val_pred₂ (hm : 0 < m) (g : GL (Fin m) R) : lastRow₄ g = g.val ⟨m - 1, by omega⟩ :=
  GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.last_eq_of_pos hm _

theorem lastRow_unipotent_mul_dg_mul (hm : 0 < m) (y o : GL (Fin m) R) (s : Fin m → Rˣ) (hy : Uni y) :
    lastRow₄ (y * dg s * o) = fun j => (s ⟨m - 1, by omega⟩).val * o.val ⟨m - 1, by omega⟩ j := by
  rw [lastRow_eq_val_pred₂ hm]
  ext j
  rw [Units.val_mul, Units.val_mul, diagonalGL_val₇, Matrix.mul_apply, Finset.sum_eq_single ⟨m - 1, by omega⟩]
  · rw [Matrix.mul_diagonal, hy _ _ le_rfl, if_pos rfl, one_mul]
  · intro b _ hb
    have hb' : b ≤ (⟨m - 1, by omega⟩ : Fin m) := by
      have := b.2
      exact Fin.le_def.2 (by simp; omega)
    rw [Matrix.mul_diagonal, hy _ _ hb', if_neg (Ne.symm hb)]; ring
  · simp

theorem s_last (hm : 0 < m) (y o : GL (Fin m) R) (s : Fin m → Rˣ) (hy : Uni y) :
    (s ⟨m - 1, by omega⟩).val = ∑ j, lastRow₄ (y * dg s * o) j * o.inv j ⟨m - 1, by omega⟩ := by
  rw [lastRow_unipotent_mul_dg_mul hm y o s hy]
  have : (o.val * o.inv) ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ = 1 := by rw [o.val_inv]; simp
  rw [Matrix.mul_apply] at this
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, this, mul_one]

theorem diag_val (U : GL (Fin m) R) (e : Fin m → Rˣ) (hU : Uni U) (i : Fin m) : (U * dg e).val i i = (e i).val := by
  rw [Units.val_mul, diagonalGL_val₇, Matrix.mul_diagonal, hU _ _ le_rfl, if_pos rfl, one_mul]

theorem uni_inv (hmat : St_mat) (U : GL (Fin m) R) (hU : Uni U) : Uni U⁻¹ :=
  ((hmat R m).z0 _).1.2 (((hmat R m).qs 0).2.2 U (((hmat R m).z0 _).1.1 hU))
theorem uni_mul (hmat : St_mat) (U U' : GL (Fin m) R) (hU : Uni U) (hU' : Uni U') : Uni (U * U') :=
  ((hmat R m).z0 _).1.2 (((hmat R m).qs 0).2.1 U U' (((hmat R m).z0 _).1.1 hU) (((hmat R m).z0 _).1.1 hU'))

theorem diag_inv (hmat : St_mat) (U : GL (Fin m) R) (e : Fin m → Rˣ) (hU : Uni U) (i : Fin m) :
    (U * dg e).inv i i = ((e i)⁻¹).val := by
  rw [Units.inv_eq_val_inv, _root_.mul_inv_rev, Units.val_mul, diagonalGL_inv_val₂, Matrix.diagonal_mul, uni_inv hmat U hU _ _ le_rfl,
    if_pos rfl, mul_one]

theorem uni_up (hmat : St_mat) (h : m ≤ n) (f : R →+* R') (y : GL (Fin m) R) (hy : Uni y) :
    Uni (up h (GeneralLinearGroup.map f y)) :=
  ((hmat R' n).z0 _).2.1.2 (((hmat R' n).up m h _).2.2.1 0 ((((hmat R m).map R' f).2.2.2 y).2.2.2 0 (((hmat R m).z0 _).2.1.1 hy)))
end mat

theorem prod_pad {m n : ℕ} (h : m ≤ n) (f : Fin n → ℝ) (Q : ℕ → Prop)
    [DecidablePred fun i : Fin n => Q i.val] [DecidablePred fun i : Fin m => Q i.val] (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) :
    ∏ i : Fin n with Q i.val, f i ≤ ∏ i : Fin m with Q i.val, f (Fin.castLE h i) := by
  have e : ∏ i : Fin m with Q i.val, f (Fin.castLE h i) =
      ∏ i ∈ (Finset.univ.filter fun i : Fin m => Q i.val).map (Fin.castLEEmb h), f i := by
    rw [Finset.prod_map]; rfl
  have hs : (Finset.univ.filter fun i : Fin m => Q i.val).map (Fin.castLEEmb h) ⊆ Finset.univ.filter fun i : Fin n => Q i.val := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    simpa using hj
  rw [e, ← Finset.prod_sdiff hs]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => h0 i) (Finset.prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i)

end GeneralLinearForms.Proofs₂.TestFunctionGauge
