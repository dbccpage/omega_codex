import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.IwasawaIntegrationMatrices

open Matrix MeasureTheory Topology
noncomputable section
namespace GeneralLinearForms.GodementJacquet.ParabolicIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section alg
variable {R : Type} [CommRing R] {i l : ℕ}

theorem bm_mul_bm (a a' : Fin i → Fin i → R) (y y' : Fin i → Fin l → R) (d d' : Fin l → Fin l → R) :
    bm a y d * bm a' y' d' = bm (of.symm (of a * of a')) (of.symm (of a * of y' + of y * of d'))
      (of.symm (of d * of d')) := by
  simp only [bm, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem bm_apply_castAdd_castAdd (a : Fin i → Fin i → R) y (d : Fin l → Fin l → R) (r c : Fin i) :
    bm a y d (Fin.castAdd l r) (Fin.castAdd l c) = a r c := by simp [bm]
theorem bm_castAdd_natAdd (a : Fin i → Fin i → R) y (d : Fin l → Fin l → R) (r : Fin i) (c : Fin l) :
    bm a y d (Fin.castAdd l r) (Fin.natAdd i c) = y r c := by simp [bm]
theorem bm_natAdd_castAdd (a : Fin i → Fin i → R) y (d : Fin l → Fin l → R) (r : Fin l) (c : Fin i) :
    bm a y d (Fin.natAdd i r) (Fin.castAdd l c) = 0 := by simp [bm]
theorem bm_natAdd_natAdd (a : Fin i → Fin i → R) y (d : Fin l → Fin l → R) (r c : Fin l) :
    bm a y d (Fin.natAdd i r) (Fin.natAdd i c) = d r c := by simp [bm]

def bA (M : Matrix (Fin (i + l)) (Fin (i + l)) R) : Fin i → Fin i → R :=
  fun r c => M (Fin.castAdd l r) (Fin.castAdd l c)
def bY (M : Matrix (Fin (i + l)) (Fin (i + l)) R) : Fin i → Fin l → R :=
  fun r c => M (Fin.castAdd l r) (Fin.natAdd i c)
def bD (M : Matrix (Fin (i + l)) (Fin (i + l)) R) : Fin l → Fin l → R :=
  fun r c => M (Fin.natAdd i r) (Fin.natAdd i c)

def βb (i n : ℕ) (r : Fin n) : ℕ := if r.val < i then 0 else 1

theorem blockTriangular_bm₂ (a : Fin i → Fin i → R) y (d : Fin l → Fin l → R) :
    BlockTriangular (bm a y d) (βb i (i + l)) := by
  intro r c h
  by_cases hc : c.val < i <;> by_cases hr : r.val < i <;> simp [βb, hc, hr] at h
  obtain ⟨r', rfl⟩ : ∃ r' : Fin l, r = Fin.natAdd i r' :=
    ⟨⟨r.val - i, by omega⟩, Fin.ext (by simp; omega)⟩
  obtain ⟨c', rfl⟩ : ∃ c' : Fin i, c = Fin.castAdd l c' := ⟨⟨c.val, hc⟩, Fin.ext rfl⟩
  exact bm_natAdd_castAdd a y d r' c'

theorem eq_bm_of_blockTriangular (M : Matrix (Fin (i + l)) (Fin (i + l)) R) (hM : BlockTriangular M (βb i (i + l))) :
    M = bm (bA M) (bY M) (bD M) := by
  ext r c
  induction r using Fin.addCases <;> induction c using Fin.addCases
  · rw [bm_apply_castAdd_castAdd]; rfl
  · rw [bm_castAdd_natAdd]; rfl
  · rw [bm_natAdd_castAdd]; exact hM (by simp [βb])
  · rw [bm_natAdd_natAdd]; rfl

theorem bA_bm_eq (a : Fin i → Fin i → R) y (d : Fin l → Fin l → R) : bA (bm a y d) = a := by
  funext r c; exact bm_apply_castAdd_castAdd a y d r c
theorem upperRightBlock_blockMatrix (a : Fin i → Fin i → R) y (d : Fin l → Fin l → R) : bY (bm a y d) = y := by
  funext r c; exact bm_castAdd_natAdd a y d r c
theorem lowerRightBlock_blockMatrix (a : Fin i → Fin i → R) y (d : Fin l → Fin l → R) : bD (bm a y d) = d := by
  funext r c; exact bm_natAdd_natAdd a y d r c

theorem blockTriangular_block_of_id {n : ℕ} {M : Matrix (Fin n) (Fin n) R} (hM : BlockTriangular M id) :
    BlockTriangular M (βb i n) := by
  intro r c h
  apply hM
  by_cases hc : c.val < i <;> by_cases hr : r.val < i <;> simp [βb, hc, hr] at h
  show c < r
  rw [Fin.lt_def]; omega

end alg

section grp
variable (K : Type) [Field K]

def BlockParabolicSubgroup₂ (i n : ℕ) : Subgroup (GL (Fin n) K) where
  carrier := {g | BlockTriangular g.val (βb i n)}
  one_mem' := by simp [blockTriangular_one]
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_ofPred_eq, Units.val_mul] at *
    exact hg.mul hh
  inv_mem' := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at *
    let _ := g.invertible
    rw [coe_units_inv]
    exact blockTriangular_inv_of_blockTriangular hg

variable {K}

theorem mem_blockParabolicSubgroup_iff {i n : ℕ} {g : GL (Fin n) K} : g ∈ BlockParabolicSubgroup₂ K i n ↔ BlockTriangular g.val (βb i n) := Iff.rfl

theorem uni_mul_dg_mem_blockParabolicSubgroup {i n : ℕ} (y : GL (Fin n) K) (t : Fin n → Kˣ) (hy : Uni y) : y * dg t ∈ BlockParabolicSubgroup₂ K i n := by
  rw [mem_blockParabolicSubgroup_iff]
  apply blockTriangular_block_of_id
  rw [Units.val_mul]
  apply BlockTriangular.mul
  · intro r c h
    have := hy r c (le_of_lt h)
    have hne : r ≠ c := fun e => by subst e; exact lt_irrefl _ h
    rw [this, if_neg hne]
  · exact blockTriangular_diagonal _

end grp

end GeneralLinearForms.GodementJacquet.ParabolicIntegrationFormula
