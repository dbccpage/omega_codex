import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AutomorphicGluing
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.UnitEntryDecomposition

open Matrix RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.GluingDensity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.EigenvectorFromZeros

variable {R : Type} [CommRing R] {m : ℕ}

theorem row_apply (x : Fin m → R) (a b : Fin (m + 1)) : (row x).val a b =
    (if a = b then 1 else 0) + if h : b.val < m ∧ a.val = m then x ⟨b, h.1⟩ else 0 := by
  rw [GeneralLinearForms.Proofs₂.UnitEntryDecomposition.row_val, transpose_apply, GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.col_apply]
  simp only [eq_comm]

theorem row_map {R' : Type} [CommRing R'] (f : R →+* R') (x : Fin m → R) :
    GeneralLinearGroup.map f (row x) = row (f ∘ x) := by
  apply Units.ext
  ext a b
  show f ((row x).val a b) = _
  rw [row_apply, row_apply, map_add]
  congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp

theorem cont_row [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (row : (Fin m → R) → GL (Fin (m + 1)) R) := by
  have h1 : Continuous fun x : Fin m → R => (row x).val := by
    refine continuous_matrix fun a b => ?_
    simp only [row_apply]
    refine continuous_const.add ?_
    by_cases h : b.val < m ∧ a.val = m
    · simp only [dif_pos h]; exact continuous_apply _
    · simp only [dif_neg h]; exact continuous_const
  rw [Units.continuous_iff]
  refine ⟨h1, ?_⟩
  have : (fun x : Fin m → R => ((row x)⁻¹).val) = fun x => (row (-x)).val := by
    funext x; rw [GeneralLinearForms.Proofs₂.UnitEntryDecomposition.row_inv]
  show Continuous fun x : Fin m → R => ((row x)⁻¹).val
  rw [this]
  exact h1.comp continuous_neg

theorem row_bd (N : R → ℝ) (h0 : N 0 = 0) (h1 : N 1 ≤ 1) (c : ℝ) (c0 : 0 ≤ c) (c1 : c ≤ 1) (x : Fin m → R)
    (hx : ∀ j, N (x j) ≤ c) (a b : Fin (m + 1)) :
    N ((row x).val a b) ≤ 1 ∧ N (((row x).val - 1) a b) ≤ c := by
  rw [Matrix.sub_apply, one_apply, row_apply]
  by_cases h : b.val < m ∧ a.val = m
  · have hab : a ≠ b := by
      intro e; rw [e] at h; omega
    simp only [dif_pos h, if_neg hab, zero_add, sub_zero]
    exact ⟨(hx _).trans c1, hx _⟩
  · simp only [dif_neg h, add_zero, sub_self, h0]
    refine ⟨?_, c0⟩
    split_ifs
    · exact h1
    · rw [h0]; exact zero_le_one

end GeneralLinearForms.Proofs₂.GluingDensity
