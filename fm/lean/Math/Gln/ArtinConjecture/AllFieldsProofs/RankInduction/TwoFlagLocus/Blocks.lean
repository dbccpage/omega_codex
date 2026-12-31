import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.Summand
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.TwoFlags
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SmoothAdjoinEquations
open ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal Matrix

variable {k : ℕ} {R R' : Type} [CommRing R] [CommRing R']

abbrev lo (i : Fin (k + 1)) : Fin (k + k + 1 + 1) := sh 0 i
abbrev hi (i : Fin (k + 1)) : Fin (k + k + 1 + 1) := sh (k + 1) i

theorem lo_val (i : Fin (k + 1)) : (lo i).1 = i.1 := (Summands₂.sh_val (by omega) i).trans (zero_add _)
theorem hi_val (i : Fin (k + 1)) : (hi i).1 = k + 1 + i.1 := Summands₂.sh_val (by omega) i
theorem lo_or_hi (a : Fin (k + k + 1 + 1)) : (∃ i, lo i = a) ∨ ∃ i, hi i = a := by
  by_cases h : a.1 ≤ k
  · exact .inl ⟨⟨a, by omega⟩, Fin.ext (lo_val _)⟩
  · exact .inr ⟨⟨a - (k + 1), by omega⟩, Fin.ext ((hi_val _).trans (by simp only; omega))⟩

abbrev bl (M : Mat (k + k + 1) R) (a b : Fin (k + 1) → Fin (k + k + 1 + 1)) : Mat k R := M.submatrix a b

theorem block_mul_eq_add (M N : Mat (k + k + 1) R) (a b : Fin (k + 1) → Fin (k + k + 1 + 1)) :
    bl (M * N) a b = bl M a lo * bl N lo b + bl M a hi * bl N hi b := by
  ext i j
  simp only [submatrix_apply, Matrix.mul_apply, Matrix.add_apply]
  exact Summands₂.sum_sh (k := k) (k' := k) rfl _

def qm (ε : R) (M : Mat (k + k + 1) R) : Mat k R :=
  bl M hi lo + ε • (bl M hi hi - bl M lo lo) - (ε * ε) • bl M lo hi

theorem turnedBlockEquation_mul (ε : R) (M N : Mat (k + k + 1) R) :
    qm ε (M * N) = qm ε M * (bl N lo lo + ε • bl N lo hi) + (bl M hi hi - ε • bl M lo hi) * qm ε N := by
  simp only [qm, block_mul_eq_add, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, mul_smul]
  abel

theorem map_turnedBlockEquation (f : R →+* R') (ε : R) (M : Mat (k + k + 1) R) : (qm ε M).map f = qm (f ε) (M.map f) := by
  ext i j; simp [qm]

def fl (up : Bool) {n : ℕ} (y : Mat n R) : Mat n R := if up then y else yᵀ

theorem map_fl (f : R →+* R') (up : Bool) {n : ℕ} (y : Mat n R) : (fl up y).map f = fl up (y.map f) := by
  cases up <;> rfl

theorem toMat_fl_omul_eq_ite (up : Bool) {n : ℕ} (t : Fin n → R) (x y : Mat n R) :
    toMat t (fl up (triangularAlgebraMul t x y)) = if up then toMat t (fl up x) * toMat t (fl up y) else toMat t (fl up y) * toMat t (fl up x) := by
  cases up <;> simp [fl, orderMul_transpose, toMat_orderMul]

end ArtinAllFieldsProofs.SmoothAdjoinEquations
