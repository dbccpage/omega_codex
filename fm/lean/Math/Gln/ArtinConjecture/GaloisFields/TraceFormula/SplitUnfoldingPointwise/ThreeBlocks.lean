import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.PointwiseUnfolding
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnfolding
open ArtinGalois.EllipticWhittakerLocal

section blocks
variable {K : Type} [Field K] {n r : ℕ}

def e3 (n r : ℕ) (h : 2 * r ≤ n) : Fin n ≃ (Fin r ⊕ Fin (n - 2 * r)) ⊕ Fin r where
  toFun i := if h1 : i.val < r then .inl (.inl ⟨i.val, h1⟩) else if h2 : i.val < n - r then .inl (.inr ⟨i.val - r, by omega⟩)
    else .inr ⟨i.val - (n - r), by omega⟩
  invFun p := match p with
    | .inl (.inl a) => ⟨a.val, by omega⟩
    | .inl (.inr b) => ⟨b.val + r, by omega⟩
    | .inr c => ⟨c.val + (n - r), by omega⟩
  left_inv i := by
    by_cases h1 : i.val < r
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : i.val < n - r
      · simp only [h1, h2, ↓reduceDIte]; ext; simp only; omega
      · simp only [h1, h2, ↓reduceDIte]; ext; simp only; omega
  right_inv p := by
    rcases p with (a | b) | c
    · simp [a.isLt]
    · have : ¬ b.val + r < r := by omega
      have h2 : b.val + r < n - r := by omega
      simp [this, h2]
    · have : ¬ c.val + (n - r) < r := by omega
      have h2 : ¬ c.val + (n - r) < n - r := by omega
      simp [this, h2]

def lowerRightBlockEmbed (n : ℕ) {r : ℕ} (a : Matrix (Fin r) (Fin r) K) : Matrix (Fin n) (Fin n) K := Matrix.of fun i j =>
  if h : n - r ≤ i.val ∧ n - r ≤ j.val then a ⟨i.val - (n - r), by omega⟩ ⟨j.val - (n - r), by omega⟩
  else if i = j then 1 else 0

def upperLeftBlockEmbed₂ (n : ℕ) {r : ℕ} (a : Matrix (Fin r) (Fin r) K) : Matrix (Fin n) (Fin n) K := Matrix.of fun i j =>
  if h : i.val < r ∧ j.val < r then a ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0

def upperRightBlockUnipotent (n : ℕ) {r : ℕ} (X : Matrix (Fin r) (Fin r) K) : Matrix (Fin n) (Fin n) K := Matrix.of fun i j =>
  if i = j then 1 else if h : i.val < r ∧ n - r ≤ j.val then X ⟨i, h.1⟩ ⟨j.val - (n - r), by omega⟩ else 0

theorem upperLeftBlockEmbed_eq_upperLeftBlockEmbed2 {x : LocalCorrespondence.LF} (n : ℕ) {r : ℕ} (a : Matrix (Fin r) (Fin r) x.K) : upperLeftBlockEmbed n a = upperLeftBlockEmbed₂ n a := rfl

theorem upperLeftBlockEmbed2_eq_submatrix_fromBlocks (h : 2 * r ≤ n) (a : Matrix (Fin r) (Fin r) K) :
    upperLeftBlockEmbed₂ n a = (fromBlocks (fromBlocks a 0 0 1) 0 0 1).submatrix (e3 n r h) (e3 n r h) := by
  ext i j
  simp only [submatrix_apply, upperLeftBlockEmbed₂, of_apply, e3, Equiv.coe_fn_mk]
  split_ifs <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.one_apply, Matrix.zero_apply, Fin.ext_iff] <;> (try split_ifs) <;> first | rfl | omega | (exfalso; omega)

theorem lowerRightBlockEmbed_eq_submatrix_fromBlocks (h : 2 * r ≤ n) (a : Matrix (Fin r) (Fin r) K) :
    lowerRightBlockEmbed n a = (fromBlocks 1 0 0 a).submatrix (e3 n r h) (e3 n r h) := by
  ext i j
  simp only [submatrix_apply, lowerRightBlockEmbed, of_apply, e3, Equiv.coe_fn_mk]
  split_ifs <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.one_apply, Matrix.zero_apply, Fin.ext_iff] <;> (try split_ifs) <;> first | rfl | omega | (exfalso; omega) | (simp_all [Fin.ext_iff]; done) | (simp_all [Fin.ext_iff]; omega)

def zeroPaddedColumnBlock {m : ℕ} (X : Matrix (Fin r) (Fin r) K) : Matrix (Fin r ⊕ Fin m) (Fin r) K :=
  Matrix.of fun p c => Sum.elim (fun i => X i c) (fun _ => 0) p
def zeroPaddedRowBlock {m : ℕ} (X : Matrix (Fin r) (Fin r) K) : Matrix (Fin r) (Fin r ⊕ Fin m) K :=
  Matrix.of fun c p => Sum.elim (fun j => X c j) (fun _ => 0) p

theorem upperRightBlockUnipotent_eq_submatrix_fromBlocks (h : 2 * r < n) (X : Matrix (Fin r) (Fin r) K) :
    upperRightBlockUnipotent n X = (fromBlocks 1 (zeroPaddedColumnBlock X) 0 1).submatrix (e3 n r h.le) (e3 n r h.le) := by
  ext i j
  simp only [submatrix_apply, upperRightBlockUnipotent, of_apply, e3, Equiv.coe_fn_mk]
  split_ifs <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.one_apply, Matrix.zero_apply, zeroPaddedColumnBlock, of_apply, Sum.elim_inl, Sum.elim_inr] <;> (try split_ifs) <;>
    first | rfl | omega | (exfalso; omega) | (simp_all [Fin.ext_iff]; done) | (simp_all [Fin.ext_iff]; omega)

theorem s0_rep (h : 2 * r < n) :
    (blockSwapMatrix n r : Matrix (Fin n) (Fin n) K) =
      (fromBlocks (fromBlocks 0 0 0 1) (zeroPaddedColumnBlock 1) (zeroPaddedRowBlock 1) 0).submatrix (e3 n r h.le) (e3 n r h.le) := by
  ext i j
  simp only [submatrix_apply, blockSwapMatrix, of_apply, e3, Equiv.coe_fn_mk]
  split_ifs <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.one_apply, Matrix.zero_apply, zeroPaddedColumnBlock, zeroPaddedRowBlock, of_apply, Sum.elim_inl, Sum.elim_inr] <;> (try split_ifs) <;>
    first | rfl | omega | (exfalso; omega) | (simp_all [Fin.ext_iff]; done) | (simp_all [Fin.ext_iff]; omega)

theorem fromBlocks_mul_zeroPaddedColumnBlock {m : ℕ} (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin m) (Fin m) K) (X : Matrix (Fin r) (Fin r) K) :
    fromBlocks A 0 0 B * zeroPaddedColumnBlock (m := m) X = zeroPaddedColumnBlock (A * X) := by
  ext p c; rcases p with i | i <;> simp [Matrix.mul_apply, zeroPaddedColumnBlock, Fintype.sum_sum_type]

theorem zeroPaddedColumnBlock_mul {m : ℕ} (X Y : Matrix (Fin r) (Fin r) K) : zeroPaddedColumnBlock (m := m) X * Y = zeroPaddedColumnBlock (X * Y) := by
  ext p c; rcases p with i | i <;> simp [Matrix.mul_apply, zeroPaddedColumnBlock]

theorem zeroPaddedColumnBlock_add {m : ℕ} (X Y : Matrix (Fin r) (Fin r) K) : zeroPaddedColumnBlock (m := m) X + zeroPaddedColumnBlock Y = zeroPaddedColumnBlock (X + Y) := by
  ext p c; rcases p with i | i <;> simp [zeroPaddedColumnBlock]

theorem zeroPaddedRowBlock_mul_fromBlocks {m : ℕ} (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin m) (Fin m) K) (X : Matrix (Fin r) (Fin r) K) :
    zeroPaddedRowBlock (m := m) X * fromBlocks A 0 0 B = zeroPaddedRowBlock (X * A) := by
  ext c p; rcases p with i | i <;> simp [Matrix.mul_apply, zeroPaddedRowBlock, Fintype.sum_sum_type]

theorem mul_zeroPaddedRowBlock {m : ℕ} (X Y : Matrix (Fin r) (Fin r) K) : Y * zeroPaddedRowBlock (m := m) X = zeroPaddedRowBlock (Y * X) := by
  ext c p; rcases p with i | i <;> simp [Matrix.mul_apply, zeroPaddedRowBlock]

theorem upperLeftBlockEmbed2_mul (h : 2 * r ≤ n) (a b : Matrix (Fin r) (Fin r) K) : upperLeftBlockEmbed₂ n (a * b) = upperLeftBlockEmbed₂ n a * upperLeftBlockEmbed₂ n b := by
  rw [upperLeftBlockEmbed2_eq_submatrix_fromBlocks h, upperLeftBlockEmbed2_eq_submatrix_fromBlocks h, upperLeftBlockEmbed2_eq_submatrix_fromBlocks h, submatrix_mul_equiv]
  congr 1; simp [fromBlocks_multiply]

theorem upperLeftBlockEmbed2_mul_lowerRightBlockEmbed_comm (h : 2 * r ≤ n) (a b : Matrix (Fin r) (Fin r) K) : upperLeftBlockEmbed₂ n a * lowerRightBlockEmbed n b = lowerRightBlockEmbed n b * upperLeftBlockEmbed₂ n a := by
  rw [upperLeftBlockEmbed2_eq_submatrix_fromBlocks h, lowerRightBlockEmbed_eq_submatrix_fromBlocks h, submatrix_mul_equiv, submatrix_mul_equiv]
  congr 1; simp [fromBlocks_multiply]

theorem blockSwapMatrix_mul_upperLeftBlockEmbed2 (h : 2 * r < n) (a : Matrix (Fin r) (Fin r) K) : blockSwapMatrix n r * upperLeftBlockEmbed₂ n a = lowerRightBlockEmbed n a * blockSwapMatrix n r := by
  rw [s0_rep h, upperLeftBlockEmbed2_eq_submatrix_fromBlocks h.le, lowerRightBlockEmbed_eq_submatrix_fromBlocks h.le, submatrix_mul_equiv, submatrix_mul_equiv]
  congr 1; simp [fromBlocks_multiply, fromBlocks_mul_zeroPaddedColumnBlock, zeroPaddedColumnBlock_mul, zeroPaddedRowBlock_mul_fromBlocks, mul_zeroPaddedRowBlock]

theorem blockSwapMatrix_mul_lowerRightBlockEmbed (h : 2 * r < n) (a : Matrix (Fin r) (Fin r) K) : blockSwapMatrix n r * lowerRightBlockEmbed n a = upperLeftBlockEmbed₂ n a * blockSwapMatrix n r := by
  rw [s0_rep h, upperLeftBlockEmbed2_eq_submatrix_fromBlocks h.le, lowerRightBlockEmbed_eq_submatrix_fromBlocks h.le, submatrix_mul_equiv, submatrix_mul_equiv]
  congr 1; simp [fromBlocks_multiply, fromBlocks_mul_zeroPaddedColumnBlock, zeroPaddedColumnBlock_mul, zeroPaddedRowBlock_mul_fromBlocks, mul_zeroPaddedRowBlock]

theorem upperRightBlockUnipotent_mul (h : 2 * r < n) (X Y : Matrix (Fin r) (Fin r) K) : upperRightBlockUnipotent n X * upperRightBlockUnipotent n Y = upperRightBlockUnipotent n (X + Y) := by
  rw [upperRightBlockUnipotent_eq_submatrix_fromBlocks h, upperRightBlockUnipotent_eq_submatrix_fromBlocks h, upperRightBlockUnipotent_eq_submatrix_fromBlocks h, submatrix_mul_equiv]
  congr 1; simp [fromBlocks_multiply, zeroPaddedColumnBlock_add, add_comm]

theorem upperLeftBlockEmbed2_mul_upperRightBlockUnipotent (h : 2 * r < n) (g X : Matrix (Fin r) (Fin r) K) : upperLeftBlockEmbed₂ n g * upperRightBlockUnipotent n X = upperRightBlockUnipotent n (g * X) * upperLeftBlockEmbed₂ n g := by
  rw [upperRightBlockUnipotent_eq_submatrix_fromBlocks h, upperRightBlockUnipotent_eq_submatrix_fromBlocks h, upperLeftBlockEmbed2_eq_submatrix_fromBlocks h.le, submatrix_mul_equiv, submatrix_mul_equiv]
  congr 1; simp [fromBlocks_multiply, fromBlocks_mul_zeroPaddedColumnBlock, zeroPaddedColumnBlock_mul]

end blocks
end ArtinGaloisProofs.SplitUnfolding
