import Gln.ArtinConjecture.GaloisFields.TraceFormula.TestData.EntrywiseBall
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Matrix MeasureTheory Topology ArtinGalois.EllipticWhittakerLocal
noncomputable section
namespace ArtinGaloisProofs.TestFunctionNeighbourhoods

section gen
variable {K : Type} [Field K]

def upperLeftCornerMatrix (N : ℕ) {r : ℕ} (a : Matrix (Fin r) (Fin r) K) : Matrix (Fin N) (Fin N) K := Matrix.of fun i j =>
  if h : i.val < r ∧ j.val < r then a ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0


theorem upperLeftCornerMatrix_apply_of_lt {N r : ℕ} (a : Matrix (Fin r) (Fin r) K) {i j : Fin N} (hi : i.val < r) (hj : j.val < r) :
    upperLeftCornerMatrix N a i j = a ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp only [upperLeftCornerMatrix, Matrix.of_apply, dif_pos (And.intro hi hj)]

theorem upperLeftCornerMatrix_apply_of_not_lt {N r : ℕ} (a : Matrix (Fin r) (Fin r) K) {i j : Fin N} (h : ¬ i.val < r ∨ ¬ j.val < r) :
    upperLeftCornerMatrix N a i j = if i = j then 1 else 0 := by
  have : ¬ (i.val < r ∧ j.val < r) := by omega
  simp only [upperLeftCornerMatrix, Matrix.of_apply, dif_neg this]

theorem upperLeftCornerMatrix_one {N r : ℕ} : upperLeftCornerMatrix N (1 : Matrix (Fin r) (Fin r) K) = 1 := by
  ext i j
  by_cases h : i.val < r ∧ j.val < r
  · rw [upperLeftCornerMatrix_apply_of_lt _ h.1 h.2, Matrix.one_apply, Matrix.one_apply]
    simp [Fin.ext_iff]
  · rw [upperLeftCornerMatrix_apply_of_not_lt _ (by omega), Matrix.one_apply]

theorem upperLeftCornerMatrix_mul {N r : ℕ} (hr : r ≤ N) (a b : Matrix (Fin r) (Fin r) K) :
    upperLeftCornerMatrix N (a * b) = upperLeftCornerMatrix N a * upperLeftCornerMatrix N b := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.val < r
  · by_cases hj : j.val < r
    · rw [upperLeftCornerMatrix_apply_of_lt _ hi hj, Matrix.mul_apply]
      let g : ℕ → K := fun k => if hk : k < r then a ⟨i, hi⟩ ⟨k, hk⟩ * b ⟨k, hk⟩ ⟨j, hj⟩ else 0
      have h1 : ∑ k : Fin r, a ⟨i, hi⟩ k * b k ⟨j, hj⟩ = ∑ k ∈ Finset.range r, g k := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [g, dif_pos k.2]
      have h2 : ∑ k : Fin N, upperLeftCornerMatrix N a i k * upperLeftCornerMatrix N b k j = ∑ k ∈ Finset.range N, g k := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k.val < r
        · rw [upperLeftCornerMatrix_apply_of_lt _ hi hk, upperLeftCornerMatrix_apply_of_lt _ hk hj]; simp only [g, dif_pos hk]
        · rw [upperLeftCornerMatrix_apply_of_not_lt a (Or.inr hk), if_neg (by intro e; rw [e] at hi; exact hk hi), zero_mul]
          simp only [g, dif_neg hk]
      rw [h1, h2]
      refine Finset.sum_subset (f := g) (Finset.range_mono hr) fun k _ hk => ?_
      simp only [Finset.mem_range] at hk
      simp only [g, dif_neg hk]
    · rw [upperLeftCornerMatrix_apply_of_not_lt _ (Or.inr hj)]
      simp_rw [upperLeftCornerMatrix_apply_of_not_lt b (Or.inr hj), mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _), upperLeftCornerMatrix_apply_of_not_lt _ (Or.inr hj)]
  · rw [upperLeftCornerMatrix_apply_of_not_lt _ (Or.inl hi)]
    simp_rw [upperLeftCornerMatrix_apply_of_not_lt a (Or.inl hi), ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ i, if_pos (Finset.mem_univ _), upperLeftCornerMatrix_apply_of_not_lt _ (Or.inl hi)]

theorem continuous_upperLeftCornerMatrix {N r : ℕ} [TopologicalSpace K] [IsTopologicalRing K] :
    Continuous fun a : Matrix (Fin r) (Fin r) K => upperLeftCornerMatrix N a := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases h : i.val < r ∧ j.val < r
  · simp only [upperLeftCornerMatrix, Matrix.of_apply, dif_pos h]
    exact (continuous_apply _).comp (continuous_apply _)
  · simp only [upperLeftCornerMatrix, Matrix.of_apply, dif_neg h]
    exact continuous_const

theorem upperLeftCornerMatrix_mul_eq_one {N r : ℕ} (hr : r ≤ N) {p q : Matrix (Fin r) (Fin r) K} (h : p * q = 1) :
    upperLeftCornerMatrix N p * upperLeftCornerMatrix N q = 1 := by rw [← upperLeftCornerMatrix_mul hr, h, upperLeftCornerMatrix_one]

def ext {N r : ℕ} (b : QL.OffBlockIndex N r → K) (i j : Fin N) : K :=
  if h : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val ∧ ¬ (r ≤ i.val ∧ j.val < N - r) then b ⟨(i, j), h⟩ else 0

def UnipotentOfCoordinates₂ (N r : ℕ) (mid : Fin N → Fin N → K) (b : QL.OffBlockIndex N r → K) : Matrix (Fin N) (Fin N) K := Matrix.of fun i j =>
  if i = j then 1 else if h : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val then
    (if h' : r ≤ i.val ∧ j.val < N - r then mid i j else b ⟨(i, j), h.1, h.2.1, h.2.2, h'⟩) else 0

def DiagonalConjugateRows {N r : ℕ} (p : Matrix (Fin r) (Fin r) K) (b : QL.OffBlockIndex N r → K) : QL.OffBlockIndex N r → K := fun ij =>
  if ij.1.1.val < r then ∑ k : Fin N, upperLeftCornerMatrix N p ij.1.1 k * ext b k ij.1.2 else b ij

theorem Yg_apply_of_col_lt {N r : ℕ} (mid : Fin N → Fin N → K) (b : QL.OffBlockIndex N r → K) {k j : Fin N} (hj : j.val < r) :
    UnipotentOfCoordinates₂ N r mid b k j = if k = j then 1 else 0 := by
  by_cases e : k = j
  · simp only [UnipotentOfCoordinates₂, Matrix.of_apply, if_pos e]
  · have : ¬ (k < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ k.val) := by omega
    simp only [UnipotentOfCoordinates₂, Matrix.of_apply, if_neg e, dif_neg this]

theorem Yg_apply_eq_ext_of_row_lt {N r : ℕ} (h2 : 2 * r ≤ N) (mid : Fin N → Fin N → K) (b : QL.OffBlockIndex N r → K) {k j : Fin N}
    (hk : k.val < r) (hj : ¬ j.val < r) : UnipotentOfCoordinates₂ N r mid b k j = ext b k j := by
  have e : k ≠ j := by intro e; rw [e] at hk; exact hj hk
  have c1 : k < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ k.val := by rw [Fin.lt_def]; omega
  have c2 : ¬ (r ≤ k.val ∧ j.val < N - r) := by omega
  have c3 : k < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ k.val ∧ ¬ (r ≤ k.val ∧ j.val < N - r) := ⟨c1.1, c1.2.1, c1.2.2, c2⟩
  simp only [UnipotentOfCoordinates₂, ext, Matrix.of_apply, if_neg e, dif_pos c1, dif_neg c2, dif_pos c3]

theorem Yg_Lp_apply_of_not_row_lt {N r : ℕ} (mid : Fin N → Fin N → K) (b : QL.OffBlockIndex N r → K) (p : Matrix (Fin r) (Fin r) K)
    {i j : Fin N} (hi : ¬ i.val < r) : UnipotentOfCoordinates₂ N r mid (DiagonalConjugateRows p b) i j = UnipotentOfCoordinates₂ N r mid b i j := by
  simp only [UnipotentOfCoordinates₂, Matrix.of_apply]
  split_ifs <;> simp only [DiagonalConjugateRows, if_neg hi]

theorem Yg_Lp_apply_eq_sum_of_row_lt {N r : ℕ} (h2 : 2 * r ≤ N) (mid : Fin N → Fin N → K) (b : QL.OffBlockIndex N r → K)
    (p : Matrix (Fin r) (Fin r) K) {i j : Fin N} (hi : i.val < r) (hj : ¬ j.val < r) :
    UnipotentOfCoordinates₂ N r mid (DiagonalConjugateRows p b) i j = ∑ k : Fin N, upperLeftCornerMatrix N p i k * ext b k j := by
  rw [Yg_apply_eq_ext_of_row_lt h2 mid _ hi hj]
  have c3 : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val ∧ ¬ (r ≤ i.val ∧ j.val < N - r) := by rw [Fin.lt_def]; omega
  simp only [ext, dif_pos c3, DiagonalConjugateRows, if_pos hi]

theorem upperLeftCornerMatrix_topRight_eq_zero {N r : ℕ} (p : Matrix (Fin r) (Fin r) K) {i k : Fin N} (hi : i.val < r) (hk : ¬ k.val < r) :
    upperLeftCornerMatrix N p i k = 0 := by
  rw [upperLeftCornerMatrix_apply_of_not_lt _ (Or.inr hk), if_neg]; intro e; rw [e] at hi; exact hk hi

theorem upperLeftCornerMatrix_mul_unipotentOfCoordinates {N r : ℕ} (h2 : 2 * r ≤ N) (mid : Fin N → Fin N → K) (b : QL.OffBlockIndex N r → K)
    (p : Matrix (Fin r) (Fin r) K) : upperLeftCornerMatrix N p * UnipotentOfCoordinates₂ N r mid b = UnipotentOfCoordinates₂ N r mid (DiagonalConjugateRows p b) * upperLeftCornerMatrix N p := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hj : j.val < r
  · simp_rw [Yg_apply_of_col_lt mid b hj, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]
    have : ∀ k : Fin N, UnipotentOfCoordinates₂ N r mid (DiagonalConjugateRows p b) i k * upperLeftCornerMatrix N p k j = (if i = k then 1 else 0) * upperLeftCornerMatrix N p k j := by
      intro k
      by_cases hk : k.val < r
      · rw [Yg_apply_of_col_lt mid _ hk]
      · rw [upperLeftCornerMatrix_apply_of_not_lt p (Or.inl hk), if_neg (by intro e; rw [e] at hk; exact hk hj)]; simp
    simp_rw [this, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ i, if_pos (Finset.mem_univ _)]
  · simp_rw [upperLeftCornerMatrix_apply_of_not_lt p (Or.inr hj), mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]
    by_cases hi : i.val < r
    · rw [Yg_Lp_apply_eq_sum_of_row_lt h2 mid b p hi hj]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k.val < r
      · rw [Yg_apply_eq_ext_of_row_lt h2 mid b hk hj]
      · rw [upperLeftCornerMatrix_topRight_eq_zero p hi hk, zero_mul, zero_mul]
    · rw [Yg_Lp_apply_of_not_row_lt mid b p hi]
      simp_rw [upperLeftCornerMatrix_apply_of_not_lt p (Or.inl hi), ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq Finset.univ i, if_pos (Finset.mem_univ _)]

end gen
end ArtinGaloisProofs.TestFunctionNeighbourhoods
