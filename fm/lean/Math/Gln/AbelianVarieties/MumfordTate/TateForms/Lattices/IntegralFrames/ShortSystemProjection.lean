import Gln.AbelianVarieties.MumfordTate.TateForms.Lattices.IntegralFrames.BoundedBezout

open Matrix

namespace MumfordTateTateForms

variable {n : ℕ}

def isSymplecticSystem (E : Mat ℤ n) (e f : ℕ → Fin n → ℤ) (k : ℕ) : Prop :=
  ∀ i < k, ∀ j < k, integerMatrixBilinForm E (e i) (f j) = (if i = j then 1 else 0) ∧
    integerMatrixBilinForm E (e i) (e j) = 0 ∧ integerMatrixBilinForm E (f i) (f j) = 0

noncomputable def symplecticComplementProjection (E : Mat ℤ n) (e f : ℕ → Fin n → ℤ) (k : ℕ) :
    (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) :=
  LinearMap.id - ∑ i ∈ Finset.range k, ((integerMatrixBilinForm E).flip (f i)).smulRight (e i) +
    ∑ i ∈ Finset.range k, ((integerMatrixBilinForm E).flip (e i)).smulRight (f i)

theorem symplecticComplementProjection_apply (E : Mat ℤ n) (e f : ℕ → Fin n → ℤ) (k : ℕ) (x : Fin n → ℤ) :
    symplecticComplementProjection E e f k x = x - ∑ i ∈ Finset.range k, integerMatrixBilinForm E x (f i) • e i +
      ∑ i ∈ Finset.range k, integerMatrixBilinForm E x (e i) • f i := by
  simp [symplecticComplementProjection, LinearMap.sum_apply]

theorem integerMatrixBilinForm_sub_add_left (E : Mat ℤ n) (x y z w : Fin n → ℤ) :
    integerMatrixBilinForm E (x - y + z) w = integerMatrixBilinForm E x w - integerMatrixBilinForm E y w + integerMatrixBilinForm E z w := by
  rw [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]

theorem integerMatrixBilinForm_sum_left {ι : Type} (E : Mat ℤ n) (s : Finset ι) (c : ι → ℤ)
    (x : ι → Fin n → ℤ) (w : Fin n → ℤ) :
    integerMatrixBilinForm E (∑ i ∈ s, c i • x i) w = ∑ i ∈ s, c i * integerMatrixBilinForm E (x i) w := by
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul]

theorem integerMatrixBilinForm_sum_right {ι : Type} (E : Mat ℤ n) (s : Finset ι) (c : ι → ℤ)
    (x : ι → Fin n → ℤ) (w : Fin n → ℤ) :
    integerMatrixBilinForm E w (∑ i ∈ s, c i • x i) = ∑ i ∈ s, c i * integerMatrixBilinForm E w (x i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, smul_eq_mul]

theorem symplecticComplementProjection_orthogonal {E : Mat ℤ n} (hE : Eᵀ = -E) {e f : ℕ → Fin n → ℤ} {k : ℕ}
    (hs : isSymplecticSystem E e f k) (x : Fin n → ℤ) {j : ℕ} (hj : j < k) :
    integerMatrixBilinForm E (symplecticComplementProjection E e f k x) (e j) = 0 ∧ integerMatrixBilinForm E (symplecticComplementProjection E e f k x) (f j) = 0 := by
  rw [symplecticComplementProjection_apply, integerMatrixBilinForm_sub_add_left, integerMatrixBilinForm_sub_add_left, integerMatrixBilinForm_sum_left, integerMatrixBilinForm_sum_left,
    integerMatrixBilinForm_sum_left, integerMatrixBilinForm_sum_left]
  constructor
  · have h1 : ∀ i ∈ Finset.range k, integerMatrixBilinForm E x (f i) * integerMatrixBilinForm E (e i) (e j) = 0 :=
      fun i hi => by rw [(hs i (Finset.mem_range.mp hi) j hj).2.1, mul_zero]
    have h2 : ∀ i ∈ Finset.range k, integerMatrixBilinForm E x (e i) * integerMatrixBilinForm E (f i) (e j) =
        if i = j then -integerMatrixBilinForm E x (e j) else 0 := fun i hi => by
      rw [integerMatrixBilinForm_swap_of_skew hE (e j) (f i), (hs j hj i (Finset.mem_range.mp hi)).1]
      by_cases h : i = j
      · subst h
        simp
      · simp [h, Ne.symm h]
    rw [Finset.sum_eq_zero h1, Finset.sum_congr rfl h2, Finset.sum_ite_eq',
      if_pos (Finset.mem_range.mpr hj)]
    ring
  · have h1 : ∀ i ∈ Finset.range k, integerMatrixBilinForm E x (f i) * integerMatrixBilinForm E (e i) (f j) =
        if i = j then integerMatrixBilinForm E x (f j) else 0 := fun i hi => by
      rw [(hs i (Finset.mem_range.mp hi) j hj).1]
      by_cases h : i = j
      · subst h
        simp
      · simp [h]
    have h2 : ∀ i ∈ Finset.range k, integerMatrixBilinForm E x (e i) * integerMatrixBilinForm E (f i) (f j) = 0 :=
      fun i hi => by rw [(hs i (Finset.mem_range.mp hi) j hj).2.2, mul_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_eq_zero h2, Finset.sum_ite_eq',
      if_pos (Finset.mem_range.mpr hj)]
    ring

theorem integerMatrixBilinForm_complementProjection_right {E : Mat ℤ n} {e f : ℕ → Fin n → ℤ} {k : ℕ} {y : Fin n → ℤ}
    (hy : ∀ j < k, integerMatrixBilinForm E y (e j) = 0 ∧ integerMatrixBilinForm E y (f j) = 0) (x : Fin n → ℤ) :
    integerMatrixBilinForm E y (symplecticComplementProjection E e f k x) = integerMatrixBilinForm E y x := by
  rw [symplecticComplementProjection_apply, map_add, map_sub, integerMatrixBilinForm_sum_right, integerMatrixBilinForm_sum_right,
    Finset.sum_eq_zero fun i hi => by rw [(hy i (Finset.mem_range.mp hi)).1, mul_zero],
    Finset.sum_eq_zero fun i hi => by rw [(hy i (Finset.mem_range.mp hi)).2, mul_zero]]
  ring

theorem columnCoordinateSize_complementProjection_le {E v : Mat ℤ n} {H B : ℝ} (hv : v.det ≠ 0)
    (hM : ∀ i j, |((vᵀ * E * v) i j : ℝ)| ≤ H) (hH : 0 ≤ H) (hB0 : 0 ≤ B)
    {e f : ℕ → Fin n → ℤ} {k : ℕ} (hB : ∀ i < k, columnCoordinateSize v (e i) ≤ B ∧ columnCoordinateSize v (f i) ≤ B)
    (x : Fin n → ℤ) :
    columnCoordinateSize v (symplecticComplementProjection E e f k x) ≤ columnCoordinateSize v x * (1 + 2 * k * H * B ^ 2) := by
  rw [symplecticComplementProjection_apply]
  have hNx := columnCoordinateSize_nonneg v x
  have hterm : ∀ y z : ℕ → Fin n → ℤ, (∀ i < k, columnCoordinateSize v (z i) ≤ B) →
      (∀ i < k, columnCoordinateSize v (y i) ≤ B) →
      columnCoordinateSize v (∑ i ∈ Finset.range k, integerMatrixBilinForm E x (y i) • z i) ≤
        k * (H * columnCoordinateSize v x * B * B) := by
    intro y z hz hy
    calc _ ≤ ∑ i ∈ Finset.range k, columnCoordinateSize v (integerMatrixBilinForm E x (y i) • z i) := columnCoordinateSize_sum_le _ _ _
      _ ≤ ∑ _i ∈ Finset.range k, H * columnCoordinateSize v x * B * B := Finset.sum_le_sum fun i hi => by
          have hi' := Finset.mem_range.mp hi
          rw [columnCoordinateSize_zsmul]
          have h1 := abs_integerMatrixBilinForm_le hv hM x (y i)
          have hNy := columnCoordinateSize_nonneg v (y i)
          have hNz := columnCoordinateSize_nonneg v (z i)
          calc |(integerMatrixBilinForm E x (y i) : ℝ)| * columnCoordinateSize v (z i)
              ≤ (H * columnCoordinateSize v x * columnCoordinateSize v (y i)) * B :=
                mul_le_mul h1 (hz i hi') hNz (mul_nonneg (mul_nonneg hH hNx) hNy)
            _ ≤ H * columnCoordinateSize v x * B * B :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hy i hi') (mul_nonneg hH hNx)) hB0
      _ = k * (H * columnCoordinateSize v x * B * B) := by simp
  have h1 := hterm f e (fun i hi => (hB i hi).1) (fun i hi => (hB i hi).2)
  have h2 := hterm e f (fun i hi => (hB i hi).2) (fun i hi => (hB i hi).1)
  have h3 := columnCoordinateSize_add_le v (x - ∑ i ∈ Finset.range k, integerMatrixBilinForm E x (f i) • e i)
    (∑ i ∈ Finset.range k, integerMatrixBilinForm E x (e i) • f i)
  have h4 := columnCoordinateSize_sub_le v x (∑ i ∈ Finset.range k, integerMatrixBilinForm E x (f i) • e i)
  calc _ ≤ columnCoordinateSize v x + k * (H * columnCoordinateSize v x * B * B) + k * (H * columnCoordinateSize v x * B * B) := by
        linarith
    _ = columnCoordinateSize v x * (1 + 2 * k * H * B ^ 2) := by ring

theorem exists_symplecticComplementProjection_ne_zero {E : Mat ℤ n} {e f : ℕ → Fin n → ℤ} {k : ℕ} (hk : k + k < n) :
    ∃ x, symplecticComplementProjection E e f k x ≠ 0 := by
  by_contra hall
  push_neg at hall
  let P : Matrix (Fin n) (Fin k ⊕ Fin k) ℤ :=
    Matrix.of fun p s => Sum.elim (fun i : Fin k => e i p) (fun i : Fin k => f i p) s
  let Q : Matrix (Fin k ⊕ Fin k) (Fin n) ℤ :=
    Matrix.of fun s q => Sum.elim (fun i : Fin k => integerMatrixBilinForm E (Pi.single q 1) (f i))
      (fun i : Fin k => -integerMatrixBilinForm E (Pi.single q 1) (e i)) s
  have hPQ : P * Q = 1 := by
    ext p q
    have hrel := congrFun (hall (Pi.single q 1)) p
    rw [symplecticComplementProjection_apply] at hrel
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, Finset.sum_range] at hrel
    simp only [P, Q, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl,
      Sum.elim_inr, Matrix.one_apply]
    rw [Pi.single_apply] at hrel
    have e1 : ∑ i : Fin k, e i p * integerMatrixBilinForm E (Pi.single q 1) (f i) =
        ∑ i : Fin k, integerMatrixBilinForm E (Pi.single q 1) (f i) * e i p :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    have e2 : ∑ i : Fin k, f i p * -integerMatrixBilinForm E (Pi.single q 1) (e i) =
        -∑ i : Fin k, integerMatrixBilinForm E (Pi.single q 1) (e i) * f i p := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2]
    linarith
  have h1 : (1 : Matrix (Fin n) (Fin n) ℤ).rank = n := by
    rw [Matrix.rank_one]
    simp
  have h2 := Matrix.rank_mul_le_left P Q
  have h3 := Matrix.rank_le_card_width P
  rw [hPQ, h1] at h2
  simp at h3
  omega

end MumfordTateTateForms
