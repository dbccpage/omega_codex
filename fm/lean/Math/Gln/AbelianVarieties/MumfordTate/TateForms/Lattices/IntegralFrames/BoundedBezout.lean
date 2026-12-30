import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.SymplecticMatrices.MatrixNorm

open Matrix

namespace MumfordTateTateForms

variable {n : ℕ}

noncomputable def integerMatrixBilinForm (E : Mat ℤ n) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] ℤ :=
  Matrix.toLinearMap₂' ℤ E

theorem integerMatrixBilinForm_apply (E : Mat ℤ n) (x y : Fin n → ℤ) : integerMatrixBilinForm E x y = x ⬝ᵥ E *ᵥ y :=
  Matrix.toLinearMap₂'_apply' E x y

theorem integerMatrixBilinForm_swap_of_skew {E : Mat ℤ n} (hE : Eᵀ = -E) (x y : Fin n → ℤ) :
    integerMatrixBilinForm E y x = -integerMatrixBilinForm E x y := by
  rw [integerMatrixBilinForm_apply, integerMatrixBilinForm_apply, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hE,
    neg_mulVec, dotProduct_neg]

theorem integerMatrixBilinForm_self_of_skew {E : Mat ℤ n} (hE : Eᵀ = -E) (x : Fin n → ℤ) : integerMatrixBilinForm E x x = 0 := by
  have := integerMatrixBilinForm_swap_of_skew hE x x
  omega

theorem real_abs_add_le (a b : ℝ) : |a + b| ≤ |a| + |b| :=
  abs_le.mpr ⟨by linarith [neg_abs_le a, neg_abs_le b], by linarith [le_abs_self a, le_abs_self b]⟩

noncomputable def realColumnCoordinates (v : Mat ℤ n) (x : Fin n → ℤ) : Fin n → ℝ :=
  (v.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ fun i => (x i : ℝ)

noncomputable def columnCoordinateSize (v : Mat ℤ n) (x : Fin n → ℤ) : ℝ := ∑ i, |realColumnCoordinates v x i|

theorem realColumnCoordinates_add (v : Mat ℤ n) (x y : Fin n → ℤ) :
    realColumnCoordinates v (x + y) = realColumnCoordinates v x + realColumnCoordinates v y := by
  unfold realColumnCoordinates
  rw [← mulVec_add]
  congr 1
  funext i
  simp

theorem realColumnCoordinates_sub (v : Mat ℤ n) (x y : Fin n → ℤ) :
    realColumnCoordinates v (x - y) = realColumnCoordinates v x - realColumnCoordinates v y := by
  unfold realColumnCoordinates
  rw [← mulVec_sub]
  congr 1
  funext i
  simp

theorem realColumnCoordinates_zsmul (v : Mat ℤ n) (m : ℤ) (x : Fin n → ℤ) :
    realColumnCoordinates v (m • x) = (m : ℝ) • realColumnCoordinates v x := by
  unfold realColumnCoordinates
  rw [← mulVec_smul]
  congr 1
  funext i
  simp

noncomputable def columnCoordinatesHom (v : Mat ℤ n) : (Fin n → ℤ) →+ (Fin n → ℝ) where
  toFun := realColumnCoordinates v
  map_zero' := by
    unfold realColumnCoordinates
    funext i
    simp [mulVec, dotProduct]
  map_add' := realColumnCoordinates_add v

theorem realColumnCoordinates_sum {ι : Type} (v : Mat ℤ n) (s : Finset ι) (x : ι → Fin n → ℤ) :
    realColumnCoordinates v (∑ j ∈ s, x j) = ∑ j ∈ s, realColumnCoordinates v (x j) :=
  map_sum (columnCoordinatesHom v) x s

theorem columnCoordinateSize_nonneg (v : Mat ℤ n) (x : Fin n → ℤ) : 0 ≤ columnCoordinateSize v x :=
  Finset.sum_nonneg fun i _ => abs_nonneg _

theorem columnCoordinateSize_add_le (v : Mat ℤ n) (x y : Fin n → ℤ) :
    columnCoordinateSize v (x + y) ≤ columnCoordinateSize v x + columnCoordinateSize v y := by
  unfold columnCoordinateSize
  rw [realColumnCoordinates_add, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => real_abs_add_le _ _

theorem columnCoordinateSize_zsmul (v : Mat ℤ n) (m : ℤ) (x : Fin n → ℤ) :
    columnCoordinateSize v (m • x) = |(m : ℝ)| * columnCoordinateSize v x := by
  unfold columnCoordinateSize
  rw [realColumnCoordinates_zsmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, abs_mul]

theorem columnCoordinateSize_sub_le (v : Mat ℤ n) (x y : Fin n → ℤ) :
    columnCoordinateSize v (x - y) ≤ columnCoordinateSize v x + columnCoordinateSize v y := by
  have h : x - y = x + (-1 : ℤ) • y := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h]
  refine (columnCoordinateSize_add_le v x _).trans ?_
  rw [columnCoordinateSize_zsmul]
  simp

theorem columnCoordinateSize_sum_le {ι : Type} (v : Mat ℤ n) (s : Finset ι) (x : ι → Fin n → ℤ) :
    columnCoordinateSize v (∑ j ∈ s, x j) ≤ ∑ j ∈ s, columnCoordinateSize v (x j) := by
  unfold columnCoordinateSize
  rw [realColumnCoordinates_sum]
  calc ∑ i, |(∑ j ∈ s, realColumnCoordinates v (x j)) i| = ∑ i, |∑ j ∈ s, realColumnCoordinates v (x j) i| := by
        simp only [Finset.sum_apply]
    _ ≤ ∑ i, ∑ j ∈ s, |realColumnCoordinates v (x j) i| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ s, ∑ i, |realColumnCoordinates v (x j) i| := Finset.sum_comm

theorem isUnit_det_map_intCast_real {v : Mat ℤ n} (hv : v.det ≠ 0) :
    IsUnit (v.map (Int.cast : ℤ → ℝ)).det := by
  rw [← Int.cast_det]
  exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hv)

theorem mulVec_realColumnCoordinates {v : Mat ℤ n} (hv : v.det ≠ 0) (x : Fin n → ℤ) :
    v.map (Int.cast : ℤ → ℝ) *ᵥ realColumnCoordinates v x = fun i => (x i : ℝ) := by
  unfold realColumnCoordinates
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_map_intCast_real hv), one_mulVec]

theorem realColumnCoordinates_mulVec {v : Mat ℤ n} (hv : v.det ≠ 0) (z : Fin n → ℤ) :
    realColumnCoordinates v (v *ᵥ z) = fun i => (z i : ℝ) := by
  unfold realColumnCoordinates
  have h : (fun i => ((v *ᵥ z) i : ℝ)) = v.map (Int.cast : ℤ → ℝ) *ᵥ fun i => (z i : ℝ) := by
    funext i
    simp [mulVec, dotProduct]
  rw [h, mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_map_intCast_real hv), one_mulVec]

theorem abs_dotProduct_mulVec_le_of_entry_le {M : Mat ℝ n} {H : ℝ} (hM : ∀ i j, |M i j| ≤ H) (p q : Fin n → ℝ) :
    |p ⬝ᵥ M *ᵥ q| ≤ H * (∑ i, |p i|) * ∑ j, |q j| := by
  simp only [dotProduct, mulVec]
  calc |∑ i, p i * ∑ j, M i j * q j| ≤ ∑ i, |p i * ∑ j, M i j * q j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |p i| * (H * ∑ j, |q j|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |∑ j, M i j * q j| ≤ ∑ j, |M i j * q j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j, H * |q j| := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hM i j) (abs_nonneg _)
          _ = H * ∑ j, |q j| := (Finset.mul_sum _ _ _).symm
    _ = H * (∑ i, |p i|) * ∑ j, |q j| := by
        rw [← Finset.sum_mul]
        ring

theorem abs_integerMatrixBilinForm_le {E v : Mat ℤ n} {H : ℝ} (hv : v.det ≠ 0)
    (hM : ∀ i j, |((vᵀ * E * v) i j : ℝ)| ≤ H) (x y : Fin n → ℤ) :
    |(integerMatrixBilinForm E x y : ℝ)| ≤ H * columnCoordinateSize v x * columnCoordinateSize v y := by
  set vR := v.map (Int.cast : ℤ → ℝ) with hvR
  set ER := E.map (Int.cast : ℤ → ℝ) with hER
  have hx := mulVec_realColumnCoordinates hv x
  have hy := mulVec_realColumnCoordinates hv y
  have hmap : (vᵀ * E * v).map (Int.cast : ℤ → ℝ) = vRᵀ * ER * vR := by
    ext i j
    simp [vR, ER, Matrix.mul_apply]
  have key : (integerMatrixBilinForm E x y : ℝ) =
      realColumnCoordinates v x ⬝ᵥ ((vᵀ * E * v).map (Int.cast : ℤ → ℝ)) *ᵥ realColumnCoordinates v y := by
    rw [hmap, integerMatrixBilinForm_apply]
    calc ((x ⬝ᵥ E *ᵥ y : ℤ) : ℝ) = (fun i => (x i : ℝ)) ⬝ᵥ ER *ᵥ (fun i => (y i : ℝ)) := by
          simp [ER, dotProduct, mulVec]
      _ = (vR *ᵥ realColumnCoordinates v x) ⬝ᵥ ER *ᵥ (vR *ᵥ realColumnCoordinates v y) := by rw [hx, hy]
      _ = realColumnCoordinates v x ⬝ᵥ (vRᵀ * ER * vR) *ᵥ realColumnCoordinates v y := by
          rw [mulVec_mulVec, ← vecMul_transpose vR (realColumnCoordinates v x),
            ← dotProduct_mulVec (realColumnCoordinates v x) vRᵀ, mulVec_mulVec, Matrix.mul_assoc]
  rw [key]
  exact abs_dotProduct_mulVec_le_of_entry_le (fun i j => by simpa using hM i j) _ _

noncomputable def unitVectorIntegerParts (v : Mat ℤ n) (i : Fin n) : Fin n → ℤ :=
  fun r => ⌊realColumnCoordinates v (Pi.single i 1) r⌋

noncomputable def shortGenerators₂ (v : Mat ℤ n) : Fin n ⊕ Fin n → Fin n → ℤ
  | Sum.inl r => v *ᵥ Pi.single r 1
  | Sum.inr i => Pi.single i 1 - v *ᵥ unitVectorIntegerParts v i

theorem abs_realColumnCoordinates_shortGenerators_le_one {v : Mat ℤ n} (hv : v.det ≠ 0) (j : Fin n ⊕ Fin n) (r : Fin n) :
    |realColumnCoordinates v (shortGenerators₂ v j) r| ≤ 1 := by
  cases j with
  | inl s =>
    simp only [shortGenerators₂]
    rw [realColumnCoordinates_mulVec hv]
    by_cases h : r = s
    · subst h
      simp
    · simp [Pi.single_apply, h]
  | inr i =>
    simp only [shortGenerators₂]
    rw [realColumnCoordinates_sub, realColumnCoordinates_mulVec hv]
    simp only [Pi.sub_apply, unitVectorIntegerParts]
    rw [Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le

theorem columnCoordinateSize_shortGenerators_le {v : Mat ℤ n} (hv : v.det ≠ 0) (j : Fin n ⊕ Fin n) :
    columnCoordinateSize v (shortGenerators₂ v j) ≤ n := by
  unfold columnCoordinateSize
  calc ∑ r, |realColumnCoordinates v (shortGenerators₂ v j) r| ≤ ∑ _r : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun r _ => abs_realColumnCoordinates_shortGenerators_le_one hv j r
    _ = n := by simp

theorem eq_sum_smul_shortGenerators (v : Mat ℤ n) (x : Fin n → ℤ) :
    x = ∑ j, (Sum.elim (fun r => (∑ i, x i • unitVectorIntegerParts v i) r) x j) • shortGenerators₂ v j := by
  have hs : ∀ y : Fin n → ℤ, ∑ r, y r • (Pi.single r 1 : Fin n → ℤ) = y := by
    intro y
    ext p
    simp [Finset.sum_apply, Pi.single_apply]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, shortGenerators₂, smul_sub, Finset.sum_sub_distrib]
  simp only [← mulVec_smul, ← mulVec_sum, hs]
  abel

theorem exists_bounded_bezout_coefficients {ι : Type} [Fintype ι] [DecidableEq ι] (a c : ι → ℤ)
    (h : ∑ i, c i * a i = 1) :
    ∃ c' : ι → ℤ, ∑ i, c' i * a i = 1 ∧ ∀ i, |c' i| ≤ 1 + ∑ j, |a j| := by
  obtain ⟨j0, hj0⟩ : ∃ j0, a j0 ≠ 0 := by
    by_contra hne
    push_neg at hne
    simp [hne] at h
  have hdiv : ∀ l, c l * a l = (c l % a j0) * a l + (c l / a j0) * a l * a j0 := by
    intro l
    have := Int.emod_add_mul_ediv (c l) (a j0)
    linear_combination (-(a l)) * this
  let T : ℤ := ∑ l, (c l / a j0) * a l
  let c' : ι → ℤ := fun l => c l % a j0 + if l = j0 then T else 0
  have hsum : ∑ i, c' i * a i = 1 := by
    calc ∑ i, c' i * a i = ∑ i, (c i % a j0) * a i + T * a j0 := by
          simp [c', add_mul, Finset.sum_add_distrib, ite_mul]
      _ = ∑ i, c i * a i := by
          rw [Finset.sum_congr rfl fun l _ => hdiv l, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = 1 := h
  have hA : 1 ≤ |a j0| := Int.one_le_abs hj0
  have hS : |a j0| ≤ ∑ j, |a j| :=
    Finset.single_le_sum (f := fun j => |a j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j0)
  have hsmall : ∀ l ∈ Finset.univ.erase j0, |c' l| ≤ |a j0| := fun l hl => by
    have hl' : l ≠ j0 := Finset.ne_of_mem_erase hl
    simp only [c', hl', if_false, add_zero]
    rw [abs_of_nonneg (Int.emod_nonneg _ hj0)]
    exact (Int.emod_lt_abs _ hj0).le
  have hR : |∑ i ∈ Finset.univ.erase j0, c' i * a i| ≤ |a j0| * ∑ j, |a j| := by
    calc _ ≤ ∑ i ∈ Finset.univ.erase j0, |c' i * a i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.univ.erase j0, |a j0| * |a i| := Finset.sum_le_sum fun i hi => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hsmall i hi) (abs_nonneg _)
      _ ≤ ∑ i, |a j0| * |a i| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun i _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = |a j0| * ∑ j, |a j| := (Finset.mul_sum _ _ _).symm
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => c' i * a i) (Finset.mem_univ j0)
  rw [hsum] at hsplit
  refine ⟨c', hsum, fun i => ?_⟩
  by_cases hi : i = j0
  · rw [hi]
    have h1 : c' j0 * a j0 = 1 - ∑ i ∈ Finset.univ.erase j0, c' i * a i := by
      linarith
    have h2 : |c' j0| * |a j0| ≤ (1 + ∑ j, |a j|) * |a j0| := by
      rw [← abs_mul, h1]
      obtain ⟨hR1, hR2⟩ := abs_le.mp hR
      have h3 : |1 - ∑ i ∈ Finset.univ.erase j0, c' i * a i| ≤ 1 + |a j0| * ∑ j, |a j| :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have h4 : 0 ≤ ∑ j, |a j| := Finset.sum_nonneg fun j _ => abs_nonneg _
      nlinarith
    exact le_of_mul_le_mul_right h2 (by omega)
  · have := hsmall i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    omega

end MumfordTateTateForms
