import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.SymplecticMatrices.MatrixNorm

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem abs_trace_le_matrixNorm {m : ℕ} (X : Mat ℝ m) : |X.trace| ≤ nm X := by
  have h1 : |X.trace| ≤ ∑ i, |X i i| := by
    unfold Matrix.trace
    exact Finset.abs_sum_le_sum_abs _ _
  refine h1.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j => ‖X i j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)

theorem sub_sq_sub_cube_le_log_one_add {x : ℝ} (hx : |x| ≤ 1 / 2) :
    x - x ^ 2 / 2 - 2 * |x| ^ 3 ≤ Real.log (1 + x) := by
  have hx1 : |-x| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx1 2
  have e1 : (∑ i ∈ Finset.range 2, (-x) ^ (i + 1) / ((i : ℝ) + 1)) = -x + x ^ 2 / 2 := by
    norm_num [Finset.sum_range_succ]
  have e2 : (1 : ℝ) - -x = 1 + x := by ring
  rw [e1, e2, abs_neg] at h
  have hd : |x| ^ (2 + 1) / (1 - |x|) ≤ 2 * |x| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ |x| ^ 3 := by positivity
    norm_num
    nlinarith
  have := (abs_le.mp (h.trans hd)).1
  linarith

theorem trace_det_orthogonal_conj {m : ℕ} (u X : Mat ℝ m) (h1 : star u * u = 1) (h2 : u * star u = 1) :
    (u * X * star u).trace = X.trace ∧ (u * X * star u).det = X.det := by
  constructor
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  · rw [Matrix.det_mul, Matrix.det_mul, mul_comm u.det, mul_assoc, ← Matrix.det_mul, h2,
      Matrix.det_one, mul_one]


section
variable {m : ℕ}

theorem matrixInner_comm (a b : Mat ℝ m) : ip a b = ip b a := by
  unfold ip; rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem matrixInner_sub_right (a x y : Mat ℝ m) : ip a (x - y) = ip a x - ip a y := by
  unfold ip; rw [Matrix.mul_sub, Matrix.trace_sub]

theorem matrixInner_smul_snd (a x : Mat ℝ m) (c : ℝ) : ip a (c • x) = c * ip a x := by
  unfold ip; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem abs_matrixInner_le_matrixNorm_mul (a b : Mat ℝ m) : |ip a b| ≤ nm a * nm b := by
  unfold ip
  calc _ ≤ nm (aᵀ * b) := abs_trace_le_matrixNorm _
    _ ≤ nm aᵀ * nm b := matrixNorm_mul_le₄ _ _
    _ = nm a * nm b := by rw [matrixNorm_transpose]

theorem matrixInner_commutator_symm {Z : Mat ℝ m} (hZ : Zᵀ = Z) (x y : Mat ℝ m) :
    ip x (Z * y - y * Z) = ip (Z * x - x * Z) y := by
  unfold ip
  have h1 : (Z * x - x * Z)ᵀ = xᵀ * Z - Z * xᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hZ]
  rw [h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.mul_assoc Z xᵀ y, Matrix.trace_mul_comm Z (xᵀ * y)]
  simp only [Matrix.mul_assoc]

theorem matrixInner_conj_conj (s a b : Mat ℝ m) :
    ip (s * a * s⁻¹) (s * b * s⁻¹) = ip a (sᵀ * s * b * (sᵀ * s)⁻¹) := by
  unfold ip
  rw [Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
    Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (s⁻¹)ᵀ]
  simp only [Matrix.mul_assoc]

theorem matrixNorm_le_sq_mul_of_entry_le (X : Mat ℝ m) (K : ℝ) (h : ∀ i j, |X i j| ≤ K) : nm X ≤ m * m * K := by
  unfold nm
  calc ∑ i, ∑ j, ‖X i j‖ ≤ ∑ _i : Fin m, ∑ _j : Fin m, K :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [Real.norm_eq_abs]; exact h i j
    _ = m * m * K := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem abs_entry_le_one_of_orthonormal {d : ℕ} {e : Fin d → Mat ℝ m} (he : Orth e) (i : Fin d) (k l : Fin m) :
    |e i k l| ≤ 1 := by
  have h1 : ip (e i) (e i) = ∑ l, ∑ k, e i k l * e i k l := by
    simp [ip, Matrix.trace, Matrix.mul_apply]
  have h2 : e i k l * e i k l ≤ 1 := by
    calc e i k l * e i k l ≤ ∑ k', e i k' l * e i k' l :=
          Finset.single_le_sum (f := fun k' => e i k' l * e i k' l)
            (fun _ _ => mul_self_nonneg _) (Finset.mem_univ k)
      _ ≤ ∑ l', ∑ k', e i k' l' * e i k' l' :=
          Finset.single_le_sum (f := fun l' => ∑ k', e i k' l' * e i k' l')
            (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ l)
      _ = 1 := by rw [← h1, he i i, if_pos rfl]
  by_contra h
  push_neg at h
  nlinarith [abs_mul_abs_self (e i k l), abs_nonneg (e i k l)]

theorem matrixNorm_mul_three_le (X Y W : Mat ℝ m) : nm (X * Y * W) ≤ nm X * nm Y * nm W :=
  (matrixNorm_mul_le₄ _ _).trans (mul_le_mul_of_nonneg_right (matrixNorm_mul_le₄ _ _) (matrixNorm_nonneg₅ _))

theorem matrixNorm_mul_four_le (X Y W V : Mat ℝ m) : nm (X * Y * W * V) ≤ nm X * nm Y * nm W * nm V :=
  (matrixNorm_mul_le₄ _ _).trans (mul_le_mul_of_nonneg_right (matrixNorm_mul_three_le _ _ _) (matrixNorm_nonneg₅ _))

theorem matrixNorm_mul_five_le (X Y W V U : Mat ℝ m) :
    nm (X * Y * W * V * U) ≤ nm X * nm Y * nm W * nm V * nm U :=
  (matrixNorm_mul_le₄ _ _).trans (mul_le_mul_of_nonneg_right (matrixNorm_mul_four_le _ _ _ _) (matrixNorm_nonneg₅ _))

theorem conj_second_order_remainder_eq (Z b S S' : Mat ℝ m) :
    S * b * S' - b - (2 : ℝ) • (Z * b - b * Z) - (2 : ℝ) • (Z * (Z * b - b * Z) - (Z * b - b * Z) * Z)
      = (4 : ℝ) • (Z * b * Z * Z - Z * Z * b * Z + Z * Z * b * Z * Z)
        + (S - (1 + (2 : ℝ) • Z + (2 : ℝ) • (Z * Z))) * b * S'
        + (1 + (2 : ℝ) • Z + (2 : ℝ) • (Z * Z)) * b * (S' - (1 - (2 : ℝ) • Z + (2 : ℝ) • (Z * Z))) := by
  have h4 : ∀ X : Mat ℝ m, (4 : ℝ) • X = X + X + X + X := fun X => by
    rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]
  rw [h4]
  simp only [two_smul]
  noncomm_ring

theorem matrixNorm_second_order_approx_le (Z : Mat ℝ m) :
    nm (1 + (2 : ℝ) • Z + (2 : ℝ) • (Z * Z)) ≤ nm (1 : Mat ℝ m) + 2 * nm Z + 2 * nm Z ^ 2 ∧
    nm (1 - (2 : ℝ) • Z + (2 : ℝ) • (Z * Z)) ≤ nm (1 : Mat ℝ m) + 2 * nm Z + 2 * nm Z ^ 2 := by
  have h2 : ‖(2 : ℝ)‖ = 2 := by norm_num
  have a1 := nm_smul (2 : ℝ) Z
  have a2 := nm_smul (2 : ℝ) (Z * Z)
  have a3 := matrixNorm_mul_le₄ Z Z
  rw [h2] at a1 a2
  constructor
  · have b1 := nm_add (1 + (2 : ℝ) • Z) ((2 : ℝ) • (Z * Z))
    have b2 := nm_add (1 : Mat ℝ m) ((2 : ℝ) • Z)
    nlinarith
  · have b1 := nm_add (1 - (2 : ℝ) • Z) ((2 : ℝ) • (Z * Z))
    have b2 := matrixNorm_sub_le (1 : Mat ℝ m) ((2 : ℝ) • Z)
    nlinarith

theorem matrixNorm_conj_remainder_le (Z b S S' : Mat ℝ m) :
    nm ((4 : ℝ) • (Z * b * Z * Z - Z * Z * b * Z + Z * Z * b * Z * Z)
        + (S - (1 + (2 : ℝ) • Z + (2 : ℝ) • (Z * Z))) * b * S'
        + (1 + (2 : ℝ) • Z + (2 : ℝ) • (Z * Z)) * b * (S' - (1 - (2 : ℝ) • Z + (2 : ℝ) • (Z * Z))))
      ≤ 4 * (2 * nm Z ^ 3 * nm b + nm Z ^ 4 * nm b)
        + nm (S - (1 + (2 : ℝ) • Z + (2 : ℝ) • (Z * Z))) * nm b
          * (nm (S' - (1 - (2 : ℝ) • Z + (2 : ℝ) • (Z * Z)))
            + (nm (1 : Mat ℝ m) + 2 * nm Z + 2 * nm Z ^ 2))
        + (nm (1 : Mat ℝ m) + 2 * nm Z + 2 * nm Z ^ 2) * nm b
          * nm (S' - (1 - (2 : ℝ) • Z + (2 : ℝ) • (Z * Z))) := by
  obtain ⟨hM, hM'⟩ := matrixNorm_second_order_approx_le Z
  set M := (1 + (2 : ℝ) • Z + (2 : ℝ) • (Z * Z))
  set M' := (1 - (2 : ℝ) • Z + (2 : ℝ) • (Z * Z))
  set E := Z * b * Z * Z - Z * Z * b * Z + Z * Z * b * Z * Z
  have h4 : ‖(4 : ℝ)‖ = 4 := by norm_num
  have hE : nm E ≤ 2 * nm Z ^ 3 * nm b + nm Z ^ 4 * nm b := by
    have c1 := nm_add (Z * b * Z * Z - Z * Z * b * Z) (Z * Z * b * Z * Z)
    have c2 := matrixNorm_sub_le (Z * b * Z * Z) (Z * Z * b * Z)
    have c3 := matrixNorm_mul_four_le Z b Z Z
    have c4 := matrixNorm_mul_four_le Z Z b Z
    have c5 := matrixNorm_mul_five_le Z Z b Z Z
    have : nm E ≤ nm Z * nm b * nm Z * nm Z + nm Z * nm Z * nm b * nm Z
        + nm Z * nm Z * nm b * nm Z * nm Z := by linarith
    nlinarith
  have hS' : nm S' ≤ nm (S' - M') + (nm (1 : Mat ℝ m) + 2 * nm Z + 2 * nm Z ^ 2) := by
    have := nm_add (S' - M') M'
    rw [sub_add_cancel] at this
    linarith
  have d1 := nm_add ((4 : ℝ) • E + (S - M) * b * S') (M * b * (S' - M'))
  have d2 := nm_add ((4 : ℝ) • E) ((S - M) * b * S')
  have d3 := nm_smul (4 : ℝ) E
  rw [h4] at d3
  have d4 := matrixNorm_mul_three_le (S - M) b S'
  have d5 := matrixNorm_mul_three_le M b (S' - M')
  have d6 : nm (S - M) * nm b * nm S' ≤ nm (S - M) * nm b
      * (nm (S' - M') + (nm (1 : Mat ℝ m) + 2 * nm Z + 2 * nm Z ^ 2)) :=
    mul_le_mul_of_nonneg_left hS' (mul_nonneg (matrixNorm_nonneg₅ _) (matrixNorm_nonneg₅ _))
  have d7 : nm M * nm b * nm (S' - M') ≤ (nm (1 : Mat ℝ m) + 2 * nm Z + 2 * nm Z ^ 2) * nm b
      * nm (S' - M') :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (matrixNorm_nonneg₅ _)) (matrixNorm_nonneg₅ _)
  linarith

theorem remainder_polynomial_le_mul_cube {z p q nb N n1 A r : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ A * r) (hp0 : 0 ≤ p)
    (hp : p ≤ A * r ^ 3) (hq0 : 0 ≤ q) (hq : q ≤ A * r ^ 3) (hb0 : 0 ≤ nb) (hb : nb ≤ N)
    (hn1 : 0 ≤ n1) (hA : 0 ≤ A) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    4 * (2 * z ^ 3 * nb + z ^ 4 * nb) + p * nb * (q + (n1 + 2 * z + 2 * z ^ 2))
      + (n1 + 2 * z + 2 * z ^ 2) * nb * q
      ≤ N * (4 * (2 * A ^ 3 + A ^ 4) + A * (A + (n1 + 2 * A + 2 * A ^ 2))
        + (n1 + 2 * A + 2 * A ^ 2) * A) * r ^ 3 := by
  have hr3 : r ^ 3 ≤ 1 := pow_le_one₀ hr0 hr1
  have hz1 : z ≤ A := hz.trans (mul_le_of_le_one_right hA hr1)
  have hq1 : q ≤ A := hq.trans (mul_le_of_le_one_right hA hr3)
  have hz3 : z ^ 3 ≤ A ^ 3 * r ^ 3 := by rw [← mul_pow]; exact pow_le_pow_left₀ hz0 hz 3
  have hz4 : z ^ 4 ≤ A ^ 4 * r ^ 3 := by
    have : z ^ 4 = z ^ 3 * z := by ring
    rw [this]
    calc z ^ 3 * z ≤ (A ^ 3 * r ^ 3) * A := mul_le_mul hz3 hz1 hz0 (by positivity)
      _ = A ^ 4 * r ^ 3 := by ring
  have hN : 0 ≤ N := hb0.trans hb
  calc _ ≤ 4 * (2 * (A ^ 3 * r ^ 3) * N + (A ^ 4 * r ^ 3) * N)
        + (A * r ^ 3) * N * (A + (n1 + 2 * A + 2 * A ^ 2))
        + (n1 + 2 * A + 2 * A ^ 2) * N * (A * r ^ 3) := by gcongr
    _ = _ := by ring
end


end MumfordTateTateForms
