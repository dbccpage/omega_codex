import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.VolumeBound

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

theorem two_mul_add_one_le_five_mul (N u : ℝ) (h1 : N < u + 1) (h2 : 1 ≤ u) : N + 1 + N ≤ 5 * u := by
  linarith

theorem frobeniusInner_sum_smul (A : Mat ℝ n) (c : Fin d → ℝ) (B : Fin d → Mat ℝ n) :
    ip A (∑ j, c j • B j) = ∑ j, c j * ip A (B j) := by
  simp only [ip, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]

theorem frobeniusInner_sub (A Z Z' : Mat ℝ n) : ip A (Z - Z') = ip A Z - ip A Z' := by
  simp only [ip, Matrix.mul_sub, Matrix.trace_sub]

theorem frobeniusInner_eq_sum_columns (A B : Mat ℝ n) : ip A B = ∑ i, ∑ j, A j i * B j i := by
  simp [ip, Matrix.trace, Matrix.mul_apply]

theorem abs_entry_le_one_of_unit_matrix_norm {X : Mat ℝ n} (h : ip X X = 1) (a b : Fin n) : |X a b| ≤ 1 := by
  rw [frobeniusInner_eq_sum_columns] at h
  have h1 : X a b * X a b ≤ ∑ j, X j b * X j b :=
    Finset.single_le_sum (f := fun j => X j b * X j b) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ a)
  have h2 : ∑ j, X j b * X j b ≤ ∑ i, ∑ j, X j i * X j i :=
    Finset.single_le_sum (f := fun i => ∑ j, X j i * X j i)
      (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _) (Finset.mem_univ b)
  have h3 : |X a b| * |X a b| ≤ 1 := by
    rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]; linarith
  nlinarith [abs_nonneg (X a b)]

theorem abs_frobeniusInner_le_entryNorm {E Z : Mat ℝ n} (hE : ∀ a b, |E a b| ≤ 1) : |ip E Z| ≤ nm Z := by
  rw [frobeniusInner_eq_sum_columns]
  calc |∑ i, ∑ j, E j i * Z j i| ≤ ∑ i, |∑ j, E j i * Z j i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |E j i * Z j i| := Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, ‖Z j i‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (hE j i)
    _ = nm Z := by unfold nm; rw [Finset.sum_comm]

theorem entryNorm_le_of_abs_entry_le_one {E : Mat ℝ n} (hE : ∀ a b, |E a b| ≤ 1) : nm E ≤ (n : ℝ) * n := by
  have h : nm E ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      rw [Real.norm_eq_abs]; exact hE i j
  simpa using h

theorem entryNorm_neg_real (X : Mat ℝ n) : nm (-X) = nm X := by
  simp [nm]

theorem entryNorm_sum_le (f : Fin d → Mat ℝ n) : nm (∑ i, f i) ≤ ∑ i, nm (f i) := by
  classical
  have key : ∀ s : Finset (Fin d), nm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nm (f i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [nm]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (nm_add _ _).trans (by linarith)
  exact key Finset.univ

theorem eq_sum_orthonormal_coordinates {e : Fin d → Mat ℝ n} (he : Orth e) {Z : Mat ℝ n} (hZ : Z ∈ lin e) :
    Z = ∑ i, ip (e i) Z • e i := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hZ
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [frobeniusInner_sum_smul]
  simp [he i, Finset.sum_ite_eq]

theorem entryNorm_le_of_coordinates_le {e : Fin d → Mat ℝ n} (he : Orth e) {Z : Mat ℝ n} (hZ : Z ∈ lin e)
    {t : ℝ} (ht : ∀ i, |ip (e i) Z| ≤ t) : nm Z ≤ d * ((n : ℝ) * n) * t := by
  have hent : ∀ i a b, |e i a b| ≤ 1 := fun i =>
    abs_entry_le_one_of_unit_matrix_norm (X := e i) (by simpa using he i i)
  rw [eq_sum_orthonormal_coordinates he hZ]
  calc nm (∑ i, ip (e i) Z • e i) ≤ ∑ i, nm (ip (e i) Z • e i) := entryNorm_sum_le _
    _ ≤ ∑ _i : Fin d, t * ((n : ℝ) * n) := by
        refine Finset.sum_le_sum fun i _ => (nm_smul _ _).trans ?_
        rw [Real.norm_eq_abs]
        exact mul_le_mul (ht i) (entryNorm_le_of_abs_entry_le_one (hent i)) (matrixNorm_nonneg₅ _)
          ((abs_nonneg _).trans (ht i))
    _ = d * ((n : ℝ) * n) * t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end MumfordTateTateForms
