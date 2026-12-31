import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixSubalgebras.CentralPart

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {d : ℕ}

section lmC26
variable {m : ℕ}

theorem frobeniusInner_eq_sum₂ (A B : Mat ℝ m) : ip A B = ∑ k, ∑ l, A k l * B k l := by
  simp only [ip, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem frobeniusInner_comm₂ (A B : Mat ℝ m) : ip A B = ip B A := by
  simp only [frobeniusInner_eq_sum₂, mul_comm]

theorem frobeniusInner_sub_right (A B C : Mat ℝ m) : ip A (B - C) = ip A B - ip A C := by
  simp only [frobeniusInner_eq_sum₂, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem frobeniusInner_sub_left (A B C : Mat ℝ m) : ip (A - B) C = ip A C - ip B C := by
  rw [frobeniusInner_comm₂, frobeniusInner_sub_right, frobeniusInner_comm₂ C A, frobeniusInner_comm₂ C B]

theorem frobeniusInner_smul_right (A B : Mat ℝ m) (c : ℝ) : ip A (c • B) = c * ip A B := by
  simp only [ip, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem frobeniusInner_smul_left (A B : Mat ℝ m) (c : ℝ) : ip (c • A) B = c * ip A B := by
  rw [frobeniusInner_comm₂, frobeniusInner_smul_right, frobeniusInner_comm₂]

theorem frobeniusInner_sum_right (A : Mat ℝ m) (B : Fin d → Mat ℝ m) :
    ip A (∑ j, B j) = ∑ j, ip A (B j) := by
  simp only [ip, Matrix.mul_sum, Matrix.trace_sum]

theorem frobeniusInner_self_nonneg (A : Mat ℝ m) : 0 ≤ ip A A := by
  rw [frobeniusInner_eq_sum₂]
  exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => mul_self_nonneg _

theorem eq_zero_of_frobeniusInner_self_eq_zero {A : Mat ℝ m} (h : ip A A = 0) : A = 0 := by
  rw [frobeniusInner_eq_sum₂] at h
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    Finset.sum_nonneg fun l _ => mul_self_nonneg (A k l)).1 h
  ext k l
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_self_nonneg (A k l)).1
    (h1 k (Finset.mem_univ _)) l (Finset.mem_univ _)
  simpa using mul_self_eq_zero.1 h2

theorem matrix_inner_cauchy_schwarz (A B : Mat ℝ m) : ip A B ^ 2 ≤ ip A A * ip B B := by
  have key := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin m))
    (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  simp only [Fintype.sum_prod_type] at key
  rw [frobeniusInner_eq_sum₂, frobeniusInner_eq_sum₂, frobeniusInner_eq_sum₂]
  simpa only [pow_two] using key

theorem frobeniusInner_transpose_left (A B : Mat ℝ m) : ip Aᵀ B = (A * B).trace := by
  rw [ip, transpose_transpose]

theorem frobeniusInner_transpose_right (A B : Mat ℝ m) : ip A Bᵀ = (A * B).trace := by
  rw [ip, ← transpose_mul, trace_transpose, trace_mul_comm]

theorem frobeniusInner_transpose_transpose (A B : Mat ℝ m) : ip Aᵀ Bᵀ = ip A B := by
  rw [frobeniusInner_transpose_right]; rfl

theorem frobeniusInner_orthonormal_sum_smul {e : Fin d → Mat ℝ m} (h : Orth e) (c : Fin d → ℝ) (j : Fin d) :
    ip (e j) (∑ i, c i • e i) = c j := by
  rw [frobeniusInner_sum_right]
  simp only [frobeniusInner_smul_right, h j, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

theorem orthonormal_matrix_expansion {e : Fin d → Mat ℝ m} (h : Orth e) {v : Mat ℝ m} (hv : v ∈ lin e) :
    v = ∑ j, ip (e j) v • e j := by
  unfold lin at hv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  simp only [frobeniusInner_orthonormal_sum_smul h]

theorem matrix_bessel_identity {e : Fin d → Mat ℝ m} (h : Orth e) (v : Mat ℝ m) :
    ip (v - ∑ j, ip (e j) v • e j) (v - ∑ j, ip (e j) v • e j) = ip v v - ∑ j, ip (e j) v ^ 2 := by
  have h1 : ∀ k, ip (e k) (∑ j, ip (e j) v • e j) = ip (e k) v :=
    fun k => frobeniusInner_orthonormal_sum_smul h (fun j => ip (e j) v) k
  have h2 : ip v (∑ j, ip (e j) v • e j) = ∑ j, ip (e j) v ^ 2 := by
    rw [frobeniusInner_sum_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [frobeniusInner_smul_right, frobeniusInner_comm₂ v, sq]
  have h3 : ip (∑ j, ip (e j) v • e j) (∑ j, ip (e j) v • e j) = ∑ j, ip (e j) v ^ 2 := by
    rw [frobeniusInner_sum_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [frobeniusInner_smul_right, frobeniusInner_comm₂ _ (e j), h1, sq]
  rw [frobeniusInner_sub_left, frobeniusInner_sub_right, frobeniusInner_sub_right,
    frobeniusInner_comm₂ (∑ j, ip (e j) v • e j) v, h2, h3]
  ring

theorem matrix_bessel_inequality {e : Fin d → Mat ℝ m} (h : Orth e) (v : Mat ℝ m) :
    ∑ j, ip (e j) v ^ 2 ≤ ip v v := by
  have := frobeniusInner_self_nonneg (v - ∑ j, ip (e j) v • e j)
  rw [matrix_bessel_identity h] at this
  linarith

theorem matrix_bessel_eq_iff_mem_span {e : Fin d → Mat ℝ m} (h : Orth e) (v : Mat ℝ m) :
    ip v v - ∑ j, ip (e j) v ^ 2 = 0 ↔ v ∈ lin e := by
  rw [← matrix_bessel_identity h]
  constructor
  · intro h0
    have := eq_zero_of_frobeniusInner_self_eq_zero h0
    rw [sub_eq_zero] at this
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro hv
    rw [← orthonormal_matrix_expansion h hv, sub_self]
    simp [frobeniusInner_eq_sum₂]

theorem normalises_span_iff (e : Fin d → Mat ℝ m) (Z : Mat ℝ m) :
    Nrm (lin e) Z ↔ ∀ i, Z * e i - e i * Z ∈ lin e := by
  constructor
  · intro hN i
    exact hN _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro hi X hX
    unfold lin at hX
    induction hX using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hi i
    | zero => simp
    | add x y _ _ hx hy =>
      convert add_mem hx hy using 1
      rw [Matrix.mul_add, Matrix.add_mul]; abel
    | smul c x _ hx =>
      convert Submodule.smul_mem _ c hx using 1
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

theorem orthonormal_matrix_entry_le_one {e : Fin d → Mat ℝ m} (h : Orth e) (i : Fin d) (k l : Fin m) :
    |e i k l| ≤ 1 := by
  have h1 : ip (e i) (e i) = 1 := by simpa using h i i
  rw [frobeniusInner_eq_sum₂] at h1
  have : e i k l * e i k l ≤ 1 := by
    rw [← h1]
    exact (Finset.single_le_sum (f := fun l => e i k l * e i k l)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun k => ∑ l, e i k l * e i k l)
        (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ k))
  exact abs_le_one_iff_mul_self_le_one.2 this

theorem quadraticForm_matrix_smul (e : Fin d → Mat ℝ m) (c : ℝ) (Z : Mat ℝ m) :
    AdjointOffFrameNormSq e (c • Z) = c ^ 2 * AdjointOffFrameNormSq e Z := by
  have hc : ∀ A : Mat ℝ m, c • Z * A - A * (c • Z) = c • (Z * A - A * Z) := fun A => by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  simp only [AdjointOffFrameNormSq, hc, frobeniusInner_smul_left, frobeniusInner_smul_right, mul_sub, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem symmetrisation_smul (c : ℝ) (X : Mat ℝ m) : sym (c • X) = c • sym X := by
  rw [sym, sym, transpose_smul, ← smul_add, smul_comm]

theorem symmetrisation_add (X Y : Mat ℝ m) : sym (X + Y) = sym X + sym Y := by
  rw [sym, sym, sym, transpose_add, ← smul_add]
  congr 1; abel

theorem symmetrisation_zero : sym (0 : Mat ℝ m) = 0 := by
  simp [sym]

theorem normalises_zero (L : Submodule ℝ (Mat ℝ m)) : Nrm L 0 := by
  intro X _; simp

theorem normalises_add {L : Submodule ℝ (Mat ℝ m)} {A B : Mat ℝ m} (hA : Nrm L A) (hB : Nrm L B) :
    Nrm L (A + B) := by
  intro X hX
  convert add_mem (hA X hX) (hB X hX) using 1
  rw [Matrix.add_mul, Matrix.mul_add]; abel

theorem normalises_smul {L : Submodule ℝ (Mat ℝ m)} {A : Mat ℝ m} (c : ℝ) (hA : Nrm L A) :
    Nrm L (c • A) := by
  intro X hX
  convert Submodule.smul_mem L c (hA X hX) using 1
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem commutator_mem_of_mem_span (L : Submodule ℝ (Mat ℝ m)) (s : Set (Mat ℝ m))
    (h : ∀ x ∈ s, ∀ y ∈ s, x * y - y * x ∈ L) :
    ∀ X ∈ Submodule.span ℝ s, ∀ Y ∈ Submodule.span ℝ s, X * Y - Y * X ∈ L := by
  intro X hX
  induction hX using Submodule.span_induction with
  | mem x hx =>
    intro Y hY
    induction hY using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simp
    | add y z _ _ hy hz =>
      convert add_mem hy hz using 1
      rw [Matrix.mul_add, Matrix.add_mul]; abel
    | smul c y _ hy =>
      convert Submodule.smul_mem L c hy using 1
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  | zero => intro Y _; simp
  | add x z _ _ hx hz =>
    intro Y hY
    convert add_mem (hx Y hY) (hz Y hY) using 1
    rw [Matrix.mul_add, Matrix.add_mul]; abel
  | smul c x _ hx =>
    intro Y hY
    convert Submodule.smul_mem L c (hx Y hY) using 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem entryNorm_inv_smul_orthonormal_le_one {e : Fin d → Mat ℝ m} (h : Orth e) (i : Fin d) :
    nm ((((m : ℝ) ^ 2 + 1)⁻¹) • e i) ≤ 1 := by
  have hb := orthonormal_matrix_entry_le_one h i
  have hs : (0 : ℝ) < ((m : ℝ) ^ 2 + 1)⁻¹ := by positivity
  unfold nm
  calc ∑ k, ∑ l, ‖((((m : ℝ) ^ 2 + 1)⁻¹) • e i) k l‖
      ≤ ∑ _k : Fin m, ∑ _l : Fin m, ((m : ℝ) ^ 2 + 1)⁻¹ := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
        rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hs]
        exact mul_le_of_le_one_right hs.le (hb k l)
    _ = (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 + 1)⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith

theorem orthonormal_frame_quadratic_form {e : Fin d → Mat ℝ m} (h : Orth e) (x : Fin d → ℝ) :
    (x ⬝ᵥ ((of fun i j => (e i * e j).trace) *ᵥ x)) ^ 2 ≤ (x ⬝ᵥ x) ^ 2 := by
  have hu : ip (∑ i, x i • e i) (∑ i, x i • e i) = x ⬝ᵥ x := by
    rw [frobeniusInner_sum_right]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [frobeniusInner_smul_right, frobeniusInner_comm₂ _ (e j), frobeniusInner_orthonormal_sum_smul h]
  have hq : x ⬝ᵥ ((of fun i j => (e i * e j).trace) *ᵥ x)
      = ip (∑ i, x i • e i)ᵀ (∑ i, x i • e i) := by
    rw [frobeniusInner_transpose_left]
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul, dotProduct, mulVec, of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [trace_mul_comm (e j) (e i)]; ring
  rw [hq, ← hu]
  have := matrix_inner_cauchy_schwarz (∑ i, x i • e i)ᵀ (∑ i, x i • e i)
  rw [frobeniusInner_transpose_transpose] at this
  exact this.trans_eq (sq _).symm

end lmC26

end MumfordTateTateForms
