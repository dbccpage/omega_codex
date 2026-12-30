import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.StabiliserChart.CurveBound

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

section lmC51W3

theorem list_prod_matrix_eq_one {ι : Type} {E : Type} (F : ι → E → Mat ℂ n) {x : E} (l : List ι)
    (h1 : ∀ a ∈ l, F a x = 1) : (l.map fun a => F a x).prod = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, h1 a (List.mem_cons.2 (Or.inl rfl)),
      ih fun b hb => h1 b (List.mem_cons.2 (Or.inr hb)), one_mul]

theorem hasStrictFDerivAt_list_prod_matrix_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type}
    (F : ι → E → Mat ℂ n) (D : ι → Fin n → Fin n → (E →L[ℂ] ℂ)) {x : E} (l : List ι)
    (h1 : ∀ a ∈ l, F a x = 1)
    (hd : ∀ a ∈ l, ∀ i j, HasStrictFDerivAt (fun z => F a z i j) (D a i j) x) (i j : Fin n) :
    HasStrictFDerivAt (fun z => (l.map fun a => F a z).prod i j) ((l.map fun a => D a i j).sum) x := by
  induction l generalizing i j with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil]
    exact hasStrictFDerivAt_const _ _
  | cons a l ih =>
    have h1' : ∀ b ∈ l, F b x = 1 := fun b hb => h1 b (List.mem_cons.2 (Or.inr hb))
    have hd' : ∀ b ∈ l, ∀ i j, HasStrictFDerivAt (fun z => F b z i j) (D b i j) x :=
      fun b hb => hd b (List.mem_cons.2 (Or.inr hb))
    have hl1 := list_prod_matrix_eq_one F l h1'
    have hf : (fun z => ((a :: l).map fun b => F b z).prod i j)
        = fun z => ∑ k, F a z i k * (l.map fun b => F b z).prod k j := by
      funext z
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    rw [hf]
    refine (HasStrictFDerivAt.fun_sum (u := Finset.univ)
      (A := fun k z => F a z i k * (l.map fun b => F b z).prod k j)
      (A' := fun k => F a x i k • (l.map fun b => D b k j).sum
        + (l.map fun b => F b x).prod k j • D a i k)
      fun k _ => (hd a (List.mem_cons.2 (Or.inl rfl)) i k).mul (ih h1' hd' k j)).congr_fderiv ?_
    rw [h1 a (List.mem_cons.2 (Or.inl rfl)), hl1, List.map_cons, List.sum_cons]
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact add_comm _ _

theorem differentiableAt_list_prod_matrix_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type}
    (F : ι → E → Mat ℂ n) {x : E} (l : List ι)
    (hd : ∀ a ∈ l, ∀ i j, DifferentiableAt ℂ (fun z => F a z i j) x) (i j : Fin n) :
    DifferentiableAt ℂ (fun z => (l.map fun a => F a z).prod i j) x := by
  induction l generalizing i j with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact differentiableAt_const _
  | cons a l ih =>
    have hd' : ∀ b ∈ l, ∀ i j, DifferentiableAt ℂ (fun z => F b z i j) x :=
      fun b hb => hd b (List.mem_cons.2 (Or.inr hb))
    have hf : (fun z => ((a :: l).map fun b => F b z).prod i j)
        = fun z => ∑ k, F a z i k * (l.map fun b => F b z).prod k j := by
      funext z
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    rw [hf]
    exact DifferentiableAt.fun_sum fun k _ =>
      (hd a (List.mem_cons.2 (Or.inl rfl)) i k).mul (ih hd' k j)

theorem list_prod_mem_tensorStabiliser {S J : Type} [Field S] [Fintype J] [DecidableEq J]
    {W : Submodule S (Ten S J (g + g))} (l : List (Mat S (g + g)))
    (h : ∀ A ∈ l, A ∈ stabG W) : l.prod ∈ stabG W := by
  induction l with
  | nil => exact one_mem_stabilizerGroup
  | cons a l ih =>
    rw [List.prod_cons]
    exact mul_mem_stabilizerGroup (h a (List.mem_cons.2 (Or.inl rfl))) (ih fun b hb => h b (List.mem_cons.2 (Or.inr hb)))

theorem den_one_one_matrix : Den 1 (1 : Mat ℚ n) := by
  refine ⟨one_ne_zero, 1, ?_⟩
  ext i j
  simp [zq, Matrix.one_apply]

theorem den_list_prod {ι : Type} (T : ι → Mat ℚ n) (e : ι → ℕ) (l : List ι)
    (h : ∀ a ∈ l, Den (e a) (T a)) : Den (l.map e).prod (l.map T).prod := by
  induction l with
  | nil => exact den_one_one_matrix
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact (h a (List.mem_cons.2 (Or.inl rfl))).mul (ih fun b hb => h b (List.mem_cons.2 (Or.inr hb)))

theorem matrixNorm_list_prod_sub_one_le (l : List (Mat ℂ n)) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1)
    (h : ∀ A ∈ l, nm (A - 1) ≤ r) :
    nm (l.prod - 1) ≤ r * ((nm (1 : Mat ℂ n) + 1) * 3 ^ l.length) := by
  have hn1 := matrixNorm_nonneg₅ (1 : Mat ℂ n)
  induction l with
  | nil =>
    rw [List.prod_nil, sub_self, eq_zero_of_nm_eq_zero.2 rfl]
    positivity
  | cons A l ih =>
    have hA := h A (List.mem_cons.2 (Or.inl rfl))
    have hB := ih fun b hb => h b (List.mem_cons.2 (Or.inr hb))
    set B := l.prod
    set Q := (nm (1 : Mat ℂ n) + 1) * 3 ^ l.length
    have hQ : nm (1 : Mat ℂ n) ≤ Q := by
      have : (1 : ℝ) ≤ 3 ^ l.length := one_le_pow₀ (by norm_num)
      nlinarith
    have hu0 := matrixNorm_nonneg₅ (B - 1)
    have e1 : A * B - 1 = (A - 1) * B + (B - 1) := by noncomm_ring
    have hBn : nm B ≤ nm (1 : Mat ℂ n) + nm (B - 1) := by
      have := nm_add (1 : Mat ℂ n) (B - 1)
      rwa [add_sub_cancel] at this
    have hA0 := matrixNorm_nonneg₅ (A - 1)
    rw [List.prod_cons, e1, List.length_cons, pow_succ]
    calc nm ((A - 1) * B + (B - 1)) ≤ nm ((A - 1) * B) + nm (B - 1) := nm_add _ _
      _ ≤ nm (A - 1) * nm B + nm (B - 1) := by linarith [matrixNorm_mul_le₄ (A - 1) B]
      _ ≤ r * (nm (1 : Mat ℂ n) + nm (B - 1)) + nm (B - 1) := by
          have := mul_le_mul hA hBn (matrixNorm_nonneg₅ B) hr0
          linarith
      _ ≤ r * ((nm (1 : Mat ℂ n) + 1) * (3 ^ l.length * 3)) := by
          have h2 : r * nm (B - 1) ≤ nm (B - 1) := by nlinarith
          have h3 : r * nm (1 : Mat ℂ n) ≤ r * Q := mul_le_mul_of_nonneg_left hQ hr0
          have h4 : r * ((nm (1 : Mat ℂ n) + 1) * (3 ^ l.length * 3)) = 3 * (r * Q) := by
            simp only [Q]; ring
          rw [h4]
          nlinarith

end lmC51W3

end MumfordTateTateForms
