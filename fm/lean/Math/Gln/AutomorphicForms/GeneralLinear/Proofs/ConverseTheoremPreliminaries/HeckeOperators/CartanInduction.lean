import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.CuspFormCompleteness

open Matrix

namespace GeneralLinearForms.Proofs₂.CartanDecompositionByRank
variable {K : Type} [Field K] (O : ValuationSubring K)
variable {n p : Type} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

def U (X : Matrix n n K) : Prop :=
  ∃ Y : Matrix n n K, (∀ i j, X i j ∈ O) ∧ (∀ i j, Y i j ∈ O) ∧ X * Y = 1 ∧ Y * X = 1

theorem int_mul {X Y : Matrix n n K} (hX : ∀ i j, X i j ∈ O) (hY : ∀ i j, Y i j ∈ O) :
    ∀ i j, (X * Y) i j ∈ O := fun i j => by
  rw [mul_apply]; exact sum_mem fun c _ => mul_mem (hX i c) (hY c j)

theorem int_one : ∀ i j, (1 : Matrix n n K) i j ∈ O := fun i j => by
  rw [one_apply]; split_ifs
  exacts [one_mem _, zero_mem _]

theorem U_one : U O (1 : Matrix n n K) := ⟨1, int_one O, int_one O, by simp, by simp⟩

theorem U_mul {X Y : Matrix n n K} (hX : U O X) (hY : U O Y) : U O (X * Y) := by
  obtain ⟨X', a, b, c, d⟩ := hX
  obtain ⟨Y', e, f, g, h⟩ := hY
  refine ⟨Y' * X', int_mul O a e, int_mul O f b, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y, g, Matrix.one_mul, c]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc X', d, Matrix.one_mul, h]

theorem U_prod (l : List (Matrix n n K)) (h : ∀ X ∈ l, U O X) : U O l.prod := by
  induction l with
  | nil => exact U_one O
  | cons a l ih =>
    rw [List.prod_cons]
    exact U_mul O (h a (by simp)) (ih fun X hX => h X (by simp [hX]))

theorem int_tr (i j : n) (c : K) (hc : c ∈ O) : ∀ a b, transvection i j c a b ∈ O := fun a b => by
  rw [transvection, Matrix.add_apply, single_apply]
  refine add_mem (int_one O a b) ?_
  split_ifs
  exacts [hc, zero_mem _]

theorem U_tr (i j : n) (h : i ≠ j) (c : K) (hc : c ∈ O) : U O (transvection i j c) :=
  ⟨transvection i j (-c), int_tr O i j c hc, int_tr O i j _ (neg_mem hc),
    by rw [transvection_mul_transvection_same (h := h), add_neg_cancel, transvection_zero],
    by rw [transvection_mul_transvection_same (h := h), neg_add_cancel, transvection_zero]⟩

theorem U_perm (σ τ : n ≃ n) : U O ((1 : Matrix n n K).submatrix σ τ) :=
  ⟨(1 : Matrix n n K).submatrix τ σ, fun i j => int_one O _ _, fun i j => int_one O _ _,
    by rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_one_equiv],
    by rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_one_equiv]⟩

theorem perm_mul (σ τ : n ≃ n) (M : Matrix n n K) :
    (1 : Matrix n n K).submatrix σ (Equiv.refl n) * M * (1 : Matrix n n K).submatrix (Equiv.refl n) τ
      = M.submatrix σ τ := by
  have h : M = M.submatrix (Equiv.refl n) (Equiv.refl n) := rfl
  conv_lhs => rw [h]
  rw [submatrix_mul_equiv, submatrix_mul_equiv, Matrix.one_mul, Matrix.mul_one]

theorem U_blk {X : Matrix n n K} (hX : U O X) : U O (fromBlocks X 0 0 (1 : Matrix Unit Unit K)) := by
  obtain ⟨Y, a, b, c, d⟩ := hX
  refine ⟨fromBlocks Y 0 0 1, ?_, ?_, by simp [fromBlocks_multiply, c], by simp [fromBlocks_multiply, d]⟩
  · rintro (i | i) (j | j)
    · exact a i j
    · exact zero_mem _
    · exact zero_mem _
    · exact int_one O i j
  · rintro (i | i) (j | j)
    · exact b i j
    · exact zero_mem _
    · exact zero_mem _
    · exact int_one O i j

theorem U_re (e : n ≃ p) {X : Matrix n n K} (hX : U O X) : U O (X.submatrix e.symm e.symm) := by
  obtain ⟨Y, a, b, c, d⟩ := hX
  exact ⟨Y.submatrix e.symm e.symm, fun i j => a _ _, fun i j => b _ _,
    by rw [submatrix_mul_equiv, c, submatrix_one_equiv], by rw [submatrix_mul_equiv, d, submatrix_one_equiv]⟩

def CartanDecomposition (n : Type) [Fintype n] [DecidableEq n] : Prop := ∀ M : Matrix n n K,
  ∃ (L R : Matrix n n K) (D : n → K), U O L ∧ U O R ∧ L * M * R = diagonal D

theorem car_of_equiv (e : n ≃ p) (h : CartanDecomposition O n) : CartanDecomposition O p := fun M => by
  obtain ⟨L, R, D, hL, hR, h⟩ := h (M.submatrix e e)
  refine ⟨_, _, D ∘ e.symm, U_re O e hL, U_re O e hR, ?_⟩
  have hM : M = (M.submatrix e e).submatrix e.symm e.symm := by simp
  conv_lhs => rw [hM]
  rw [submatrix_mul_equiv, submatrix_mul_equiv, h, submatrix_diagonal_equiv]

open Pivot Sum in
theorem car_sum_unit_of_car {r : ℕ} (IH : CartanDecomposition O (Fin r)) : CartanDecomposition O (Fin r ⊕ Unit) := fun M => by
  obtain ⟨⟨a, b⟩, -, hab⟩ := Finset.exists_max_image
    (Finset.univ : Finset ((Fin r ⊕ Unit) × (Fin r ⊕ Unit))) (fun q => O.valuation (M q.1 q.2))
    ⟨(inr (), inr ()), Finset.mem_univ _⟩
  by_cases h0 : M a b = 0
  · have : M = 0 := by
      ext i j
      have := hab (i, j) (Finset.mem_univ _)
      simpa [h0] using this
    exact ⟨1, 1, 0, U_one O, U_one O, by simp [this]⟩
  set σ := Equiv.swap a (inr ()) with hσ
  set τ := Equiv.swap b (inr ()) with hτ
  set M' := M.submatrix σ τ with hM'
  have e1 : M' (inr ()) (inr ()) = M a b := by simp [hM', hσ, hτ]
  have hdiv : ∀ i j, M' i j / M' (inr ()) (inr ()) ∈ O := by
    intro i j
    rw [← O.valuation_le_one_iff, map_div₀, e1]
    exact div_le_one_of_le₀ (hab (σ i, τ j) (Finset.mem_univ _)) zero_le'
  have hC : U O (listTransvecCol M').prod := U_prod O _ (by
    intro X hX
    rw [listTransvecCol, List.mem_ofFn] at hX
    obtain ⟨i, rfl⟩ := hX
    exact U_tr O _ _ (by simp) _ (by rw [neg_div]; exact neg_mem (hdiv _ _)))
  have hR : U O (listTransvecRow M').prod := U_prod O _ (by
    intro X hX
    rw [listTransvecRow, List.mem_ofFn] at hX
    obtain ⟨i, rfl⟩ := hX
    exact U_tr O _ _ (by simp) _ (by rw [neg_div]; exact neg_mem (hdiv _ _)))
  have h2 := isTwoBlockDiagonal_listTransvecCol_mul_mul_listTransvecRow M' (by rw [e1]; exact h0)
  set M2 := (listTransvecCol M').prod * M' * (listTransvecRow M').prod with hM2
  obtain ⟨L₀, R₀, D₀, hL₀, hR₀, h⟩ := IH M2.toBlocks₁₁
  refine ⟨fromBlocks L₀ 0 0 1 * ((listTransvecCol M').prod * (1 : Matrix _ _ K).submatrix σ (Equiv.refl _)),
    (1 : Matrix _ _ K).submatrix (Equiv.refl _) τ * (listTransvecRow M').prod * fromBlocks R₀ 0 0 1,
    Sum.elim D₀ fun _ => M2 (inr ()) (inr ()), U_mul O (U_blk O hL₀) (U_mul O hC (U_perm O _ _)),
    U_mul O (U_mul O (U_perm O _ _) hR) (U_blk O hR₀), ?_⟩
  have e2 : fromBlocks L₀ 0 0 1 * ((listTransvecCol M').prod * (1 : Matrix _ _ K).submatrix σ (Equiv.refl _)) * M *
      ((1 : Matrix _ _ K).submatrix (Equiv.refl _) τ * (listTransvecRow M').prod * fromBlocks R₀ 0 0 1)
      = fromBlocks L₀ 0 0 1 * M2 * fromBlocks R₀ 0 0 1 := by
    rw [hM2, hM', ← perm_mul]; simp only [Matrix.mul_assoc]
  have e3 : M2 = fromBlocks M2.toBlocks₁₁ 0 0 (diagonal fun _ => M2 (inr ()) (inr ())) := by
    conv_lhs => rw [← fromBlocks_toBlocks M2, h2.1, h2.2]
    rfl
  rw [e2, e3]
  simp [fromBlocks_multiply, h]

theorem car_fin_holds (r : ℕ) : CartanDecomposition O (Fin r) := by
  induction r with
  | zero => exact fun M => ⟨1, 1, 0, U_one O, U_one O, Subsingleton.elim _ _⟩
  | succ r ih =>
    exact car_of_equiv O ((Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv)
      (car_sum_unit_of_car O ih)

end GeneralLinearForms.Proofs₂.CartanDecompositionByRank
