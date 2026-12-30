import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.LowerPowers
open Matrix Finset
open LanglandsGroupTheory.Statement (symmetric exterior)
open LanglandsGroupTheory.Forms (tensorPower)
open Equiv (Perm)
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Cuspidal
open GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Twisted
namespace SelfTwistInvariantForms
open Ten
variable {k n : ℕ} {b : Bool}
theorem hodge_apply (s t) : hodge k s t = ((1 : ComplexSquareMatrix₅ (k + k)).submatrix finSumFinEquiv (Sum.elim s t)).det := by
  rw [hodge, of_apply, ← det_submatrix_equiv_self finSumFinEquiv, submatrix_submatrix]
  congr 2
  ext1 x; cases x <;> simp [-Fin.natAdd_eq_addNat]
theorem hodge_comp (σ τ : Perm (Fin k)) (s t) : hodge k (s ∘ σ) (t ∘ τ) = sg false σ * sg false τ * hodge k s t := by
  have := det_permute' (σ.sumCongr τ) ((1 : ComplexSquareMatrix₅ (k + k)).submatrix finSumFinEquiv (Sum.elim s t))
  rw [hodge_apply, hodge_apply]
  convert this using 2
  · ext x y; cases y <;> rfl
  · simp [sg]
theorem proj_hodge : proj false k _ * hodge k * proj false k _ = hodge k := by
  rw [proj_mul_of, mul_proj_of] <;> intro σ <;> ext s t
  · exact (mul_slot _ σ s t).trans (by simpa using hodge_comp 1 σ s t)
  · exact (slot_mul _ σ s t).trans ((hodge_comp σ⁻¹ 1 s t).trans (by simp))
theorem sum_det (Y : ComplexSquareMatrix₅ n) : ∑ w : Fin n → Fin n, (∏ i, Y i (w i)) * ((1 : ComplexSquareMatrix₅ n).submatrix id w).det = Y.det := by
  rw [← det_transpose Y]
  simp only [det_apply', mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  simp only [mul_left_comm (∏ i, Y i _), ← mul_sum, ← prod_mul_distrib, submatrix_apply]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun i a => Y i a * (1 : ComplexSquareMatrix₅ n) (id (σ i)) a]
  simp [one_apply]
theorem tensorPower_mul_hodge_mul_transpose (X : ComplexSquareMatrix₅ (k + k)) : tensorPower k X * hodge k * (tensorPower k X)ᵀ = X.det • hodge k := by
  ext s t
  have e : X.submatrix (Fin.append s t) id = ((1 : ComplexSquareMatrix₅ (k + k)).submatrix id (Fin.append s t))ᵀ * X := by
    ext i j; simp [mul_apply, one_apply]
  have := sum_det (X.submatrix (Fin.append s t) id)
  rw [← (Fin.appendEquiv k k).sum_comp, Fintype.sum_prod_type, sum_comm] at this
  rw [Matrix.smul_apply, smul_eq_mul, mul_comm, hodge, of_apply, ← det_transpose, ← det_mul, ← e, ← this]
  simp only [mul_apply, sum_mul, transpose_apply, tensorPower_apply, of_apply, Fin.prod_univ_add, submatrix_apply, id]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  rw [mul_right_comm]
  simp [-Fin.natAdd_eq_addNat]; exact .inl rfl
theorem hodge_ne (hk : 0 < k) (c : ℂ) : hodge k ≠ c • proj false k _ := fun h => by
  have f : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h1 := congrFun₂ h (Fin.castAdd k) (Fin.castAdd k)
  have h2 := congrFun₂ h (Fin.castAdd k) (Fin.natAdd k)
  rw [hodge_apply, det_zero_of_column_eq (i := .inl ⟨0, hk⟩) (j := .inr ⟨0, hk⟩) (by simp) fun _ => rfl, Matrix.smul_apply, proj_inj (Fin.castAdd_injective k k)] at h1
  obtain rfl : c = 0 := by simpa [f] using h1
  have : Fin.append (Fin.castAdd k) (Fin.natAdd k) = id := Fin.append_castAdd_natAdd (f := id)
  simp [hodge, this] at h2

theorem diag_two {d : (Fin 2 → Fin n) → ℂ} {c : ℂ} (h : proj b 2 n * diagonal d * proj b 2 n = c • proj b 2 n) (i j) (z : proj b 2 n ![i, j] ![i, j] ≠ 0) : d ![i, j] + d ![j, i] = 2 * c := by
  have s : ∀ σ : Perm (Fin 2), σ = 1 ∨ σ = Ten.ex 0 := by decide
  have h' : slot n (Ten.ex 0) * diagonal d * slot n (Ten.ex 0) = diagonal fun t => d (t ∘ Ten.ex 0) := by
    ext s t
    have : s ∘ Ten.ex 0 = t ∘ Ten.ex 0 ↔ s = t := (Ten.ex 0).surjective.injective_comp_right.eq_iff
    simp only [mul_slot, slot_mul, Equiv.swap_inv, diagonal_apply, this]
  have ss : slot n (Ten.ex 0) * slot n (Ten.ex 0) = 1 := by simp [slot_slot]
  have m : Commute (proj b 2 n) (diagonal d + slot n (Ten.ex 0) * diagonal d * slot n (Ten.ex 0)) := proj_comm fun σ => by
    rcases s σ with rfl | rfl
    · simp
    · show _ = _
      rw [mul_add, add_mul, ← mul_assoc, ← mul_assoc, ss, mul_assoc _ (slot n _) (slot n _), ss, one_mul, mul_one, add_comm]
  have e : (diagonal d + slot n (Ten.ex 0) * diagonal d * slot n (Ten.ex 0)) * proj b 2 n = (2 * c) • proj b 2 n := by
    rw [← proj_proj, ← mul_assoc, ← m.eq, mul_add, add_mul, h, ← mul_assoc, ← mul_assoc, proj_slot, mul_assoc, slot_proj, proj_proj]
    simp only [smul_mul_assoc, mul_smul_comm, h, smul_smul, ← mul_assoc, symmetrizerSign_mul_self, one_mul, two_mul, add_smul]
  have := congrFun₂ e ![i, j] ![i, j]
  rw [h', diagonal_add, diagonal_mul, show ![i, j] ∘ Ten.ex 0 = ![j, i] from cons_ex i j _] at this
  exact mul_right_cancel₀ z this
theorem inj_two {i j : Fin n} (h : i ≠ j) : proj b 2 n ![i, j] ![i, j] ≠ 0 := by
  rw [proj_inj]
  · simp
  · intro x y; fin_cases x <;> fin_cases y <;> simp [h, h.symm]
theorem scalar_of_two (hn : 0 < n) (hb : b = false → 4 ≤ n) (U : UnitaryMatrixGroup₂ n) {c : ℂ} (h : proj b 2 n * kron ![U.val, U.valᴴ] * proj b 2 n = c • proj b 2 n) : ∃ a : ℂ, U.val = a • 1 := by
  obtain ⟨V, l, v1, v2, e, u⟩ := uni_diag' U
  have k : kron ![U.val, U.valᴴ] = tensorPower 2 V * kron (fun i => diagonal (![l, star l] i)) * tensorPower 2 Vᴴ := by
    rw [tensorPower_eq_kronecker, tensorPower_eq_kronecker, ← map_mul, ← map_mul, e]
    congr 1; ext1 i; fin_cases i <;> simp [mul_assoc]
  have t : tensorPower 2 Vᴴ * tensorPower 2 V = 1 := by rw [← map_mul, v1, map_one]
  have h' := congrArg (fun X => tensorPower 2 Vᴴ * X * tensorPower 2 V) h
  simp only [k, kron_diagonal, mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← (commute_proj_tensorPower Vᴴ).eq] at h'
  rw [mul_assoc (proj b 2 n) _ (tensorPower 2 V), t, mul_one, mul_assoc, (commute_proj_tensorPower V).eq, ← mul_assoc, mul_assoc _ _ (tensorPower 2 V), t, mul_one] at h'
  have q : ∀ i j, proj b 2 n ![i, j] ![i, j] ≠ 0 → l i * star (l j) + l j * star (l i) = 2 * c := fun i j z => by simpa using diag_two h' i j z
  have c1 : c = 1 := by
    cases b
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hb rfl)
      by_contra c1
      have ne : ∀ i j, i ≠ j → l i - l j ≠ 0 := fun i j ij z => c1 (by
        have := q i j (inj_two ij)
        rw [sub_eq_zero.1 z, u] at this
        linear_combination -this / 2)
      have r : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → l i + l j = 2 * c * l 0 := fun i j i0 j0 ij => mul_left_cancel₀ (ne i j ij) (by
        linear_combination l i * l 0 * q i 0 (inj_two i0) - l j * l 0 * q j 0 (inj_two j0) - (l i ^ 2 - l j ^ 2) * u 0 - l 0 ^ 2 * (u i - u j))
      exact ne ⟨2, by omega⟩ ⟨3, by omega⟩ (by simp) (by
        linear_combination r ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp) (by simp [Fin.ext_iff]) - r ⟨1, by omega⟩ ⟨3, by omega⟩ (by simp) (by simp) (by simp [Fin.ext_iff]))
    · have := q ⟨0, hn⟩ ⟨0, hn⟩ (by rw [show ![(⟨0, hn⟩ : Fin n), ⟨0, hn⟩] = fun _ => ⟨0, hn⟩ from by ext1 x; fin_cases x <;> rfl, proj_const]; simp)
      linear_combination u ⟨0, hn⟩ - this / 2
  have eq : l = fun _ => l ⟨0, hn⟩ := funext fun i => by
    by_cases i0 : i = ⟨0, hn⟩
    · rw [i0]
    · rw [← sub_eq_zero, ← CStarRing.mul_star_self_eq_zero_iff, star_sub]
      linear_combination u i + u ⟨0, hn⟩ - q _ _ (inj_two i0) - 2 * c1
  exact ⟨l ⟨0, hn⟩, by rw [e, eq, ← smul_one_eq_diagonal]; simp [v2]⟩

def vec (M : ComplexSquareMatrix₅ n) : Matrix (Fin 2 → Fin n) Unit ℂ := of fun t _ => M (t 0) (t 1)
theorem tensorPower_two_mul_vec (X M : ComplexSquareMatrix₅ n) : tensorPower 2 X * vec M = vec (X * M * Xᵀ) := by
  ext s u
  simp only [vec, mul_apply, of_apply, tensorPower_apply, sum_mul, transpose_apply]
  rw [← (finTwoArrowEquiv _).symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  simp [mul_right_comm]
theorem proj_vec {M : ComplexSquareMatrix₅ n} (h : Mᵀ = -M) : proj false 2 n * vec M = vec M := proj_mul_of fun σ => by
  rcases (by decide : ∀ σ : Perm (Fin 2), σ = 1 ∨ σ = Ten.ex 0) σ with rfl | rfl
  · rw [slot_one, symmetrizerSign_one, one_smul]; exact Matrix.one_mul _
  · ext s u
    refine (slot_mul _ _ s u).trans ?_
    rw [symmetrizerSign_swap (by simp)]
    simpa [vec] using congrFun₂ h (s 0) (s 1)
theorem vec_zero (hn : 3 ≤ n) {M : ComplexSquareMatrix₅ n} {c : ℂ} (h : vec M * (vec M)ᴴ = c • proj false 2 n) : M = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e : ∀ s t, M (s 0) (s 1) * star (M (t 0) (t 1)) = c * proj false 2 _ s t := fun s t => by simpa [vec, mul_apply] using congrFun₂ h s t
  have z : proj false 2 (m + 3) ![0, 1] ![0, 2] = 0 := by
    rw [proj_apply, sum_eq_zero, mul_zero]
    refine fun σ _ => if_neg fun q => ?_
    have := congrFun q 1
    rw [Function.comp] at this
    generalize σ 1 = x at this
    fin_cases x <;> simp [Fin.ext_iff, Nat.mod_eq_of_lt] at this
  have h0 := e ![0, 1] ![0, 2]
  have h1 := e ![0, 1] ![0, 1]
  have h2 := e ![0, 2] ![0, 2]
  rw [z, mul_zero, mul_eq_zero] at h0
  have : c = 0 := by
    rcases h0 with h0 | h0
    · rw [h0, zero_mul] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_right (inj_two (by simp))
    · rw [h0, mul_zero] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_right (inj_two (by simp [Fin.ext_iff, Nat.mod_eq_of_lt]))
  ext i j
  simpa [this] using e ![i, j] ![i, j]
theorem takagi (q : UnitaryMatrixGroup₂ n) (h : q.valᵀ = q.val) : ∃ R : UnitaryMatrixGroup₂ n, R.val * R.valᵀ = q.val := by
  obtain ⟨V, l, v1, v2, e, u⟩ := uni_diag' q
  choose f hf using fun z : ℂ => IsAlgClosed.exists_eq_mul_self z
  have v : ∀ M, Vᴴ * (V * M) = M := fun M => by rw [← mul_assoc, v1, one_mul]
  have v' : Vᵀ * Vᴴᵀ = 1 := by rw [← transpose_mul, v1, transpose_one]
  have c : Vᴴ * Vᴴᵀ * diagonal l = diagonal l * (Vᴴ * Vᴴᵀ) := by
    have := congrArg (fun X => Vᴴ * (X * Vᴴᵀ)) h
    simpa only [e, transpose_mul, diagonal_transpose, mul_assoc, v, v', mul_one] using this
  have c' : diagonal (fun i => f (l i)) * (Vᴴ * Vᴴᵀ) = Vᴴ * Vᴴᵀ * diagonal fun i => f (l i) := by
    ext i j
    have := congrFun₂ c i j
    rw [mul_diagonal, diagonal_mul, mul_comm] at this ⊢
    rcases mul_eq_mul_right_iff.1 this with z | z <;> simp [z]
  have n1 : ∀ i, f (l i) * star (f (l i)) = 1 := fun i => by
    have := u i
    rw [hf (l i), star_mul', mul_mul_mul_comm] at this
    simp only [Complex.star_def, Complex.mul_conj] at this ⊢
    have p := Complex.normSq_nonneg (f (l i))
    norm_cast at this ⊢
    nlinarith
  refine ⟨⟨V * diagonal (fun i => f (l i)) * Vᴴ, mem_unitaryGroup_iff.2 ?_⟩, ?_⟩
  · simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc, v, diagonal_conjTranspose]
    rw [← mul_assoc (diagonal _), diagonal_mul_diagonal]
    simp only [Pi.star_apply, n1, diagonal_one, one_mul, v2]
  · rw [← h, e]
    simp only [transpose_mul, diagonal_transpose, mul_assoc]
    rw [← mul_assoc Vᴴ, ← mul_assoc (diagonal _), c', mul_assoc, ← mul_assoc (diagonal _), diagonal_mul_diagonal, mul_assoc, ← mul_assoc V, v2, one_mul]
    simp only [← hf]
end SelfTwistInvariantForms
end GeneralLinearForms.Cuspidal
