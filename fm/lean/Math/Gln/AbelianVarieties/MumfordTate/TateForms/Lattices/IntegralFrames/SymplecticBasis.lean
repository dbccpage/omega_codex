import Gln.AbelianVarieties.MumfordTate.TateForms.Lattices.IntegralFrames.ShortSymplecticPair

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem natCast_le_pow_of_two_le₃ {H : ℝ} (hH : 2 ≤ H) (m : ℕ) : (m : ℝ) ≤ H ^ m := by
  have h2 : (m : ℝ) ≤ 2 ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)
      rw [pow_succ]
      linarith
  exact h2.trans (pow_le_pow_left₀ (by norm_num) hH m)

theorem exists_short_symplecticSystem (n : ℕ) : ∀ k : ℕ, k + k ≤ n → ∃ C : ℕ, ∀ (E v : Mat ℤ n) (H : ℝ),
    Eᵀ = -E → IsUnit E → v.det ≠ 0 → 2 ≤ H → (∀ i j, |((vᵀ * E * v) i j : ℝ)| ≤ H) →
    ∃ e f : ℕ → Fin n → ℤ, isSymplecticSystem E e f k ∧
      ∀ i < k, columnCoordinateSize v (e i) ≤ H ^ C ∧ columnCoordinateSize v (f i) ≤ H ^ C := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨0, fun E v H _ _ _ _ _ => ⟨0, 0, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩⟩
  | succ k ih =>
    intro hk
    obtain ⟨C, hC⟩ := ih (by omega)
    obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = n + 2 * k + 2 * C + 2 := ⟨_, rfl⟩
    refine ⟨4 * n + 3 * κ + 2, fun E v H hE hU hv hH hM => ?_⟩
    obtain ⟨e, f, hs, hb⟩ := hC E v H hE hU hv hH hM
    have hH0 : (0 : ℝ) ≤ H := by linarith
    have hH1 : (1 : ℝ) ≤ H := by linarith
    have hK : (n : ℝ) * (1 + 2 * k * H * (H ^ C) ^ 2) ≤ H ^ κ := by
      have hX : 1 ≤ H ^ (2 * C + 1) := one_le_pow₀ hH1
      have h2 : ((1 + 2 * k : ℕ) : ℝ) ≤ H ^ (1 + 2 * k) := natCast_le_pow_of_two_le₃ hH _
      have h3 : (n : ℝ) ≤ H ^ n := natCast_le_pow_of_two_le₃ hH n
      push_cast at h2
      have h4 : 1 + 2 * (k : ℝ) * H * (H ^ C) ^ 2 ≤ H ^ (1 + 2 * k) * H ^ (2 * C + 1) := by
        have h5 : 2 * (k : ℝ) * H * (H ^ C) ^ 2 = 2 * k * H ^ (2 * C + 1) := by ring
        rw [h5]
        nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ H ^ (2 * C + 1))]
      have h6 : 0 ≤ 1 + 2 * (k : ℝ) * H * (H ^ C) ^ 2 := by
        have := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * k) hH0) (sq_nonneg (H ^ C))
        linarith
      calc (n : ℝ) * (1 + 2 * k * H * (H ^ C) ^ 2)
          ≤ H ^ n * (H ^ (1 + 2 * k) * H ^ (2 * C + 1)) := mul_le_mul h3 h4 h6 (pow_nonneg hH0 n)
        _ = H ^ κ := by rw [hκ]; ring
    obtain ⟨a, b, hW, hab, ha, hb'⟩ :=
      exists_short_symplectic_pair_orthogonal hE hU hv hH0 hM (pow_nonneg hH0 C) hs (by omega) hb hK
    have hbB : (n + n : ℝ) * (1 + (n + n) * (H * H ^ κ * H ^ κ)) * H ^ κ ≤
        H ^ (4 * n + 3 * κ + 2) := by
      have h1 : ((n + n : ℕ) : ℝ) ≤ H ^ (n + n) := natCast_le_pow_of_two_le₃ hH _
      have h2 : ((1 + (n + n) : ℕ) : ℝ) ≤ H ^ (1 + (n + n)) := natCast_le_pow_of_two_le₃ hH _
      push_cast at h1 h2
      have hY : 1 ≤ H * H ^ κ * H ^ κ := by
        have := one_le_pow₀ hH1 (n := 2 * κ + 1)
        calc (1 : ℝ) ≤ H ^ (2 * κ + 1) := this
          _ = H * H ^ κ * H ^ κ := by ring
      have h3 : 1 + (n + n : ℝ) * (H * H ^ κ * H ^ κ) ≤
          H ^ (1 + (n + n)) * (H * H ^ κ * H ^ κ) := by
        nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ H * H ^ κ * H ^ κ)]
      have h4 : 0 ≤ 1 + (n + n : ℝ) * (H * H ^ κ * H ^ κ) := by
        have : (0 : ℝ) ≤ (n + n) * (H * H ^ κ * H ^ κ) := mul_nonneg (by positivity) (by linarith)
        linarith
      calc (n + n : ℝ) * (1 + (n + n) * (H * H ^ κ * H ^ κ)) * H ^ κ
          ≤ H ^ (n + n) * (H ^ (1 + (n + n)) * (H * H ^ κ * H ^ κ)) * H ^ κ :=
            mul_le_mul_of_nonneg_right (mul_le_mul h1 h3 h4 (pow_nonneg hH0 _)) (pow_nonneg hH0 κ)
        _ = H ^ (4 * n + 3 * κ + 2) := by ring
    refine ⟨fun i => if i = k then a else e i, fun i => if i = k then b else f i, ?_, ?_⟩
    · intro i hi j hj
      by_cases hik : i = k <;> by_cases hjk : j = k
      · simp [hik, hjk, hab, integerMatrixBilinForm_self_of_skew hE]
      · have hj' : j < k := by omega
        obtain ⟨h1, h2, h3, h4⟩ := hW j hj'
        simp [hik, hjk, Ne.symm hjk, h1, h2, h4]
      · have hi' : i < k := by omega
        obtain ⟨h1, h2, h3, h4⟩ := hW i hi'
        simp [hik, hjk, integerMatrixBilinForm_swap_of_skew hE b (e i), integerMatrixBilinForm_swap_of_skew hE a (e i),
          integerMatrixBilinForm_swap_of_skew hE b (f i), h1, h3, h4]
      · simp only [if_neg hik, if_neg hjk]
        exact hs i (by omega) j (by omega)
    · intro i hi
      by_cases hik : i = k
      · simp only [if_pos hik]
        exact ⟨ha.trans (pow_le_pow_right₀ hH1 (by omega)), hb'.trans hbB⟩
      · simp only [if_neg hik]
        obtain ⟨h1, h2⟩ := hb i (by omega)
        exact ⟨h1.trans (pow_le_pow_right₀ hH1 (by omega)),
          h2.trans (pow_le_pow_right₀ hH1 (by omega))⟩

theorem standardSymplectic_castAdd_castAdd (g : ℕ) (i j : Fin g) : StandardAlternatingMatrix₂ ℤ g (Fin.castAdd g i) (Fin.castAdd g j) = 0 := by
  simp only [StandardAlternatingMatrix₂, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₁]
  rfl

theorem standardSymplectic_castAdd_natAdd (g : ℕ) (i j : Fin g) :
    StandardAlternatingMatrix₂ ℤ g (Fin.castAdd g i) (Fin.natAdd g j) = if i = j then 1 else 0 := by
  simp only [StandardAlternatingMatrix₂, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂, Matrix.one_apply]

theorem standardSymplectic_natAdd_castAdd (g : ℕ) (i j : Fin g) :
    StandardAlternatingMatrix₂ ℤ g (Fin.natAdd g i) (Fin.castAdd g j) = -(if i = j then 1 else 0) := by
  simp only [StandardAlternatingMatrix₂, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.one_apply]

theorem standardSymplectic_natAdd_natAdd (g : ℕ) (i j : Fin g) : StandardAlternatingMatrix₂ ℤ g (Fin.natAdd g i) (Fin.natAdd g j) = 0 := by
  simp only [StandardAlternatingMatrix₂, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂]
  rfl

theorem exists_symplectic_basis (g : ℕ) : ∃ C : ℕ, ∀ (E v : Mat ℤ (g + g)) (H : ℝ), Eᵀ = -E →
    IsUnit E → v.det ≠ 0 → 2 ≤ H → (∀ i j, |((vᵀ * E * v) i j : ℝ)| ≤ H) →
    ∃ (b : Mat ℤ (g + g)) (c : Mat ℝ (g + g)), bᵀ * E * b = StandardAlternatingMatrix₂ ℤ g ∧
      b.map (↑) = v.map (↑) * c ∧ nm c ≤ H ^ C := by
  obtain ⟨C, hC⟩ := exists_short_symplecticSystem (g + g) g le_rfl
  refine ⟨C + (g + g), fun E v H hE hU hv hH hM => ?_⟩
  obtain ⟨e, f, hs, hb⟩ := hC E v H hE hU hv hH hM
  have hH0 : (0 : ℝ) ≤ H := by linarith
  let col : Fin (g + g) → Fin (g + g) → ℤ :=
    Fin.addCases (motive := fun _ => Fin (g + g) → ℤ) (fun i => e i) (fun i => f i)
  let b : Mat ℤ (g + g) := (Matrix.of col)ᵀ
  have hcol : ∀ p q, (bᵀ * E * b) p q = integerMatrixBilinForm E (col p) (col q) := by
    intro p q
    rw [Matrix.mul_mul_apply, integerMatrixBilinForm_apply]
    rfl
  have hs' : ∀ i j : Fin g, integerMatrixBilinForm E (e i) (f j) = (if (i : ℕ) = j then 1 else 0) ∧
      integerMatrixBilinForm E (e i) (e j) = 0 ∧ integerMatrixBilinForm E (f i) (f j) = 0 := fun i j => hs i i.isLt j j.isLt
  refine ⟨b, (v.map (Int.cast : ℤ → ℝ))⁻¹ * b.map (Int.cast : ℤ → ℝ), ?_, ?_, ?_⟩
  · ext p q
    rw [hcol]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) p <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) q <;>
      simp only [col, Fin.addCases_left, Fin.addCases_right]
    · rw [(hs' i j).2.1, standardSymplectic_castAdd_castAdd]
    · rw [(hs' i j).1, standardSymplectic_castAdd_natAdd]
      by_cases h : i = j
      · subst h
        simp
      · have h' : (i : ℕ) ≠ j := fun h'' => h (Fin.ext h'')
        simp [h, h']
    · rw [integerMatrixBilinForm_swap_of_skew hE (e j) (f i), (hs' j i).1, standardSymplectic_natAdd_castAdd]
      by_cases h : i = j
      · subst h
        simp
      · have h' : (j : ℕ) ≠ i := fun h'' => h (Fin.ext h''.symm)
        simp [h, h']
    · rw [(hs' i j).2.2, standardSymplectic_natAdd_natAdd]
  · exact (mul_nonsing_inv_cancel_left _ _ (isUnit_det_map_intCast_real hv)).symm
  · have hcq : ∀ p q, ((v.map (Int.cast : ℤ → ℝ))⁻¹ * b.map (Int.cast : ℤ → ℝ)) p q =
        realColumnCoordinates v (col q) p := fun p q => rfl
    have hcolb : ∀ q, columnCoordinateSize v (col q) ≤ H ^ C := by
      intro q
      refine Fin.addCases (motive := fun q => columnCoordinateSize v (col q) ≤ H ^ C) (fun i => ?_)
        (fun i => ?_) q
      · simp only [col, Fin.addCases_left]
        exact (hb i i.isLt).1
      · simp only [col, Fin.addCases_right]
        exact (hb i i.isLt).2
    unfold nm
    rw [Finset.sum_comm]
    calc ∑ q, ∑ p, ‖((v.map (Int.cast : ℤ → ℝ))⁻¹ * b.map (Int.cast : ℤ → ℝ)) p q‖
        = ∑ q, columnCoordinateSize v (col q) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          unfold columnCoordinateSize
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Real.norm_eq_abs, hcq]
      _ ≤ ∑ _q : Fin (g + g), H ^ C := Finset.sum_le_sum fun q _ => hcolb q
      _ = ((g + g : ℕ) : ℝ) * H ^ C := by simp
      _ ≤ H ^ (g + g) * H ^ C :=
          mul_le_mul_of_nonneg_right (natCast_le_pow_of_two_le₃ hH _) (pow_nonneg hH0 C)
      _ = H ^ (C + (g + g)) := by ring

end MumfordTateTateForms
