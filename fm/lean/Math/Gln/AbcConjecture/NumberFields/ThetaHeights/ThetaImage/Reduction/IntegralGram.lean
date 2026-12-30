module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Statements.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix

def intGram {n : Type*} [Fintype n] (Y : Matrix n n ℝ) (U : Matrix n n ℤ) :
    Matrix n n ℝ :=
  (U.map (Int.cast : ℤ → ℝ))ᵀ * Y * U.map (Int.cast : ℤ → ℝ)

private theorem sq_dotProduct_mulVec_le {n : Type*} [Fintype n] {Y : Matrix n n ℝ}
    (hY : Yᵀ = Y) (hpos : ∀ v, 0 ≤ v ⬝ᵥ Y *ᵥ v) (x z : n → ℝ) :
    (x ⬝ᵥ Y *ᵥ z) ^ 2 ≤ (x ⬝ᵥ Y *ᵥ x) * (z ⬝ᵥ Y *ᵥ z) := by
  have hsym : z ⬝ᵥ Y *ᵥ x = x ⬝ᵥ Y *ᵥ z := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hY, dotProduct_comm]
  have key : ∀ t : ℝ,
      0 ≤ (z ⬝ᵥ Y *ᵥ z) * (t * t) + 2 * (x ⬝ᵥ Y *ᵥ z) * t + x ⬝ᵥ Y *ᵥ x := by
    intro t
    have h := hpos (x + t • z)
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hsym] at h
    nlinarith [h]
  have h := discrim_le_zero key
  unfold discrim at h
  nlinarith [h]

private theorem det_mul_sq_dotProduct_le {n : Type*} [Fintype n] [DecidableEq n]
    {Y : Matrix n n ℝ} (hY : Yᵀ = Y) (hpos : ∀ v, 0 ≤ v ⬝ᵥ Y *ᵥ v) (hdet : 0 < Y.det)
    (x w : n → ℝ) :
    Y.det * (x ⬝ᵥ w) ^ 2 ≤ (x ⬝ᵥ Y *ᵥ x) * (w ⬝ᵥ Y.adjugate *ᵥ w) := by
  have hYz : Y *ᵥ (Y.adjugate *ᵥ w) = Y.det • w := by
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  have h1 : x ⬝ᵥ Y *ᵥ (Y.adjugate *ᵥ w) = Y.det * (x ⬝ᵥ w) := by
    rw [hYz, dotProduct_smul, smul_eq_mul]
  have h2 : (Y.adjugate *ᵥ w) ⬝ᵥ Y *ᵥ (Y.adjugate *ᵥ w) =
      Y.det * (w ⬝ᵥ Y.adjugate *ᵥ w) := by
    rw [hYz, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have cs := sq_dotProduct_mulVec_le hY hpos x (Y.adjugate *ᵥ w)
  rw [h1, h2] at cs
  refine le_of_mul_le_mul_left ?_ hdet
  calc Y.det * (Y.det * (x ⬝ᵥ w) ^ 2) = (Y.det * (x ⬝ᵥ w)) ^ 2 := by ring
    _ ≤ (x ⬝ᵥ Y *ᵥ x) * (Y.det * (w ⬝ᵥ Y.adjugate *ᵥ w)) := cs
    _ = Y.det * ((x ⬝ᵥ Y *ᵥ x) * (w ⬝ᵥ Y.adjugate *ᵥ w)) := by ring

private theorem posDef_symm_nonneg_det {n : Type*} [Fintype n] [DecidableEq n]
    {Y : Matrix n n ℝ} (hY : Y.PosDef) :
    Yᵀ = Y ∧ (∀ v, 0 ≤ v ⬝ᵥ Y *ᵥ v) ∧ 0 < Y.det := by
  refine ⟨?_, fun v ↦ ?_, hY.det_pos⟩
  · have h := hY.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  · rcases eq_or_ne v 0 with rfl | hv
    · simp
    · simpa using (hY.dotProduct_mulVec_pos hv).le

private theorem det_mul_sq_le_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {Y : Matrix n n ℝ} (hY : Y.PosDef) (x : n → ℝ) (i : n) :
    Y.det * x i ^ 2 ≤ (x ⬝ᵥ Y *ᵥ x) * Y.adjugate i i ∧ 0 < Y.adjugate i i := by
  obtain ⟨hT, hpos, hdet⟩ := posDef_symm_nonneg_det hY
  have key : ∀ x : n → ℝ, Y.det * x i ^ 2 ≤ (x ⬝ᵥ Y *ᵥ x) * Y.adjugate i i := by
    intro x
    simpa using det_mul_sq_dotProduct_le hT hpos hdet x (Pi.single i 1)
  refine ⟨key x, ?_⟩
  have h := key (Pi.single i 1)
  have hii : 0 < Y i i := hY.diag_pos
  simp only [Pi.single_eq_same, one_pow, mul_one] at h
  have h' : Y.det ≤ Y i i * Y.adjugate i i := by simpa using h
  by_contra hneg
  push Not at hneg
  nlinarith

theorem exists_abs_le_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {Y : Matrix n n ℝ} (hY : Y.PosDef) (R : ℝ) : ∃ K : ℤ, ∀ v : n → ℤ,
      (fun i ↦ (v i : ℝ)) ⬝ᵥ Y *ᵥ (fun i ↦ (v i : ℝ)) ≤ R → ∀ i, |v i| ≤ K := by
  obtain ⟨-, hpos, hdet⟩ := posDef_symm_nonneg_det hY
  refine ⟨⌈∑ j, |R| * Y.adjugate j j / Y.det⌉, fun v hv i ↦ ?_⟩
  obtain ⟨h, hadj⟩ := det_mul_sq_le_of_posDef hY (fun i ↦ (v i : ℝ)) i
  have hsq : ((v i : ℝ)) ^ 2 ≤ |R| * Y.adjugate i i / Y.det := by
    rw [le_div_iff₀ hdet]
    have : (fun i ↦ (v i : ℝ)) ⬝ᵥ Y *ᵥ (fun i ↦ (v i : ℝ)) ≤ |R| := hv.trans (le_abs_self R)
    nlinarith [hpos (fun i ↦ (v i : ℝ))]
  have hsum : |R| * Y.adjugate i i / Y.det ≤ ∑ j, |R| * Y.adjugate j j / Y.det :=
    Finset.single_le_sum (f := fun j ↦ |R| * Y.adjugate j j / Y.det)
      (fun j _ ↦ div_nonneg (mul_nonneg (abs_nonneg R)
        (det_mul_sq_le_of_posDef hY 0 j).2.le) hdet.le) (Finset.mem_univ i)
  have habs : |v i| ≤ v i ^ 2 := by
    have := Int.le_self_sq |v i|
    rwa [sq_abs] at this
  have hR : ((|v i| : ℤ) : ℝ) ≤ (⌈∑ j, |R| * Y.adjugate j j / Y.det⌉ : ℝ) := by
    calc ((|v i| : ℤ) : ℝ) ≤ ((v i ^ 2 : ℤ) : ℝ) := by exact_mod_cast habs
      _ = (v i : ℝ) ^ 2 := by push_cast; ring
      _ ≤ _ := hsq.trans hsum
      _ ≤ _ := Int.le_ceil _
  exact_mod_cast hR

theorem exists_pos_le_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {Y : Matrix n n ℝ} (hY : Y.PosDef) : ∃ ε : ℝ, 0 < ε ∧ ∀ v : n → ℤ, v ≠ 0 →
      ε ≤ (fun i ↦ (v i : ℝ)) ⬝ᵥ Y *ᵥ (fun i ↦ (v i : ℝ)) := by
  obtain ⟨-, hpos, hdet⟩ := posDef_symm_nonneg_det hY
  have hA : 0 ≤ ∑ j, Y.adjugate j j :=
    Finset.sum_nonneg fun j _ ↦ (det_mul_sq_le_of_posDef hY 0 j).2.le
  refine ⟨Y.det / (∑ j, Y.adjugate j j + 1), div_pos hdet (by linarith), fun v hv ↦ ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨h, hadj⟩ := det_mul_sq_le_of_posDef hY (fun i ↦ (v i : ℝ)) i
  have hone : (1 : ℝ) ≤ (v i : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ v i ^ 2 := by
      have := Int.one_le_abs hi
      nlinarith [sq_abs (v i)]
    exact_mod_cast this
  have hle : Y.adjugate i i ≤ ∑ j, Y.adjugate j j + 1 := by
    have := Finset.single_le_sum (f := fun j ↦ Y.adjugate j j)
      (fun j _ ↦ (det_mul_sq_le_of_posDef hY 0 j).2.le) (Finset.mem_univ i)
    linarith
  have hq := hpos (fun i ↦ (v i : ℝ))
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private theorem abs_adjugate_apply_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : ∀ i j, |A i j| ≤ 1) (i j : n) :
    |A.adjugate i j| ≤ (Fintype.card n).factorial := by
  rw [adjugate_apply]
  have h := Matrix.det_le (abv := AbsoluteValue.abs)
    (A := A.updateRow j (Pi.single i 1)) (x := 1) (fun k l ↦ by
      rw [updateRow_apply]
      split_ifs
      · rw [AbsoluteValue.abs_apply, Pi.single_apply]
        split_ifs <;> simp
      · exact hA k l)
  simpa using h

private theorem dotProduct_mulVec_le_of_abs_le {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    {K : ℝ} (hA : ∀ i j, |A i j| ≤ K) (x : n → ℝ) :
    x ⬝ᵥ A *ᵥ x ≤ K * Fintype.card n * (x ⬝ᵥ x) := by
  have h1 : x ⬝ᵥ A *ᵥ x ≤ K * (∑ i, |x i|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    calc x i * (A i j * x j) ≤ |x i * (A i j * x j)| := le_abs_self _
      _ = |A i j| * (|x i| * |x j|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ K * (|x i| * |x j|) :=
          mul_le_mul_of_nonneg_right (hA i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hK : 0 ≤ K ∨ IsEmpty n := by
    rcases isEmpty_or_nonempty n with h | hne
    · exact Or.inr h
    · obtain ⟨i⟩ := hne
      exact Or.inl ((abs_nonneg _).trans (hA i i))
  rcases hK with hK | hn
  · have h2 : (∑ i, |x i|) ^ 2 ≤ Fintype.card n * (x ⬝ᵥ x) := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ |x i|)
      simpa [dotProduct, sq_abs, sq] using this
    calc x ⬝ᵥ A *ᵥ x ≤ K * (∑ i, |x i|) ^ 2 := h1
      _ ≤ K * (Fintype.card n * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left h2 hK
      _ = _ := by ring
  · simp [dotProduct]

theorem sum_diag_mul_sq_le {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef)
    {C : ℝ} (hC : 0 < C) (h : ∏ i, Y i i ≤ C * Y.det) (m : Fin g → ℝ) :
    ∑ i, Y i i * m i ^ 2 ≤ C * (g.factorial * g + 1) * (m ⬝ᵥ Y *ᵥ m) := by
  obtain ⟨hT, hpos, hdet⟩ := posDef_symm_nonneg_det hY
  have hd : ∀ i, 0 < Y i i := fun i ↦ hY.diag_pos
  obtain ⟨s, hs0, hss⟩ : ∃ s : Fin g → ℝ, (∀ i, 0 < s i) ∧ ∀ i, s i * s i = Y i i :=
    ⟨fun i ↦ √(Y i i), fun i ↦ Real.sqrt_pos.2 (hd i), fun i ↦ Real.mul_self_sqrt (hd i).le⟩
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin g) (Fin g) ℝ,
      N = diagonal (fun i ↦ (s i)⁻¹) * Y * diagonal (fun i ↦ (s i)⁻¹) := ⟨_, rfl⟩
  have hdv : ∀ v : Fin g → ℝ, diagonal (fun i ↦ (s i)⁻¹) *ᵥ v = (fun i ↦ (s i)⁻¹) * v :=
    fun v ↦ by ext i; simp [mulVec_diagonal]
  have hvd : ∀ v : Fin g → ℝ, v ᵥ* diagonal (fun i ↦ (s i)⁻¹) = (fun i ↦ (s i)⁻¹) * v :=
    fun v ↦ by ext i; simp [vecMul_diagonal, mul_comm]
  have hNform : ∀ v, v ⬝ᵥ N *ᵥ v =
      ((fun i ↦ (s i)⁻¹) * v) ⬝ᵥ Y *ᵥ ((fun i ↦ (s i)⁻¹) * v) := by
    intro v
    rw [hN, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hvd, hdv]
  have hNT : Nᵀ = N := by
    rw [hN, transpose_mul, transpose_mul, diagonal_transpose, hT, Matrix.mul_assoc]
  have hNpos : ∀ v, 0 ≤ v ⬝ᵥ N *ᵥ v := fun v ↦ by rw [hNform]; exact hpos _
  have hprod : 0 < ∏ i, Y i i := Finset.prod_pos fun i _ ↦ hd i
  have hNdet : N.det = Y.det / ∏ i, Y i i := by
    have hinv : (∏ i, (s i)⁻¹) * (∏ i, (s i)⁻¹) = (∏ i, Y i i)⁻¹ := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [← hss i, mul_inv]
    rw [hN, det_mul, det_mul, det_diagonal, div_eq_mul_inv, ← hinv]
    ring
  have hNdet_pos : 0 < N.det := by rw [hNdet]; exact div_pos hdet hprod
  have hCN : 1 ≤ C * N.det := by
    rw [hNdet, mul_div_assoc', le_div_iff₀ hprod, one_mul]
    exact h
  have hYij : ∀ i j, |Y i j| ≤ s i * s j := by
    intro i j
    have hcs := sq_dotProduct_mulVec_le hT hpos (Pi.single i 1) (Pi.single j 1)
    simp only [mulVec_single, single_dotProduct] at hcs
    have h0 : 0 ≤ s i * s j := (mul_pos (hs0 i) (hs0 j)).le
    refine (sq_le_sq₀ (abs_nonneg _) h0).1 ?_
    rw [sq_abs]
    calc Y i j ^ 2 ≤ Y i i * Y j j := by simpa using hcs
      _ = (s i * s j) ^ 2 := by rw [← hss i, ← hss j]; ring
  have hNabs : ∀ i j, |N i j| ≤ 1 := by
    intro i j
    rw [hN, mul_diagonal, diagonal_mul, abs_mul, abs_mul, abs_inv, abs_inv,
      abs_of_pos (hs0 i), abs_of_pos (hs0 j)]
    rw [show (s i)⁻¹ * |Y i j| * (s j)⁻¹ = |Y i j| / (s i * s j) by field_simp]
    exact div_le_one_of_le₀ (hYij i j) (mul_pos (hs0 i) (hs0 j)).le
  set x : Fin g → ℝ := fun i ↦ s i * m i with hx
  have hxm : (fun i ↦ (s i)⁻¹) * x = m := by
    ext i
    simp only [Pi.mul_apply, hx]
    field_simp [(hs0 i).ne']
  have hQ : x ⬝ᵥ N *ᵥ x = m ⬝ᵥ Y *ᵥ m := by rw [hNform, hxm]
  have hxx : x ⬝ᵥ x = ∑ i, Y i i * m i ^ 2 := by
    simp only [dotProduct, hx]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← hss i]; ring
  have hadj : x ⬝ᵥ N.adjugate *ᵥ x ≤ g.factorial * g * (x ⬝ᵥ x) := by
    have := dotProduct_mulVec_le_of_abs_le (A := N.adjugate) (K := (g.factorial : ℝ))
      (fun i j ↦ by simpa using abs_adjugate_apply_le hNabs i j) x
    simpa using this
  have key := det_mul_sq_dotProduct_le hNT hNpos hNdet_pos x x
  rw [← hxx, ← hQ]
  have hT0 : 0 ≤ x ⬝ᵥ x := by
    rw [hxx]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg _)
  have hQ0 := hNpos x
  have hg : (0 : ℝ) ≤ g.factorial * g := by positivity
  rcases eq_or_lt_of_le hT0 with hz | hz
  · rw [← hz]
    positivity
  · have h3 : N.det * (x ⬝ᵥ x) ≤ (x ⬝ᵥ N *ᵥ x) * (g.factorial * g) := by
      refine le_of_mul_le_mul_right ?_ hz
      calc N.det * (x ⬝ᵥ x) * (x ⬝ᵥ x) = N.det * (x ⬝ᵥ x) ^ 2 := by ring
        _ ≤ (x ⬝ᵥ N *ᵥ x) * (x ⬝ᵥ N.adjugate *ᵥ x) := key
        _ ≤ (x ⬝ᵥ N *ᵥ x) * (g.factorial * g * (x ⬝ᵥ x)) :=
            mul_le_mul_of_nonneg_left hadj hQ0
        _ = _ := by ring
    calc x ⬝ᵥ x ≤ C * N.det * (x ⬝ᵥ x) := le_mul_of_one_le_left hT0 hCN
      _ = C * (N.det * (x ⬝ᵥ x)) := by ring
      _ ≤ C * ((x ⬝ᵥ N *ᵥ x) * (g.factorial * g)) := mul_le_mul_of_nonneg_left h3 hC.le
      _ ≤ C * (g.factorial * g + 1) * (x ⬝ᵥ N *ᵥ x) := by nlinarith

theorem intGram_apply {n : Type*} [Fintype n] (Y : Matrix n n ℝ) (U : Matrix n n ℤ)
    (i j : n) :
    intGram Y U i j = (fun k ↦ (U k i : ℝ)) ⬝ᵥ Y *ᵥ (fun k ↦ (U k j : ℝ)) := by
  simp only [intGram, mul_apply, transpose_apply, map_apply, dotProduct, mulVec,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem map_intCast_mul {n : Type*} [Fintype n] (U V : Matrix n n ℤ) :
    (U * V).map (Int.cast : ℤ → ℝ) = U.map (Int.cast : ℤ → ℝ) * V.map (Int.cast : ℤ → ℝ) :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

theorem intGram_mul {n : Type*} [Fintype n] (Y : Matrix n n ℝ) (U V : Matrix n n ℤ) :
    intGram Y (U * V) = intGram (intGram Y U) V := by
  simp only [intGram, map_intCast_mul, transpose_mul, Matrix.mul_assoc]

theorem dotProduct_intGram_mulVec {n : Type*} [Fintype n] (Y : Matrix n n ℝ)
    (U : Matrix n n ℤ) (x : n → ℝ) :
    x ⬝ᵥ intGram Y U *ᵥ x =
      (U.map (Int.cast : ℤ → ℝ) *ᵥ x) ⬝ᵥ Y *ᵥ (U.map (Int.cast : ℤ → ℝ) *ᵥ x) := by
  simp only [intGram, ← mulVec_mulVec, dotProduct_mulVec _ (U.map (Int.cast : ℤ → ℝ))ᵀ,
    vecMul_transpose]

private theorem det_map_intCast {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℤ) :
    (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) := by
  have h := RingHom.map_det (Int.castRingHom ℝ) U
  simpa using h.symm

theorem det_intGram {n : Type*} [Fintype n] [DecidableEq n] (Y : Matrix n n ℝ)
    {U : Matrix n n ℤ} (hU : IsUnit U.det) : (intGram Y U).det = Y.det := by
  simp only [intGram, det_mul, det_transpose, det_map_intCast]
  rcases Int.isUnit_iff.mp hU with h | h <;> rw [h] <;> push_cast <;> ring

theorem posDef_intGram {n : Type*} [Fintype n] [DecidableEq n] {Y : Matrix n n ℝ}
    (hY : Y.PosDef) {U : Matrix n n ℤ} (hU : IsUnit U.det) : (intGram Y U).PosDef := by
  have hinj : Function.Injective (U.map (Int.cast : ℤ → ℝ)).mulVec := by
    rw [mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det, det_map_intCast]
    rcases Int.isUnit_iff.mp hU with h | h <;> rw [h] <;> simp
  have h := hY.conjTranspose_mul_mul_same hinj
  rwa [conjTranspose_eq_transpose_of_trivial] at h

theorem intGram_submatrix {n : Type*} [Fintype n] (Y : Matrix n n ℝ)
    (U : Matrix n n ℤ) (σ : Equiv.Perm n) :
    intGram Y (U.submatrix id σ) = (intGram Y U).submatrix σ σ := by
  ext i j
  simp only [intGram_apply, submatrix_apply, id]

end AbcNumberFields.ThetaHeights
