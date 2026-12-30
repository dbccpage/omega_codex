import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Heights.Comparison

open Matrix
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Fintype Obj
variable {A : Arith} {dg : Degree A} {C : ℝ} {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem le_mul_errorTerm (H : HtLaws dg C) {h : ℝ} (h0 : 0 ≤ h) (m : ℕ) :
    (h + 1) * m ≤ C * er h m ∧ C * mu m ≤ C * er h m := by
  have C1 := H.one_le
  have e := errorTerm_nonneg h0 m
  refine ⟨?_, mul_le_mul_of_nonneg_left (mu_le_errorTerm h0 m) (by linarith)⟩
  have : (h + 1) * m ≤ er h m := by rw [er]; linarith [le_mu m]
  nlinarith

theorem errorTerm_mono {h h' : ℝ} {m m' : ℕ} (h0 : 0 ≤ h) (l : h ≤ h') (l' : m ≤ m') : er h m ≤ er h' m' :=
  add_le_add (mul_le_mul l (by exact_mod_cast l') (Nat.cast_nonneg _) (h0.trans l)) (mu_mono l')

theorem le_exp_add_one_mul_of_le_seven {a b c h : ℝ} (hb : 0 ≤ b) (hc : c ≤ 7) (l : a ≤ c * (Real.exp (2 * h) * b)) :
    a ≤ Real.exp (2 * (h + 1)) * b := by
  have h₁ := mul_le_mul_of_nonneg_right (seven_mul_exp_le_exp_add_one h) hb
  have h₂ := mul_le_mul_of_nonneg_right hc (mul_nonneg (Real.exp_pos (2 * h)).le hb)
  linarith

theorem len_mono (F : FormLaws) (T : TauLaws dg) (H : HtLaws dg C) {X Y : Obj A κ} {r h : ℝ} (hX : X.IsAdmissibleObject)
    (hY : Y.IsAdmissibleObject) (h0 : 0 ≤ h) (m : Mor r h X Y) : X.len dg r ≤ Y.len dg r + 11 * C * er h (X.n + Y.n) := by
  obtain ⟨φ, hφ, near⟩ := m
  have E0 := (Real.exp_pos (2 * r)).le
  have G1 := one_le_exp_two_mul h0
  have w := Arith.word_osum_of_word hX.word hY.word
  have p0 := posDef_orthogonalSumForm hX.pos hY.pos
  have pN := posDef_add_smul_normSqForm p0 E0 (fromCols X.a (-Y.a))
  have pY := posDef_add_smul_normSqForm hY.pos E0 Y.a
  have a := height_add_height_le_height_oplus F T H hX.word hY.word (posDef_add_smul_normSqForm hX.pos E0 X.a) hY.pos pN
    (fun x => by simp [← Pi.zero_def]) fun x y => by
      simp only [QuadraticMap.add_apply, QuadraticMap.smul_apply, orthogonalSumForm_apply, normSqForm_apply, Sum.elim_inl,
        Sum.elim_inr, smul_eq_mul]
      linarith [hX.pos.nonneg x, mul_nonneg E0 (euclideanForm_nonneg (fromCols X.a (-Y.a) *ᵥ Sum.elim x y))]
  have b := lw_up F H (h := h + 1) (graphReflectionMatrix_mulVec_injective φ) (map_oplus_graphReflectionMatrix hφ) w pN (posDef_orthogonalSumForm hX.pos pY) (by linarith)
    (forall_of_forall_sumElim _ fun x y => le_exp_add_one_mul_of_le_seven ((posDef_orthogonalSumForm hX.pos pY).nonneg _) (c := 5) (by norm_num) <| by
      obtain ⟨n₁, n₂⟩ := near x
      rw [graphReflectionMatrix_mulVec_elim]
      simp only [QuadraticMap.add_apply, QuadraticMap.smul_apply, orthogonalSumForm_apply, normSqForm_apply, Sum.elim_inl,
        Sum.elim_inr, smul_eq_mul, fromCols_mulVec_sumElim, neg_mulVec, mulVec_sub]
      have e : X.a *ᵥ x + (-(Y.a *ᵥ re φ *ᵥ x) - -(Y.a *ᵥ y)) = X.a *ᵥ x - Y.a *ᵥ re φ *ᵥ x + Y.a *ᵥ y := by abel
      rw [e]
      have s₁ := sub_le_two hY.pos.nonneg (re φ *ᵥ x) y
      have s₂ := mul_le_mul_of_nonneg_left (add_le_two euclideanForm_nonneg (X.a *ᵥ x - Y.a *ᵥ re φ *ᵥ x) (Y.a *ᵥ y)) E0
      have q₁ := le_mul_of_one_le_left (hX.pos.nonneg x) G1
      have q₂ := le_mul_of_one_le_left (hY.pos.nonneg y) G1
      have z := mul_nonneg E0 (euclideanForm_nonneg (Y.a *ᵥ y))
      have q₃ := le_mul_of_one_le_left z G1
      linarith [hY.pos.nonneg y])
  have c := height_le_add_rationalIndex F H (h := h + 1) (graphReflectionMatrix_mulVec_injective φ) (map_oplus_graphReflectionMatrix hφ) w p0 p0 (by linarith)
    (forall_of_forall_sumElim _ fun x y => le_exp_add_one_mul_of_le_seven (p0.nonneg _) (c := 3) (by norm_num) <| by
      obtain ⟨n₁, -⟩ := near x
      rw [graphReflectionMatrix_mulVec_elim]
      simp only [orthogonalSumForm_apply, Sum.elim_inl, Sum.elim_inr]
      have s₁ := sub_le_two hY.pos.nonneg (re φ *ᵥ x) (re φ *ᵥ x - y)
      rw [sub_sub_cancel] at s₁
      have q₁ := le_mul_of_one_le_left (hX.pos.nonneg x) G1
      have q₂ := le_mul_of_one_le_left (hY.pos.nonneg (re φ *ᵥ x - y)) G1
      linarith [hY.pos.nonneg (re φ *ᵥ x - y)])
  have d := (abs_le.1 (H.osum _ _ _ _ hX.word hY.word hX.pos pY)).2
  obtain ⟨e₁, e₂⟩ := le_mul_errorTerm H h0 (X.n + Y.n)
  rw [card_sum] at b c
  simp only [len, n] at *
  linarith

def fib (r : ℝ) (X : Obj A κ) (Y : Obj A κ') (c : Matrix κ' X.ι ℝ) : Obj A κ :=
  { ι := X.ι ⊕ Y.ι, S := X.S.oplus Y.S,
    Q := orthogonalSumForm X.Q Y.Q + Real.exp (2 * r) • normSqForm (fromCols c (-Y.a)), a := fromCols X.a 0 }

theorem abs_height_fibre_length_le (F : FormLaws) (H : HtLaws dg C) {X : Obj A κ} {Y : Obj A κ'} {r h : ℝ} (hX : X.IsAdmissibleObject) (hY : Y.IsAdmissibleObject)
    (h0 : 0 ≤ h) (c : Matrix κ' X.ι ℝ) (hc : ∀ x, euc κ' (c *ᵥ x) ≤ Real.exp (2 * h) * euc κ (X.a *ᵥ x))
    (N : Form (X.ι ⊕ Y.ι)) (l₁ : ∀ z, orthogonalSumForm X.Q Y.Q z ≤ N z)
    (l₂ : ∀ z, N z ≤ 4 * (Real.exp (2 * h) * orthogonalSumForm X.Q Y.Q z)) :
    |HeightForForm dg (X.S.oplus Y.S : A.M.Sub _) (N + Real.exp (2 * r) • normSqForm (fromCols c Y.a)) -
      HeightForForm dg (X.S.oplus Y.S : A.M.Sub _) N + (fib r X Y c).len dg r - X.len dg r - Y.len dg r| ≤
      5 * C * er h (X.n + Y.n) := by
  have E0 := (Real.exp_pos (2 * r)).le
  have G1 := one_le_exp_two_mul h0
  have h1 : 0 ≤ h + 1 := by linarith
  have w := Arith.word_osum_of_word hX.word hY.word
  have p0 := posDef_orthogonalSumForm hX.pos hY.pos
  have pN : N.PosDef := fun z hz => (p0 z hz).trans_le (l₁ z)
  have pP := posDef_add_smul_normSqForm pN E0 (fromCols c Y.a)
  have pM := posDef_add_smul_normSqForm p0 E0 (fromCols c (-Y.a))
  have pM' := posDef_add_smul_normSqForm pM E0 (fromCols X.a (0 : Matrix κ Y.ι ℝ))
  have pX := posDef_add_smul_normSqForm hX.pos E0 X.a
  have pY := posDef_add_smul_normSqForm hY.pos E0 Y.a
  have pO := posDef_orthogonalSumForm pX pY
  have hu := graphReflectionMatrix_mulVec_injective (0 : Matrix Y.ι X.ι ℚ)
  have eu : (X.S.oplus Y.S).map (graphReflectionMatrix (0 : Matrix Y.ι X.ι ℚ)) = _ := map_oplus_graphReflectionMatrix (by simp)
  have ap : ∀ x y, re (graphReflectionMatrix (0 : Matrix Y.ι X.ι ℚ)) *ᵥ Sum.elim x y = Sum.elim x (-y) := fun x y => by
    rw [graphReflectionMatrix_mulVec_elim]; simp [re]
  have o0 : ∀ x y, orthogonalSumForm X.Q Y.Q (Sum.elim x (-y)) = orthogonalSumForm X.Q Y.Q (Sum.elim x y) := fun x y => by
    simp only [orthogonalSumForm_apply, Sum.elim_inl, Sum.elim_inr]
    exact congrArg _ (QuadraticMap.map_neg Y.Q y)
  have s0 : ∀ x y, fromCols c (-Y.a) *ᵥ Sum.elim x (-y) = fromCols c Y.a *ᵥ Sum.elim x y := fun x y => by
    simp [neg_mulVec, mulVec_neg]
  have a₁ := lw_up F H hu eu w pM pP le_rfl (forall_of_forall_sumElim _ fun x y => by
    rw [ap]
    simp only [QuadraticMap.add_apply, QuadraticMap.smul_apply, normSqForm_apply, o0, s0, mul_zero, Real.exp_zero, one_mul]
    linarith [l₁ (Sum.elim x y)])
  have a₂ := height_le_add_rationalIndex F H hu eu w pM pP h1 (forall_of_forall_sumElim _ fun x y => le_exp_add_one_mul_of_le_seven (pM.nonneg _) (c := 4) (by norm_num) <| by
    rw [ap]
    simp only [QuadraticMap.add_apply, QuadraticMap.smul_apply, normSqForm_apply, o0, s0, smul_eq_mul]
    have z := mul_nonneg E0 (euclideanForm_nonneg (fromCols c Y.a *ᵥ Sum.elim x y))
    linarith [l₂ (Sum.elim x y), le_mul_of_one_le_left z G1])
  have b₁ := lw_up F H hu eu w p0 pN le_rfl (forall_of_forall_sumElim _ fun x y => by
    rw [ap, o0, mul_zero, Real.exp_zero, one_mul]; exact l₁ _)
  have b₂ := height_le_add_rationalIndex F H hu eu w p0 pN h1 (forall_of_forall_sumElim _ fun x y => le_exp_add_one_mul_of_le_seven (p0.nonneg _) (c := 4) (by norm_num) <| by
    rw [ap, o0]; exact l₂ _)
  have c₁ := height_le_height_add_of_form_le H w pM' pO h1 (forall_of_forall_sumElim _ fun x y => le_exp_add_one_mul_of_le_seven (pO.nonneg _) (c := 3) (by norm_num) <| by
    simp only [QuadraticMap.add_apply, QuadraticMap.smul_apply, orthogonalSumForm_apply, normSqForm_apply, Sum.elim_inl,
      Sum.elim_inr, smul_eq_mul, fromCols_mulVec_sumElim, neg_mulVec, zero_mulVec, add_zero, ← sub_eq_add_neg]
    have s := mul_le_mul_of_nonneg_left (sub_le_two euclideanForm_nonneg (c *ᵥ x) (Y.a *ᵥ y)) E0
    have s' := mul_le_mul_of_nonneg_left (hc x) E0
    have z := mul_nonneg E0 (euclideanForm_nonneg (Y.a *ᵥ y))
    have z' := mul_nonneg E0 (euclideanForm_nonneg (X.a *ᵥ x))
    linarith [le_mul_of_one_le_left z G1, le_mul_of_one_le_left z' G1, hX.pos.nonneg x, hY.pos.nonneg y,
      le_mul_of_one_le_left (hX.pos.nonneg x) G1, le_mul_of_one_le_left (hY.pos.nonneg y) G1])
  have c₂ := height_le_height_add_of_form_le H w pO pM' h1 (forall_of_forall_sumElim _ fun x y => le_exp_add_one_mul_of_le_seven (pM'.nonneg _) (c := 3) (by norm_num) <| by
    simp only [QuadraticMap.add_apply, QuadraticMap.smul_apply, orthogonalSumForm_apply, normSqForm_apply, Sum.elim_inl,
      Sum.elim_inr, smul_eq_mul, fromCols_mulVec_sumElim, neg_mulVec, zero_mulVec, add_zero, ← sub_eq_add_neg]
    have s := mul_le_mul_of_nonneg_left (sub_le_two euclideanForm_nonneg (c *ᵥ x) (c *ᵥ x - Y.a *ᵥ y)) E0
    rw [sub_sub_cancel] at s
    have s' := mul_le_mul_of_nonneg_left (hc x) E0
    have z := mul_nonneg E0 (euclideanForm_nonneg (c *ᵥ x - Y.a *ᵥ y))
    have z' := mul_nonneg E0 (euclideanForm_nonneg (X.a *ᵥ x))
    linarith [le_mul_of_one_le_left z G1, le_mul_of_one_le_left z' G1, hX.pos.nonneg x, hY.pos.nonneg y,
      le_mul_of_one_le_left (hX.pos.nonneg x) G1, le_mul_of_one_le_left (hY.pos.nonneg y) G1])
  have d := abs_le.1 (H.osum _ _ _ _ hX.word hY.word pX pY)
  have d' := abs_le.1 (H.osum _ _ _ _ hX.word hY.word hX.pos hY.pos)
  obtain ⟨e₁, e₂⟩ := le_mul_errorTerm H h0 (X.n + Y.n)
  have e₃ : 0 ≤ (h + 1) * ((X.n + Y.n : ℕ) : ℝ) := by positivity
  rw [card_sum] at a₁ a₂ b₁ b₂ c₁ c₂
  have ef : (fib r X Y c).len dg r = HeightForForm dg (X.S.oplus Y.S : A.M.Sub _) (orthogonalSumForm X.Q Y.Q +
      Real.exp (2 * r) • normSqForm (fromCols c (-Y.a)) + Real.exp (2 * r) • normSqForm (fromCols X.a (0 : Matrix κ Y.ι ℝ))) -
      HeightForForm dg (X.S.oplus Y.S : A.M.Sub _) (orthogonalSumForm X.Q Y.Q + Real.exp (2 * r) • normSqForm (fromCols c (-Y.a))) := rfl
  rw [ef]
  clear ef
  simp only [len, n] at *
  rw [abs_le]
  constructor <;> linarith [d.1, d.2, d'.1, d'.2]

theorem len_modular (F : FormLaws) (H : HtLaws dg C) {X Y : Obj A κ} (r : ℝ) (hX : X.IsAdmissibleObject) (hY : Y.IsAdmissibleObject) :
    |(X.add Y).len dg r + (X.meet r Y).len dg r - X.len dg r - Y.len dg r| ≤ 5 * C * mu (X.n + Y.n) := by
  have p0 := (posDef_orthogonalSumForm hX.pos hY.pos).nonneg
  have := abs_height_fibre_length_le F H (r := r) hX hY le_rfl X.a (fun x => by simp) ((2 : ℝ) • orthogonalSumForm X.Q Y.Q)
    (fun z => by rw [QuadraticMap.smul_apply, smul_eq_mul]; linarith [p0 z])
    fun z => by rw [QuadraticMap.smul_apply, smul_eq_mul, mul_zero, Real.exp_zero]; linarith [p0 z]
  rw [er, zero_mul, zero_add] at this
  exact this

end HeightLimitLattices
