import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Lengths.MonotoneModular

open Matrix
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Fintype Obj
variable {A : Arith} {dg : Degree A} {C : ℝ} {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem fiberObject_isAdmissibleObject {X : Obj A κ} {Y : Obj A κ'} (r : ℝ) (c : Matrix κ' X.ι ℝ) (hX : X.IsAdmissibleObject) (hY : Y.IsAdmissibleObject) :
    (fib r X Y c).IsAdmissibleObject :=
  ⟨Arith.word_osum_of_word hX.word hY.word, posDef_add_smul_normSqForm (posDef_orthogonalSumForm hX.pos hY.pos) (Real.exp_pos _).le _,
    forall_of_forall_sumElim _ fun x y => by
      change euc κ (fromCols X.a (0 : Matrix κ Y.ι ℝ) *ᵥ Sum.elim x y) ≤
        X.Q x + Y.Q y + Real.exp (2 * r) * euc κ' (fromCols c (-Y.a) *ᵥ Sum.elim x y)
      rw [fromCols_mulVec_sumElim, zero_mulVec, add_zero]
      linarith [hX.le x, hY.pos.nonneg y,
        mul_nonneg (Real.exp_pos (2 * r)).le (euclideanForm_nonneg (fromCols c (-Y.a) *ᵥ Sum.elim x y))]⟩

theorem selectionMatrix_mulVec {ι μ : Type} [Fintype ι] (f : μ → ι) (x : ι → ℝ) : re (sel ℚ f) *ᵥ x = x ∘ f := by
  classical
  funext k
  simp [re, sel, mulVec, dotProduct, apply_ite]

theorem fib_fst {X : Obj A κ} {Y : Obj A κ'} (r : ℝ) (c : Matrix κ' X.ι ℝ) (hX : X.IsAdmissibleObject) (hY : Y.IsAdmissibleObject) :
    Mor r 0 (fib r X Y c) X := by
  refine ⟨sel ℚ (Sum.inl : X.ι → X.ι ⊕ Y.ι), fun _ hw => ?_, forall_of_forall_sumElim _ fun x y => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := PP.Sub.mem_map_selection_iff.1 hw
    exact (PP.Sub.mem_oplus.1 hz).1
  · have e : re (sel ℚ (Sum.inl : X.ι → X.ι ⊕ Y.ι)) *ᵥ Sum.elim x y = x := selectionMatrix_mulVec _ _
    have z := mul_nonneg (Real.exp_pos (2 * r)).le (euclideanForm_nonneg (fromCols c (-Y.a) *ᵥ Sum.elim x y))
    change X.Q (re (sel ℚ (Sum.inl : X.ι → X.ι ⊕ Y.ι)) *ᵥ Sum.elim x y) ≤ Real.exp (2 * 0) *
        (X.Q x + Y.Q y + Real.exp (2 * r) * euc κ' (fromCols c (-Y.a) *ᵥ Sum.elim x y)) ∧
      Real.exp (2 * r) * euc κ (fromCols X.a (0 : Matrix κ Y.ι ℝ) *ᵥ Sum.elim x y -
        X.a *ᵥ (re (sel ℚ (Sum.inl : X.ι → X.ι ⊕ Y.ι)) *ᵥ Sum.elim x y)) ≤ Real.exp (2 * 0) *
        (X.Q x + Y.Q y + Real.exp (2 * r) * euc κ' (fromCols c (-Y.a) *ᵥ Sum.elim x y))
    rw [e, fromCols_mulVec_sumElim X.a, zero_mulVec, add_zero, sub_self, QuadraticMap.map_zero, mul_zero, mul_zero,
      Real.exp_zero, one_mul]
    constructor <;> linarith [hX.pos.nonneg x, hY.pos.nonneg y]

theorem fib_snd {X : Obj A κ} {Y : Obj A κ'} (r : ℝ) (t : Matrix κ' κ ℝ) (hX : X.IsAdmissibleObject) (hY : Y.IsAdmissibleObject) :
    Mor r 0 ((fib r X Y (t * X.a)).map t) Y := by
  refine ⟨sel ℚ (Sum.inr : Y.ι → X.ι ⊕ Y.ι), fun _ hw => ?_, forall_of_forall_sumElim _ fun x y => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := PP.Sub.mem_map_selection_iff.1 hw
    exact (PP.Sub.mem_oplus.1 hz).2
  · have e : re (sel ℚ (Sum.inr : Y.ι → X.ι ⊕ Y.ι)) *ᵥ Sum.elim x y = y := selectionMatrix_mulVec _ _
    change Y.Q (re (sel ℚ (Sum.inr : Y.ι → X.ι ⊕ Y.ι)) *ᵥ Sum.elim x y) ≤ Real.exp (2 * 0) *
        (X.Q x + Y.Q y + Real.exp (2 * r) * euc κ' (fromCols (t * X.a) (-Y.a) *ᵥ Sum.elim x y) +
          euc κ' ((t * fromCols X.a (0 : Matrix κ Y.ι ℝ)) *ᵥ Sum.elim x y)) ∧
      Real.exp (2 * r) * euc κ' ((t * fromCols X.a (0 : Matrix κ Y.ι ℝ)) *ᵥ Sum.elim x y -
        Y.a *ᵥ (re (sel ℚ (Sum.inr : Y.ι → X.ι ⊕ Y.ι)) *ᵥ Sum.elim x y)) ≤ Real.exp (2 * 0) *
        (X.Q x + Y.Q y + Real.exp (2 * r) * euc κ' (fromCols (t * X.a) (-Y.a) *ᵥ Sum.elim x y) +
          euc κ' ((t * fromCols X.a (0 : Matrix κ Y.ι ℝ)) *ᵥ Sum.elim x y))
    simp only [e, ← mulVec_mulVec, fromCols_mulVec_sumElim, zero_mulVec, add_zero, neg_mulVec, ← sub_eq_add_neg,
      mul_zero, Real.exp_zero, one_mul]
    have z := mul_nonneg (Real.exp_pos (2 * r)).le (euclideanForm_nonneg (t *ᵥ X.a *ᵥ x - Y.a *ᵥ y))
    constructor <;> linarith [hX.pos.nonneg x, hY.pos.nonneg y, euclideanForm_nonneg (t *ᵥ X.a *ᵥ x)]

theorem fib_lift {X : Obj A κ} {Y : Obj A κ'} (r : ℝ) {h : ℝ} {t : Matrix κ' κ ℝ} (hX : X.IsAdmissibleObject) (hY : Y.IsAdmissibleObject)
    (h0 : 0 ≤ h) (ht : Bd h t) : Mor r (h + 1) (X.meet r (Y.comap r t)) (fib r X Y (t * X.a)) := by
  classical
  refine ⟨sel ℚ (Sum.map id Sum.inl : X.ι ⊕ Y.ι → X.ι ⊕ (Y.ι ⊕ κ)), fun _ hw => ?_,
    forall_of_forall_sumElim _ fun x => forall_of_forall_sumElim _ fun y v => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := PP.Sub.mem_map_selection_iff.1 hw
    exact PP.Sub.mem_oplus.2 ⟨(PP.Sub.mem_oplus.1 hz).1, (PP.Sub.mem_oplus.1 (PP.Sub.mem_oplus.1 hz).2).1⟩
  · have e : re (sel ℚ (Sum.map id Sum.inl : X.ι ⊕ Y.ι → X.ι ⊕ (Y.ι ⊕ κ))) *ᵥ Sum.elim x (Sum.elim y v) =
        Sum.elim x y := by
      rw [selectionMatrix_mulVec]; funext j; cases j <;> rfl
    have eQ : (X.meet r (Y.comap r t)).Q (Sum.elim x (Sum.elim y v)) = X.Q x + (Y.Q y + euc κ v +
        Real.exp (2 * r) * euc κ' (Y.a *ᵥ y - t *ᵥ v)) + Real.exp (2 * r) * euc κ (X.a *ᵥ x - v) := by
      change X.Q x + (Y.Q y + euc κ v + Real.exp (2 * r) * euc κ' (fromCols Y.a (-t) *ᵥ Sum.elim y v)) +
        Real.exp (2 * r) * euc κ (fromCols X.a (-fromCols (0 : Matrix κ Y.ι ℝ) (1 : Matrix κ κ ℝ)) *ᵥ
          Sum.elim x (Sum.elim y v)) = _
      simp only [fromCols_mulVec_sumElim, neg_mulVec, zero_mulVec, one_mulVec, zero_add, ← sub_eq_add_neg]
    have E0 := (Real.exp_pos (2 * r)).le
    have G1 := one_le_exp_two_mul h0
    have z₁ := mul_nonneg E0 (euclideanForm_nonneg (Y.a *ᵥ y - t *ᵥ v))
    have z₂ := mul_nonneg E0 (euclideanForm_nonneg (X.a *ᵥ x - v))
    have nn : 0 ≤ (X.meet r (Y.comap r t)).Q (Sum.elim x (Sum.elim y v)) := by
      rw [eQ]; linarith [hX.pos.nonneg x, hY.pos.nonneg y, euclideanForm_nonneg v]
    constructor
    · refine le_exp_add_one_mul_of_le_seven nn (c := 2) (by norm_num) ?_
      erw [e]
      rw [eQ]
      change X.Q x + Y.Q y + Real.exp (2 * r) * euc κ' (fromCols (t * X.a) (-Y.a) *ᵥ Sum.elim x y) ≤ _
      have e' : fromCols (t * X.a) (-Y.a) *ᵥ Sum.elim x y = t *ᵥ (X.a *ᵥ x - v) - (Y.a *ᵥ y - t *ᵥ v) := by
        rw [fromCols_mulVec_sumElim, neg_mulVec, mulVec_sub, mulVec_mulVec]; abel
      rw [e']
      have s := mul_le_mul_of_nonneg_left (sub_le_two euclideanForm_nonneg (t *ᵥ (X.a *ᵥ x - v)) (Y.a *ᵥ y - t *ᵥ v)) E0
      have s' := mul_le_mul_of_nonneg_left (ht (X.a *ᵥ x - v)) E0
      linarith [le_mul_of_one_le_left z₁ G1, hX.pos.nonneg x, hY.pos.nonneg y, euclideanForm_nonneg v,
        le_mul_of_one_le_left (hX.pos.nonneg x) G1, le_mul_of_one_le_left (hY.pos.nonneg y) G1,
        le_mul_of_one_le_left (euclideanForm_nonneg v) G1]
    · erw [e]
      refine le_trans (le_of_eq ?_) (mul_nonneg (Real.exp_pos _).le nn)
      change Real.exp (2 * r) * euc κ (fromCols X.a (0 : Matrix κ (Y.ι ⊕ κ) ℝ) *ᵥ Sum.elim x (Sum.elim y v) -
        fromCols X.a (0 : Matrix κ Y.ι ℝ) *ᵥ Sum.elim x y) = 0
      simp

theorem errorTerm_add_three_two_mul_le {h : ℝ} (h0 : 0 ≤ h) (m : ℕ) : er (h + 3) (2 * m) ≤ 10 * er h m := by
  have := mul_nonneg h0 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  simp only [er]; push_cast
  linarith [mu_two_mul m, le_mu m]

theorem len_rank (F : FormLaws) (T : TauLaws dg) (H : HtLaws dg C) (M : MorLaws A) (M' : MapLaws A)
    {X : Obj A κ} {Y : Obj A κ'} {t : Matrix κ' κ ℝ} {r h : ℝ} (hX : X.IsAdmissibleObject) (hY : Y.IsAdmissibleObject) (h0 : 0 ≤ h) (ht : Bd h t) :
    |((X.map t).add Y).len dg r + (X.meet r (Y.comap r t)).len dg r - X.len dg r - Y.len dg r| ≤
      115 * C * er h (X.n + Y.n + card κ) := by
  have G1 := one_le_exp_two_mul h0
  have hc : ∀ x, euc κ' ((t * X.a) *ᵥ x) ≤ Real.exp (2 * h) * euc κ (X.a *ᵥ x) := fun x => by
    rw [← mulVec_mulVec]; exact ht _
  have a := abs_height_fibre_length_le F H (r := r) hX hY h0 (t * X.a) hc ((2 : ℝ) • orthogonalSumForm (X.Q + normSqForm (t * X.a)) Y.Q)
    (forall_of_forall_sumElim _ fun x y => by
      change X.Q x + Y.Q y ≤ 2 * (X.Q x + euc κ' ((t * X.a) *ᵥ x) + Y.Q y)
      linarith [hX.pos.nonneg x, hY.pos.nonneg y, euclideanForm_nonneg ((t * X.a) *ᵥ x)])
    (forall_of_forall_sumElim _ fun x y => by
      change 2 * (X.Q x + euc κ' ((t * X.a) *ᵥ x) + Y.Q y) ≤ 4 * (Real.exp (2 * h) * (X.Q x + Y.Q y))
      linarith [hc x, mul_le_mul_of_nonneg_left (hX.le x) (Real.exp_pos (2 * h)).le, hY.pos.nonneg y,
        le_mul_of_one_le_left (hX.pos.nonneg x) G1, le_mul_of_one_le_left (hY.pos.nonneg y) G1])
  change |((X.map t).add Y).len dg r + _ - _ - _| ≤ _ at a
  have hP := fiberObject_isAdmissibleObject r (t * X.a) hX hY
  have hZ := M.admissible_meet r hX (M.admissible_comap r t hY)
  have h3 : 0 ≤ h + 3 := by linarith
  have b := len_mono F T H hZ hP h3 (M.mono hZ (by linarith) (fib_lift r hX hY h0 ht))
  have c := len_mono F T H hP hZ h3 (M.mono hP (by linarith) (M.inf hP
    (M.mono hP (by linarith) (fib_fst r _ hX hY)) (M'.gc₁ hP le_rfl h0 ht (fib_snd r t hX hY))))
  have n₁ : (fib r X Y (t * X.a)).n = X.n + Y.n := card_sum
  have n₂ : (X.meet r (Y.comap r t)).n = X.n + (Y.n + card κ) := card_sum.trans (congrArg _ card_sum)
  rw [n₁, n₂] at b c
  rw [add_comm (X.n + Y.n)] at c
  have C0 : 0 ≤ C := by linarith [H.one_le]
  have e₁ := mul_le_mul_of_nonneg_left ((errorTerm_mono h3 le_rfl (show X.n + (Y.n + card κ) + (X.n + Y.n) ≤
    2 * (X.n + Y.n + card κ) by omega)).trans (errorTerm_add_three_two_mul_le h0 _)) C0
  have e₂ := mul_le_mul_of_nonneg_left (errorTerm_mono h0 le_rfl (show X.n + Y.n ≤ X.n + Y.n + card κ by omega)) C0
  rw [abs_le] at a ⊢
  constructor <;> linarith [a.1, a.2]

end HeightLimitLattices
