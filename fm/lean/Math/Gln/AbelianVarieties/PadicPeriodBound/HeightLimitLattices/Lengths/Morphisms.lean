import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Lengths.BlockMatrices

open Matrix
noncomputable section
namespace HeightLimitLattices
open AbcFoundations Obj Classical
variable {A : Arith} {κ κ' : Type} [Fintype κ] [Fintype κ'] {X Y Z : Obj A κ} {r h h' : ℝ}

theorem exp_smul_normSqForm_nonneg {ι : Type} [Fintype ι] (r : ℝ) (a : Matrix κ ι ℝ) (x) : 0 ≤ (Real.exp r • normSqForm a) x :=
  mul_nonneg (Real.exp_pos _).le (euclideanForm_nonneg _)
theorem add_Q (x : X.ι ⊕ Y.ι → ℝ) :
    (X.add Y).Q x = 2 * (X.Q (fun i => x (.inl i)) + Y.Q fun i => x (.inr i)) := rfl
theorem add_a (x : X.ι ⊕ Y.ι → ℝ) :
    (X.add Y).a *ᵥ x = X.a *ᵥ (fun i => x (.inl i)) + Y.a *ᵥ fun i => x (.inr i) := cols_mulVec _ _ _
theorem meet_Q (x : X.ι ⊕ Y.ι → ℝ) : (X.meet r Y).Q x = X.Q (fun i => x (.inl i)) + Y.Q (fun i => x (.inr i)) +
    Real.exp (2 * r) * euc κ (X.a *ᵥ (fun i => x (.inl i)) - Y.a *ᵥ fun i => x (.inr i)) := by
  rw [sub_eq_add_neg, ← neg_mulVec, ← cols_mulVec]; rfl
theorem meet_a (x : X.ι ⊕ Y.ι → ℝ) : (X.meet r Y).a *ᵥ x = X.a *ᵥ (fun i => x (.inl i)) :=
  (cols_mulVec _ _ _).trans (by simp)
theorem map_Q (t : Matrix κ' κ ℝ) (x : X.ι → ℝ) : (X.map t).Q x = X.Q x + euc κ' (t *ᵥ (X.a *ᵥ x)) := by
  rw [mulVec_mulVec]; rfl
theorem map_a (t : Matrix κ' κ ℝ) (x : X.ι → ℝ) : (X.map t).a *ᵥ x = t *ᵥ (X.a *ᵥ x) :=
  (mulVec_mulVec _ _ _).symm
theorem comap_Q (t : Matrix κ κ' ℝ) (x : Y.ι ⊕ κ' → ℝ) : (Y.comap r t).Q x =
    Y.Q (fun i => x (.inl i)) + euc κ' (fun i => x (.inr i)) +
    Real.exp (2 * r) * euc κ (Y.a *ᵥ (fun i => x (.inl i)) - t *ᵥ fun i => x (.inr i)) := by
  rw [sub_eq_add_neg, ← neg_mulVec, ← cols_mulVec]; rfl
theorem comap_a (t : Matrix κ κ' ℝ) (x : Y.ι ⊕ κ' → ℝ) : (Y.comap r t).a *ᵥ x = fun i => x (.inr i) :=
  (cols_mulVec _ _ _).trans (by simp)
theorem mor_of (φ : Matrix Y.ι X.ι ℚ) (hS : X.S.map φ ≤ Y.S) (f : (X.ι → ℝ) → Y.ι → ℝ) (hf : ∀ x, re φ *ᵥ x = f x)
    (H : ∀ x, Y.Q (f x) ≤ Real.exp (2 * h) * X.Q x ∧
      Real.exp (2 * r) * euc κ (X.a *ᵥ x - Y.a *ᵥ f x) ≤ Real.exp (2 * h) * X.Q x) : Mor r h X Y :=
  ⟨φ, hS, fun x => by rw [Near, hf]; exact H x⟩
theorem rows_eq {ι μ μ' : Type} [Fintype ι] (a : Matrix μ ι ℚ) (b : Matrix μ' ι ℚ) (x : ι → ℝ) :
    re (fromRows a b) *ᵥ x = Sum.elim (re a *ᵥ x) (re b *ᵥ x) := by ext (i | i) <;> rfl
theorem one_eq {ι : Type} [Fintype ι] (x : ι → ℝ) : re (1 : Matrix ι ι ℚ) *ᵥ x = x := by simp

theorem mor_trans (hX : X.IsAdmissibleObject) (h0' : 0 ≤ h') (m : Mor r h X Y) (m' : Mor r h' Y Z) : Mor r (h + h' + 1) X Z := by
  obtain ⟨φ, hφ, n⟩ := m
  obtain ⟨ψ, hψ, n'⟩ := m'
  refine mor_of (ψ * φ) ?_ _ (re_mul_vec ψ φ) fun x => ?_
  · rw [← PP.Sub.map_map]; exact (PP.Sub.map_mono _ hφ).trans hψ
  obtain ⟨a₁, a₂⟩ := n x
  obtain ⟨b₁, b₂⟩ := n' (re φ *ᵥ x)
  have q := mul_nonneg (Real.exp_pos (2 * h)).le (hX.pos.nonneg x)
  have e := mul_le_mul_of_nonneg_right (exp_succ (h + h')) (hX.pos.nonneg x)
  rw [exp_two_add h h'] at e
  have c := mul_le_mul_of_nonneg_left a₁ (Real.exp_pos (2 * h')).le
  have d := mul_le_mul_of_nonneg_right (one_le_exp₂ h0') q
  have t := mul_le_mul_of_nonneg_left (tri_le_two euclideanForm_nonneg (X.a *ᵥ x) (Y.a *ᵥ (re φ *ᵥ x))
    (Z.a *ᵥ (re ψ *ᵥ (re φ *ᵥ x)))) (Real.exp_pos (2 * r)).le
  constructor <;> linarith
theorem mor_inl (r) (hX : X.IsAdmissibleObject) : Mor r 1 X (X.add Y) := by
  refine mor_of (Y := X.add Y) (fromRows 1 0) (map_rows_le (map_one_le le_rfl) (map_zero_le _ _))
    (fun x => Sum.elim x 0) (fun x => (rows_eq _ _ x).trans (by simp)) fun x => ?_
  have e := mul_le_mul_of_nonneg_right seven_le (hX.pos.nonneg x)
  have q := hX.pos.nonneg x
  rw [add_Q, add_a]
  change 2 * (X.Q x + Y.Q 0) ≤ _ ∧ _ * euc κ (_ - (X.a *ᵥ x + Y.a *ᵥ 0)) ≤ _
  simp only [mulVec_zero, add_zero, sub_self, map_zero, mul_zero, mul_one]
  constructor <;> linarith
theorem mor_inr (r) (hY : Y.IsAdmissibleObject) : Mor r 1 Y (X.add Y) := by
  refine mor_of (Y := X.add Y) (fromRows 0 1) (map_rows_le (map_zero_le _ _) (map_one_le le_rfl))
    (fun x => Sum.elim 0 x) (fun x => (rows_eq _ _ x).trans (by simp)) fun x => ?_
  have e := mul_le_mul_of_nonneg_right seven_le (hY.pos.nonneg x)
  have q := hY.pos.nonneg x
  rw [add_Q, add_a]
  change 2 * (X.Q 0 + Y.Q x) ≤ _ ∧ _ * euc κ (_ - (X.a *ᵥ 0 + Y.a *ᵥ x)) ≤ _
  simp only [mulVec_zero, zero_add, sub_self, map_zero, mul_zero, mul_one]
  constructor <;> linarith
theorem mor_sup (hZ : Z.IsAdmissibleObject) (m : Mor r h X Z) (m' : Mor r h Y Z) : Mor r h (X.add Y) Z := by
  obtain ⟨φ, hφ, n⟩ := m
  obtain ⟨ψ, hψ, n'⟩ := m'
  refine mor_of (X := X.add Y) (fromCols φ ψ) (map_cols_le hφ hψ) _ (re_cols φ ψ) fun x => ?_
  obtain ⟨a₁, a₂⟩ := n fun i => x (.inl i)
  obtain ⟨b₁, b₂⟩ := n' fun i => x (.inr i)
  rw [add_Q x, add_a x, mulVec_add, add_sub_add_comm]
  exact ⟨(add_le_two hZ.pos.nonneg _ _).trans (by linarith),
    (mul_le_mul_of_nonneg_left (add_le_two euclideanForm_nonneg _ _) (Real.exp_pos _).le).trans (by linarith)⟩
theorem mor_fst (r) (hX : X.IsAdmissibleObject) (hY : Y.IsAdmissibleObject) : Mor r 0 (X.meet r Y) X := by
  refine mor_of (X := X.meet r Y) (fromCols 1 0) (map_cols_le (map_one_le le_rfl) (map_zero_le _ _))
    (fun x i => x (.inl i)) (fun x => (re_cols _ _ x).trans (by simp)) fun x => ?_
  rw [meet_Q x, meet_a x]
  simp only [sub_self, map_zero, mul_zero, Real.exp_zero, one_mul]
  have := mul_nonneg (Real.exp_pos (2 * r)).le
    (euclideanForm_nonneg (X.a *ᵥ (fun i => x (.inl i)) - Y.a *ᵥ fun i => x (.inr i)))
  constructor <;> linarith [hX.pos.nonneg fun i => x (.inl i), hY.pos.nonneg fun i => x (.inr i)]
theorem mor_snd (r) (hX : X.IsAdmissibleObject) (hY : Y.IsAdmissibleObject) : Mor r 0 (X.meet r Y) Y := by
  refine mor_of (X := X.meet r Y) (fromCols 0 1) (map_cols_le (map_zero_le _ _) (map_one_le le_rfl))
    (fun x i => x (.inr i)) (fun x => (re_cols _ _ x).trans (by simp)) fun x => ?_
  rw [meet_Q x, meet_a x]
  simp only [mul_zero, Real.exp_zero, one_mul]
  have := mul_nonneg (Real.exp_pos (2 * r)).le
    (euclideanForm_nonneg (X.a *ᵥ (fun i => x (.inl i)) - Y.a *ᵥ fun i => x (.inr i)))
  constructor <;> linarith [hX.pos.nonneg fun i => x (.inl i), hY.pos.nonneg fun i => x (.inr i)]
theorem mor_inf (hZ : Z.IsAdmissibleObject) (m : Mor r h Z X) (m' : Mor r h Z Y) : Mor r (h + 1) Z (X.meet r Y) := by
  obtain ⟨φ, hφ, n⟩ := m
  obtain ⟨ψ, hψ, n'⟩ := m'
  refine mor_of (Y := X.meet r Y) (fromRows φ ψ) (map_rows_le hφ hψ) _ (rows_eq φ ψ) fun x => ?_
  obtain ⟨a₁, a₂⟩ := n x
  obtain ⟨b₁, b₂⟩ := n' x
  rw [meet_Q, meet_a]
  change X.Q (re φ *ᵥ x) + Y.Q (re ψ *ᵥ x) + _ * euc κ (X.a *ᵥ (re φ *ᵥ x) - Y.a *ᵥ (re ψ *ᵥ x)) ≤ _ ∧
    _ * euc κ (_ - X.a *ᵥ (re φ *ᵥ x)) ≤ _
  have q := mul_nonneg (Real.exp_pos (2 * h)).le (hZ.pos.nonneg x)
  have e := mul_le_mul_of_nonneg_right (exp_succ h) (hZ.pos.nonneg x)
  have t := mul_le_mul_of_nonneg_left (tri_le_two euclideanForm_nonneg (X.a *ᵥ (re φ *ᵥ x)) (Z.a *ᵥ x)
    (Y.a *ᵥ (re ψ *ᵥ x))) (Real.exp_pos (2 * r)).le
  rw [form_sub_comm _ _ (Z.a *ᵥ x)] at t
  constructor <;> linarith
theorem mor_top (F : FormLaws) (r) (hX : X.IsAdmissibleObject) : Mor r 1 X (top A κ) := by
  obtain ⟨φ, hφ⟩ := F.near X.a X.Q ((1 + Real.exp (2 * r)) • euc κ) 1 hX.pos one_pos
  refine ⟨φ, le_top (α := A.M.Sub κ), fun x => ?_⟩
  have a : (1 + Real.exp (2 * r)) * euc κ (X.a *ᵥ x - re φ *ᵥ x) ≤ 1 * X.Q x := hφ x
  change euc κ (re φ *ᵥ x) ≤ _ ∧ _ * euc κ (_ - (1 : Matrix κ κ ℝ) *ᵥ (re φ *ᵥ x)) ≤ _
  have b := sub_le_two euclideanForm_nonneg (X.a *ᵥ x) (X.a *ᵥ x - re φ *ᵥ x)
  have c := euclideanForm_nonneg (X.a *ᵥ x - re φ *ᵥ x)
  have d := mul_nonneg (Real.exp_pos (2 * r)).le c
  have e := mul_le_mul_of_nonneg_right seven_le (hX.pos.nonneg x)
  rw [sub_sub_cancel] at b
  rw [one_mulVec, mul_one]
  constructor <;> linarith [hX.le x, hX.pos.nonneg x]
theorem mor_on (r) {S S'} (hX : X.IsAdmissibleObject) (hS : S ≤ S') : Mor r 0 (X.on S) (X.on S') := by
  refine mor_of (X := X.on S) (Y := X.on S') (1 : Matrix X.ι X.ι ℚ) (map_one_le hS) (fun x => x) one_eq fun x => ?_
  change X.Q x ≤ _ * X.Q x ∧ _ * euc κ (X.a *ᵥ x - X.a *ᵥ x) ≤ _ * X.Q x
  simpa using hX.pos.nonneg x

theorem morLaws (F : FormLaws) (A : Arith) : MorLaws A where
  ok_add hX hY := ⟨Arith.word_osum_of_word hX.word hY.word, (posDef_orthogonalSumForm hX.pos hY.pos).smul two_pos, fun x => by
    rw [add_Q x, add_a x]
    exact (add_le_two euclideanForm_nonneg _ _).trans (by linarith [hX.le fun i => x (.inl i), hY.le fun i => x (.inr i)])⟩
  admissible_meet r hX hY := ⟨Arith.word_osum_of_word hX.word hY.word,
    posDef_add (posDef_orthogonalSumForm hX.pos hY.pos) (exp_smul_normSqForm_nonneg _ _), fun x => by
    rw [meet_Q x, meet_a x, add_assoc]
    exact (hX.le _).trans (le_add_of_nonneg_right (add_nonneg (hY.pos.nonneg _)
      (mul_nonneg (Real.exp_pos _).le (euclideanForm_nonneg _))))⟩
  admissible_plain h := ⟨h, euclideanForm_posDef, fun x => (congrArg (euc _) (one_mulVec x)).le⟩
  ok_bot κ _ := ⟨Arith.word_bot, fun x hx => (hx (funext fun i => Empty.elim i)).elim, fun (x : Empty → ℝ) => by
    change euc κ ((0 : Matrix κ Empty ℝ) *ᵥ x) ≤ 0
    simp⟩
  ok_map t hX := ⟨hX.word, posDef_add hX.pos fun _ => euclideanForm_nonneg _, fun x => by
    rw [map_Q t x, map_a t x]; exact le_add_of_nonneg_left (hX.pos.nonneg x)⟩
  admissible_comap r t hY := ⟨Arith.word_osum_of_word hY.word Arith.word_top,
    posDef_add (posDef_orthogonalSumForm hY.pos euclideanForm_posDef) (exp_smul_normSqForm_nonneg _ _), fun x => by
    rw [comap_Q t x, comap_a t x]
    exact (le_add_of_nonneg_left (hY.pos.nonneg _)).trans (le_add_of_nonneg_right
      (mul_nonneg (Real.exp_pos _).le (euclideanForm_nonneg _)))⟩
  mono hX hh := fun ⟨φ, hφ, n⟩ => ⟨φ, hφ, fun x =>
    have e := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hh two_pos.le))
      (hX.pos.nonneg x)
    ⟨(n x).1.trans e, (n x).2.trans e⟩⟩
  refl r hX := mor_on r hX le_rfl
  on r _ _ hX hS := mor_on r hX hS
  trans hX _ h0' := mor_trans hX h0'
  inl := mor_inl
  inr := mor_inr
  sup := mor_sup
  fst := mor_fst
  snd := mor_snd
  inf := mor_inf
  top := mor_top F
  bot X r := ⟨0, map_zero_le _ _, fun x => by
    obtain rfl : x = 0 := funext fun i => Empty.elim i
    simp [Near]⟩
  ren g := fun ⟨φ, hφ, n⟩ => ⟨φ, ((A.act.hom g).app_map φ _).ge.trans ((A.act.hom g).mono hφ), n⟩

end HeightLimitLattices
