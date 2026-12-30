import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Lengths.Morphisms

open Matrix
noncomputable section
namespace HeightLimitLattices
open AbcFoundations Obj Classical
variable {A : Arith} {κ κ' κ'' : Type} [Fintype κ] [Fintype κ'] [Fintype κ''] {r h h' : ℝ}

theorem bd_le {X : Obj A κ} {t : Matrix κ' κ ℝ} (hX : X.IsAdmissibleObject) (ht : Bd h t) (x) :
    euc κ' (t *ᵥ (X.a *ᵥ x)) ≤ Real.exp (2 * h) * X.Q x :=
  (ht _).trans (mul_le_mul_of_nonneg_left (hX.le x) (Real.exp_pos _).le)
theorem mor_map {X Y : Obj A κ} {t : Matrix κ' κ ℝ} (hX : X.IsAdmissibleObject) (hY : Y.IsAdmissibleObject) (h0 : 0 ≤ h') (ht : Bd h' t)
    (m : Mor r h X Y) : Mor r (h + h' + 1) (X.map t) (Y.map t) := by
  obtain ⟨φ, hφ, n⟩ := m
  refine mor_of (X := X.map t) (Y := Y.map t) φ hφ (fun x => re φ *ᵥ x) (fun _ => rfl) fun (x : X.ι → ℝ) => ?_
  obtain ⟨a₁, a₂⟩ := n x
  erw [map_Q t x, map_a t x, map_Q t (re φ *ᵥ x), map_a t (re φ *ᵥ x)]
  rw [← mulVec_sub]
  have q := mul_nonneg (Real.exp_pos (2 * h)).le (hX.pos.nonneg x)
  have e := mul_le_mul_of_nonneg_right (exp_succ (h + h')) (hX.pos.nonneg x)
  rw [exp_two_add h h'] at e
  have c := mul_le_mul_of_nonneg_left a₁ (Real.exp_pos (2 * h')).le
  have c' := mul_le_mul_of_nonneg_left a₂ (Real.exp_pos (2 * h')).le
  have d := mul_le_mul_of_nonneg_right (one_le_exp₂ h0) q
  have b := bd_le hY ht (re φ *ᵥ x)
  have b' := mul_le_mul_of_nonneg_left (ht (X.a *ᵥ x - Y.a *ᵥ (re φ *ᵥ x))) (Real.exp_pos (2 * r)).le
  have z := mul_nonneg (Real.exp_pos (2 * (h + h' + 1))).le (euclideanForm_nonneg (t *ᵥ (X.a *ᵥ x)))
  constructor <;> linarith
theorem mor_comap {X Y : Obj A κ'} (t : Matrix κ' κ ℝ) (hX : X.IsAdmissibleObject) (h0 : 0 ≤ h) (m : Mor r h X Y) :
    Mor r (h + 1) (X.comap r t) (Y.comap r t) := by
  obtain ⟨φ, hφ, n⟩ := m
  refine mor_of (X := X.comap r t) (Y := Y.comap r t) (fromRows (fromCols φ 0) (fromCols 0 1))
    (map_rows_le (map_cols_le hφ (map_zero_le _ _)) le_top)
    (fun x => Sum.elim (re φ *ᵥ fun i => x (.inl i)) fun i => x (.inr i))
    (fun (x : X.ι ⊕ κ → ℝ) => (rows_eq (ι := X.ι ⊕ κ) _ _ x).trans (by simp [re_cols])) fun (x : X.ι ⊕ κ → ℝ) => ?_
  obtain ⟨a₁, a₂⟩ := n fun i => x (.inl i)
  rw [comap_Q t x, comap_a t x, comap_Q, comap_a]
  generalize (fun i => x (.inl i)) = u at *
  generalize (fun i => x (.inr i)) = v at *
  change Y.Q (re φ *ᵥ u) + euc κ v + _ * euc κ' (Y.a *ᵥ (re φ *ᵥ u) - t *ᵥ v) ≤ _ ∧ _ * euc κ (v - v) ≤ _
  have q := mul_nonneg (Real.exp_pos (2 * h)).le (hX.pos.nonneg u)
  have z := mul_nonneg (Real.exp_pos (2 * r)).le (euclideanForm_nonneg (X.a *ᵥ u - t *ᵥ v))
  have v0 := euclideanForm_nonneg v
  have e := mul_le_mul_of_nonneg_right (exp_succ h) (add_nonneg (add_nonneg (hX.pos.nonneg u) v0) z)
  have d := mul_le_mul_of_nonneg_right (one_le_exp₂ h0) (add_nonneg v0 z)
  have s := mul_le_mul_of_nonneg_left (tri_le_two euclideanForm_nonneg (Y.a *ᵥ (re φ *ᵥ u)) (X.a *ᵥ u) (t *ᵥ v))
    (Real.exp_pos (2 * r)).le
  rw [form_sub_comm _ _ (X.a *ᵥ u)] at s
  rw [sub_self, map_zero, mul_zero]
  constructor <;> linarith
theorem mor_gc₁ (F : FormLaws) {X : Obj A κ} {Y : Obj A κ'} {t : Matrix κ' κ ℝ} (hX : X.IsAdmissibleObject) (h0 : 0 ≤ h)
    (h0' : 0 ≤ h') (ht : Bd h' t) (m : Mor r h (X.map t) Y) : Mor r (h + h' + 2) X (Y.comap r t) := by
  obtain ⟨φ : Matrix Y.ι X.ι ℚ, hφ, n⟩ := m
  obtain ⟨ψ, hψ⟩ := F.near X.a X.Q ((1 + Real.exp (2 * r)) • euc κ) 1 hX.pos one_pos
  refine mor_of (Y := Y.comap r t) (fromRows φ ψ) (map_rows_le hφ le_top) _ (rows_eq φ ψ) fun x => ?_
  obtain ⟨a₁, a₂⟩ := n x
  rw [map_Q t x] at a₁ a₂
  rw [map_a t x] at a₂
  change Y.Q (re φ *ᵥ x) ≤ _ at a₁
  change _ * euc κ' (_ - Y.a *ᵥ (re φ *ᵥ x)) ≤ _ at a₂
  have a : (1 + Real.exp (2 * r)) * euc κ (X.a *ᵥ x - re ψ *ᵥ x) ≤ 1 * X.Q x := hψ x
  rw [comap_Q, comap_a]
  change Y.Q (re φ *ᵥ x) + euc κ (re ψ *ᵥ x) + _ * euc κ' (Y.a *ᵥ (re φ *ᵥ x) - t *ᵥ (re ψ *ᵥ x)) ≤ _ ∧
    _ * euc κ (_ - re ψ *ᵥ x) ≤ _
  have q0 := hX.pos.nonneg x
  have b := sub_le_two euclideanForm_nonneg (X.a *ᵥ x) (X.a *ᵥ x - re ψ *ᵥ x)
  have c := euclideanForm_nonneg (X.a *ᵥ x - re ψ *ᵥ x)
  have d := mul_nonneg (Real.exp_pos (2 * r)).le c
  rw [sub_sub_cancel] at b
  have e := mul_le_mul_of_nonneg_right (exp_succ₂ (h + h')) q0
  rw [exp_two_add h h'] at e
  have q := mul_le_mul_of_nonneg_right (one_le_exp₂ h0) q0
  have q' := mul_le_mul_of_nonneg_left q (Real.exp_pos (2 * h')).le
  have q₂ := mul_le_mul_of_nonneg_right (one_le_exp₂ h0') (mul_nonneg (Real.exp_pos (2 * h)).le q0)
  have g := mul_le_mul_of_nonneg_left (bd_le hX ht x) (Real.exp_pos (2 * h)).le
  have s := mul_le_mul_of_nonneg_left (tri_le_two euclideanForm_nonneg (Y.a *ᵥ (re φ *ᵥ x)) (t *ᵥ (X.a *ᵥ x))
    (t *ᵥ (re ψ *ᵥ x))) (Real.exp_pos (2 * r)).le
  rw [form_sub_comm _ _ (t *ᵥ (X.a *ᵥ x)), ← mulVec_sub] at s
  have k := mul_le_mul_of_nonneg_left (ht (X.a *ᵥ x - re ψ *ᵥ x)) (Real.exp_pos (2 * r)).le
  have k' := mul_le_mul_of_nonneg_left (show Real.exp (2 * r) * euc κ (X.a *ᵥ x - re ψ *ᵥ x) ≤ X.Q x by linarith)
    (Real.exp_pos (2 * h')).le
  constructor <;> linarith [hX.le x]
theorem mor_gc₂ {X : Obj A κ} {Y : Obj A κ'} {t : Matrix κ' κ ℝ} (hX : X.IsAdmissibleObject) (hY : Y.IsAdmissibleObject)
    (h0' : 0 ≤ h') (ht : Bd h' t) (m : Mor r h X (Y.comap r t)) : Mor r (h + h' + 1) (X.map t) Y := by
  obtain ⟨φ : Matrix (Y.ι ⊕ κ) X.ι ℚ, hφ, n⟩ := m
  refine mor_of (X := X.map t) (φ.submatrix Sum.inl id) (map_inl_le hφ) (fun x i => (re φ *ᵥ x) (.inl i))
    (fun _ => rfl) fun (x : X.ι → ℝ) => ?_
  obtain ⟨a₁, a₂⟩ := n x
  replace a₁ := (comap_Q t (re φ *ᵥ x)).ge.trans a₁
  replace a₂ : Real.exp (2 * r) * euc κ (X.a *ᵥ x - fun i => (re φ *ᵥ x) (.inr i)) ≤ _ :=
    comap_a (r := r) t (re φ *ᵥ x) ▸ a₂
  rw [map_Q t x, map_a t x]
  change Y.Q (fun i => (re φ *ᵥ x) (.inl i)) ≤ _ ∧ _ * euc κ' (_ - Y.a *ᵥ fun i => (re φ *ᵥ x) (.inl i)) ≤ _
  generalize (fun i => (re φ *ᵥ x) (.inl i)) = u at *
  generalize (fun i => (re φ *ᵥ x) (.inr i)) = v at *
  have q := mul_nonneg (Real.exp_pos (2 * h)).le (hX.pos.nonneg x)
  have e := mul_le_mul_of_nonneg_right (exp_succ (h + h')) (hX.pos.nonneg x)
  rw [exp_two_add h h'] at e
  have c' := mul_le_mul_of_nonneg_left a₂ (Real.exp_pos (2 * h')).le
  have d := mul_le_mul_of_nonneg_right (one_le_exp₂ h0') q
  have b' := mul_le_mul_of_nonneg_left (ht (X.a *ᵥ x - v)) (Real.exp_pos (2 * r)).le
  have z := mul_nonneg (Real.exp_pos (2 * (h + h' + 1))).le (euclideanForm_nonneg (t *ᵥ (X.a *ᵥ x)))
  have z' := mul_nonneg (Real.exp_pos (2 * r)).le (euclideanForm_nonneg (Y.a *ᵥ u - t *ᵥ v))
  have s := mul_le_mul_of_nonneg_left (tri_le_two euclideanForm_nonneg (t *ᵥ (X.a *ᵥ x)) (t *ᵥ v) (Y.a *ᵥ u))
    (Real.exp_pos (2 * r)).le
  rw [form_sub_comm _ (t *ᵥ v), ← mulVec_sub] at s
  constructor <;> linarith [hY.pos.nonneg u, euclideanForm_nonneg v]
theorem mor_id {ι : Type} [Fintype ι] (S : A.M.Sub ι) (Q Q' : Form ι) (a a' : Matrix κ ι ℝ)
    (H : ∀ x, Q' x ≤ Real.exp (2 * h) * Q x ∧
      Real.exp (2 * r) * euc κ (a *ᵥ x - a' *ᵥ x) ≤ Real.exp (2 * h) * Q x) :
    Mor r h ⟨ι, S, Q, a⟩ ⟨ι, S, Q', a'⟩ :=
  mor_of (X := ⟨ι, S, Q, a⟩) (Y := ⟨ι, S, Q', a'⟩) (1 : Matrix ι ι ℚ) (map_one_le le_rfl) (fun x => x) one_eq H
theorem mor_close {X : Obj A κ} {t t' : Matrix κ' κ ℝ} (hX : X.IsAdmissibleObject) (r0 : 0 ≤ r) (h0 : 0 ≤ h)
    (ht : Bd (h - r) (t - t')) : Mor r (h + 1) (X.map t) (X.map t') := by
  refine mor_id _ _ _ _ _ fun x => ?_
  simp only [QuadraticMap.add_apply, normSqForm_apply, ← mulVec_mulVec]
  have b := mul_le_mul_of_nonneg_left (bd_le hX ht x) (Real.exp_pos (2 * r)).le
  rw [← mul_assoc, ← exp_two_add, add_sub_cancel, sub_mulVec] at b
  have q0 := hX.pos.nonneg x
  have z := euclideanForm_nonneg (t *ᵥ (X.a *ᵥ x))
  have s := sub_le_two euclideanForm_nonneg (t *ᵥ (X.a *ᵥ x)) (t *ᵥ (X.a *ᵥ x) - t' *ᵥ (X.a *ᵥ x))
  rw [sub_sub_cancel] at s
  have c := mul_le_mul_of_nonneg_right (one_le_exp₂ r0) (euclideanForm_nonneg (t *ᵥ (X.a *ᵥ x) - t' *ᵥ (X.a *ᵥ x)))
  have e := mul_le_mul_of_nonneg_right (exp_succ h) (add_nonneg q0 z)
  have d := mul_le_mul_of_nonneg_right (one_le_exp₂ h0) q0
  have d' := mul_le_mul_of_nonneg_right (one_le_exp₂ h0) z
  constructor <;> linarith
theorem mor_mul {X : Obj A κ} (t' : Matrix κ'' κ' ℝ) {t : Matrix κ' κ ℝ} (r) (hX : X.IsAdmissibleObject) (h0 : 0 ≤ h) (ht : Bd h t) :
    Mor r 0 ((X.map t).map t') (X.map (t' * t)) ∧ Mor r (h + 1) (X.map (t' * t)) ((X.map t).map t') := by
  refine ⟨mor_id X.S (X.Q + normSqForm (t * X.a) + normSqForm (t' * (t * X.a))) _ (t' * (t * X.a)) _ fun x => ?_,
    mor_id X.S _ (X.Q + normSqForm (t * X.a) + normSqForm (t' * (t * X.a))) _ (t' * (t * X.a)) fun x => ?_⟩
  all_goals
    simp only [QuadraticMap.add_apply, normSqForm_apply, ← mulVec_mulVec, sub_self, map_zero, mul_zero, Real.exp_zero]
    have q0 := hX.pos.nonneg x
    have z := euclideanForm_nonneg (t' *ᵥ (t *ᵥ (X.a *ᵥ x)))
    have e := mul_le_mul_of_nonneg_right (exp_succ h) (add_nonneg q0 z)
    have d := mul_le_mul_of_nonneg_right (one_le_exp₂ h0) q0
    have d' := mul_le_mul_of_nonneg_right (one_le_exp₂ h0) z
    constructor <;> linarith [bd_le hX ht x, euclideanForm_nonneg (t *ᵥ (X.a *ᵥ x))]
theorem mor_one {X : Obj A κ} (r) (hX : X.IsAdmissibleObject) : Mor r 0 (X.map 1) X ∧ Mor r 1 X (X.map 1) := by
  refine ⟨mor_id X.S _ X.Q _ X.a fun x => ?_, mor_id X.S X.Q _ X.a _ fun x => ?_⟩
  all_goals
    simp only [QuadraticMap.add_apply, normSqForm_apply, Matrix.one_mul, sub_self, map_zero, mul_zero, Real.exp_zero, mul_one]
    have q0 := hX.pos.nonneg x
    have e := mul_le_mul_of_nonneg_right seven_le q0
    constructor <;> linarith [hX.le x, euclideanForm_nonneg (X.a *ᵥ x)]
theorem mor_add {X : Obj A κ} {t t' : Matrix κ' κ ℝ} (r) (hX : X.IsAdmissibleObject) (h0 : 0 ≤ h) (ht : Bd h t) (ht' : Bd h t') :
    Mor r (h + 2) (X.map (t + t')) ((X.map t).add (X.map t')) := by
  refine mor_of (X := X.map (t + t')) (Y := (X.map t).add (X.map t'))
    (fromRows (1 : Matrix X.ι X.ι ℚ) (1 : Matrix X.ι X.ι ℚ)) (map_rows_le (map_one_le le_rfl) (map_one_le le_rfl))
    (fun x => Sum.elim x x) (fun (x : X.ι → ℝ) => (rows_eq (1 : Matrix X.ι X.ι ℚ) (1 : Matrix X.ι X.ι ℚ) x).trans
      (congrArg₂ Sum.elim (one_eq x) (one_eq x)))
    fun (x : X.ι → ℝ) => ?_
  have e₁ : ((X.map t).add (X.map t')).Q (Sum.elim x x) = 2 * ((X.map t).Q x + (X.map t').Q x) := rfl
  have e₂ : ((X.map t).add (X.map t')).a *ᵥ (Sum.elim x x) = (X.map t).a *ᵥ x + (X.map t').a *ᵥ x :=
    add_a (X := X.map t) (Y := X.map t') _
  rw [map_Q t x, map_Q t' x] at e₁
  rw [map_a t x, map_a t' x, ← add_mulVec, ← map_a (t + t') x] at e₂
  have q0 := hX.pos.nonneg x
  have z := mul_nonneg (Real.exp_pos (2 * (h + 2))).le (euclideanForm_nonneg ((t + t') *ᵥ (X.a *ᵥ x)))
  have e := mul_le_mul_of_nonneg_right (exp_succ₂ h) q0
  have d := mul_le_mul_of_nonneg_right (one_le_exp₂ h0) q0
  refine ⟨e₁.le.trans ?_, (congrArg (fun v => Real.exp (2 * r) * euc κ' ((X.map (t + t')).a *ᵥ x - v)) e₂).le.trans ?_⟩
  · rw [map_Q (t + t') x]; linarith [bd_le hX ht x, bd_le hX ht' x]
  · rw [map_Q (t + t') x, sub_self, map_zero]; linarith
theorem mor_smul (F : FormLaws) {X : Obj A κ} (t : Matrix κ' κ ℝ) (z : ℝ) (r) (hX : X.IsAdmissibleObject) (h0 : 0 ≤ h)
    (hz : |z| ≤ Real.exp h) : Mor r (h + 1) (X.map (z • t)) (X.map t) := by
  obtain ⟨δ, δ0, hδ⟩ := F.small X.Q (X.Q + (1 + Real.exp (2 * r)) • normSqForm (t * X.a)) 1 hX.pos one_pos
  obtain ⟨q, hq⟩ := exists_rat_near z δ0
  refine mor_of (X := X.map (z • t)) (Y := X.map t) (q • (1 : Matrix X.ι X.ι ℚ)) (map_smul_one_le q X.S)
    (fun x => (q : ℝ) • x) (fun (x : X.ι → ℝ) => show re (q • (1 : Matrix X.ι X.ι ℚ)) *ᵥ x = (q : ℝ) • x by
      rw [re_smul, re_one, smul_mulVec, one_mulVec]) fun (x : X.ι → ℝ) => ?_
  have a := hδ ((z - q) • 1) (fun k i => by
    rw [Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp [hq.le, δ0.le]) x
  rw [smul_mulVec, one_mulVec, sub_smul] at a
  change X.Q _ + _ * euc κ' _ ≤ _ at a
  change (X.map t).Q ((q : ℝ) • x : X.ι → ℝ) ≤ _ ∧ _ * euc κ' (_ - (X.map t).a *ᵥ ((q : ℝ) • x : X.ι → ℝ)) ≤ _
  rw [map_Q (z • t) x, map_a (z • t) x, map_Q t ((q : ℝ) • x), map_a t ((q : ℝ) • x), smul_mulVec, ← mulVec_smul,
    ← mulVec_smul]
  rw [mulVecLin_apply, ← mulVec_mulVec, mulVec_sub, mulVec_sub] at a
  have q0 := hX.pos.nonneg x
  have b := sub_le_two hX.pos.nonneg (z • x) (z • x - (q : ℝ) • x)
  have b' := sub_le_two euclideanForm_nonneg (t *ᵥ (X.a *ᵥ (z • x))) (t *ᵥ (X.a *ᵥ (z • x)) - t *ᵥ (X.a *ᵥ ((q : ℝ) • x)))
  rw [sub_sub_cancel] at b b'
  have c := euclideanForm_nonneg (t *ᵥ (X.a *ᵥ (z • x)) - t *ᵥ (X.a *ᵥ ((q : ℝ) • x)))
  have c' := mul_nonneg (Real.exp_pos (2 * r)).le c
  have w := euclideanForm_nonneg (t *ᵥ (X.a *ᵥ (z • x)))
  have g : X.Q (z • x) ≤ Real.exp (2 * h) * X.Q x := by
    rw [QuadraticMap.map_smul, smul_eq_mul, two_mul, Real.exp_add, ← abs_mul_abs_self]
    exact mul_le_mul_of_nonneg_right (mul_self_le_mul_self (abs_nonneg z) hz) q0
  have e := mul_le_mul_of_nonneg_right (exp_succ h) (add_nonneg q0 w)
  have d := mul_le_mul_of_nonneg_right (one_le_exp₂ h0) q0
  have d' := mul_le_mul_of_nonneg_right (one_le_exp₂ h0) w
  constructor <;> linarith [hX.pos.nonneg (z • x - (q : ℝ) • x)]
theorem mor_zero {X : Obj A κ} (r) (hX : X.IsAdmissibleObject) : Mor r 0 (X.map (0 : Matrix κ' κ ℝ)) (bot A κ') := by
  refine mor_of 0 (map_zero_le _ _) (fun _ => 0) (fun _ => by simp) fun (x : X.ι → ℝ) => ?_
  rw [map_Q 0 x, map_a 0 x]
  simpa using hX.pos.nonneg x

theorem mapLaws (F : FormLaws) (A : Arith) : MapLaws A where
  map := mor_map
  comap t _ _ := mor_comap t
  gc₁ := mor_gc₁ F
  gc₂ := mor_gc₂
  close := mor_close
  mul t' _ r _ := mor_mul t' r
  one := mor_one
  add r _ := mor_add r
  smul t z r _ := mor_smul F t z r
  zero := mor_zero

end HeightLimitLattices
