import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CharacteristicPolynomialLattice.Basic

open Matrix

namespace AbsoluteGrothendieck

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]

section perm

variable {n : Type*} [Fintype n] [DecidableEq n]

def rowPermMatrix (σ : Equiv.Perm n) : Matrix n n F := Matrix.of fun i j => if σ i = j then 1 else 0

def colPermMatrix (τ : Equiv.Perm n) : Matrix n n F := Matrix.of fun i j => if i = τ j then 1 else 0

lemma rowPermMatrix_mul (σ : Equiv.Perm n) (X : Matrix n n F) (i j : n) :
    (rowPermMatrix σ * X : Matrix n n F) i j = X (σ i) j := by
  simp [rowPermMatrix, Matrix.mul_apply, ite_mul]

lemma mul_colPermMatrix_apply (τ : Equiv.Perm n) (X : Matrix n n F) (i j : n) :
    (X * colPermMatrix τ : Matrix n n F) i j = X i (τ j) := by
  simp [colPermMatrix, Matrix.mul_apply, mul_ite]

lemma isUnitBallMatrix_rowPermMatrix (σ : Equiv.Perm n) : isUnitBallMatrix (rowPermMatrix σ : Matrix n n F) := by
  intro i j
  simp only [rowPermMatrix, Matrix.of_apply]
  split_ifs <;> simp

lemma isUnitBallMatrix_colPermMatrix (τ : Equiv.Perm n) : isUnitBallMatrix (colPermMatrix τ : Matrix n n F) := by
  intro i j
  simp only [colPermMatrix, Matrix.of_apply]
  split_ifs <;> simp

lemma isIntegralInvertibleMatrix_rowPermMatrix (σ : Equiv.Perm n) : isIntegralInvertibleMatrix (rowPermMatrix σ : Matrix n n F) := by
  refine ⟨rowPermMatrix σ.symm, isUnitBallMatrix_rowPermMatrix σ, isUnitBallMatrix_rowPermMatrix σ.symm, ?_, ?_⟩ <;>
  · ext i j
    rw [rowPermMatrix_mul]
    simp [rowPermMatrix, Matrix.one_apply]

lemma isIntegralInvertibleMatrix_colPermMatrix (τ : Equiv.Perm n) : isIntegralInvertibleMatrix (colPermMatrix τ : Matrix n n F) := by
  refine ⟨colPermMatrix τ.symm, isUnitBallMatrix_colPermMatrix τ, isUnitBallMatrix_colPermMatrix τ.symm, ?_, ?_⟩ <;>
  · ext i j
    rw [mul_colPermMatrix_apply]
    simp [colPermMatrix, Matrix.one_apply, Equiv.eq_symm_apply, eq_comm]

lemma isIntegralInvertibleMatrix_one : isIntegralInvertibleMatrix (1 : Matrix n n F) :=
  ⟨1, isUnitBallMatrix_one, isUnitBallMatrix_one, by simp, by simp⟩

end perm

section elim

variable {m : ℕ}

def firstColMatrix (c : Fin (m + 1) → F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  Matrix.of fun i j => if j = 0 then c i else 0

def firstRowMatrix (r : Fin (m + 1) → F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  Matrix.of fun i j => if i = 0 then r j else 0

lemma firstColMatrix_mul (c : Fin (m + 1) → F) (X : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    (i j : Fin (m + 1)) : (firstColMatrix c * X : Matrix _ _ F) i j = c i * X 0 j := by
  simp [firstColMatrix, Matrix.mul_apply, ite_mul]

lemma mul_firstRowMatrix_apply (r : Fin (m + 1) → F) (X : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    (i j : Fin (m + 1)) : (X * firstRowMatrix r : Matrix _ _ F) i j = X i 0 * r j := by
  simp [firstRowMatrix, Matrix.mul_apply, mul_ite]

lemma firstColMatrix_sq (c : Fin (m + 1) → F) (hc : c 0 = 0) : firstColMatrix c * firstColMatrix c = 0 := by
  ext i j
  rw [firstColMatrix_mul]
  simp [firstColMatrix, hc]

lemma firstRowMatrix_sq (r : Fin (m + 1) → F) (hr : r 0 = 0) : firstRowMatrix r * firstRowMatrix r = 0 := by
  ext i j
  rw [mul_firstRowMatrix_apply]
  simp [firstRowMatrix, hr]

omit [IsUltrametricDist F] in
lemma isInt_colM (c : Fin (m + 1) → F) (hc : ∀ i, ‖c i‖ ≤ 1) :
    isUnitBallMatrix (firstColMatrix c) := by
  intro i j
  simp only [firstColMatrix, Matrix.of_apply]
  split_ifs
  · exact hc i
  · simp

omit [IsUltrametricDist F] in
lemma isInt_rowM (r : Fin (m + 1) → F) (hr : ∀ i, ‖r i‖ ≤ 1) :
    isUnitBallMatrix (firstRowMatrix r) := by
  intro i j
  simp only [firstRowMatrix, Matrix.of_apply]
  split_ifs
  · exact hr j
  · simp

lemma isUnitBallMatrix_add {n : Type*} {X Y : Matrix n n F} (hX : isUnitBallMatrix X) (hY : isUnitBallMatrix Y) :
    isUnitBallMatrix (X + Y) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hX i j) (hY i j))

lemma isUnitBallMatrix_sub {n : Type*} {X Y : Matrix n n F} (hX : isUnitBallMatrix X) (hY : isUnitBallMatrix Y) :
    isUnitBallMatrix (X - Y) := by
  rw [sub_eq_add_neg]
  exact isUnitBallMatrix_add hX fun i j => by simpa using hY i j

lemma isIntegralInvertibleMatrix_of_sq {X : Matrix (Fin (m + 1)) (Fin (m + 1)) F} (hX : isUnitBallMatrix X)
    (h : X * X = 0) : isIntegralInvertibleMatrix (1 - X) := by
  refine ⟨1 + X, isUnitBallMatrix_sub isUnitBallMatrix_one hX, isUnitBallMatrix_add isUnitBallMatrix_one hX, ?_, ?_⟩
  · calc (1 + X) * (1 - X) = 1 - X * X := by noncomm_ring
      _ = 1 := by rw [h, sub_zero]
  · calc (1 - X) * (1 + X) = 1 - X * X := by noncomm_ring
      _ = 1 := by rw [h, sub_zero]

end elim

section blk

variable {m : ℕ}

def cornerBlockMatrix (x : F) (N : Matrix (Fin m) (Fin m) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  Matrix.of (Fin.cons (Fin.cons x 0 : Fin (m + 1) → F)
    (fun i => (Fin.cons 0 (N i) : Fin (m + 1) → F)))

variable (x : F) (N : Matrix (Fin m) (Fin m) F)

@[simp] lemma cornerBlockMatrix_00 : cornerBlockMatrix x N 0 0 = x := by simp [cornerBlockMatrix]
@[simp] lemma cornerBlockMatrix_0s (j : Fin m) : cornerBlockMatrix x N 0 j.succ = 0 := by simp [cornerBlockMatrix]
@[simp] lemma cornerBlockMatrix_s0 (i : Fin m) : cornerBlockMatrix x N i.succ 0 = 0 := by simp [cornerBlockMatrix]
@[simp] lemma cornerBlockMatrix_succ_succ (i j : Fin m) : cornerBlockMatrix x N i.succ j.succ = N i j := by
  simp [cornerBlockMatrix]

lemma cornerBlockMatrix_mul (y : F) (M : Matrix (Fin m) (Fin m) F) :
    cornerBlockMatrix x N * cornerBlockMatrix y M = cornerBlockMatrix (x * y) (N * M) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

lemma cornerBlockMatrix_one : cornerBlockMatrix (1 : F) (1 : Matrix (Fin m) (Fin m) F) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, @eq_comm (Fin (m + 1)) 0]

lemma cornerBlockMatrix_diag (d : Fin m → F) :
    cornerBlockMatrix x (Matrix.diagonal d) = Matrix.diagonal (Fin.cons x d) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.diagonal_apply, Fin.succ_ne_zero, @eq_comm (Fin (m + 1)) 0]

lemma isIntegralInvertibleMatrix_blk {k : Matrix (Fin m) (Fin m) F} (hk : isIntegralInvertibleMatrix k) :
    isIntegralInvertibleMatrix (cornerBlockMatrix (1 : F) k) := by
  obtain ⟨k', h1, h2, h3, h4⟩ := hk
  have hint : ∀ {M : Matrix (Fin m) (Fin m) F}, isUnitBallMatrix M → isUnitBallMatrix (cornerBlockMatrix (1 : F) M) := by
    intro M hM i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp [hM _ _]
  refine ⟨cornerBlockMatrix 1 k', hint h1, hint h2, ?_, ?_⟩
  · rw [cornerBlockMatrix_mul, h3, one_mul, cornerBlockMatrix_one]
  · rw [cornerBlockMatrix_mul, h4, one_mul, cornerBlockMatrix_one]

end blk

theorem smith_normal_form_unitBall (m : ℕ) (g g' : Matrix (Fin m) (Fin m) F) (hg : g' * g = 1) :
    ∃ (k k' : Matrix (Fin m) (Fin m) F) (d : Fin m → F),
      isIntegralInvertibleMatrix k ∧ isIntegralInvertibleMatrix k' ∧ (∀ i, d i ≠ 0) ∧ g = k * Matrix.diagonal d * k' := by
  induction m with
  | zero =>
    exact ⟨1, 1, fun i => i.elim0, isIntegralInvertibleMatrix_one, isIntegralInvertibleMatrix_one, fun i => i.elim0,
      by ext i; exact i.elim0⟩
  | succ m ih =>
    obtain ⟨⟨p, q⟩, -, hpq⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))) (fun x => ‖g x.1 x.2‖)
      Finset.univ_nonempty
    have hmax : ∀ i j, ‖g i j‖ ≤ ‖g p q‖ := fun i j => hpq (i, j) (Finset.mem_univ _)
    have ha0 : g p q ≠ 0 := by
      intro h0
      have hz : g = 0 := by
        ext i j
        have := hmax i j
        rw [h0, norm_zero] at this
        exact norm_le_zero_iff.mp this
      rw [hz, Matrix.mul_zero] at hg
      have := congrFun (congrFun hg 0) 0
      simp at this
    obtain ⟨P', hPi, hP'i, hP1, hP2⟩ := isIntegralInvertibleMatrix_rowPermMatrix (F := F) (Equiv.swap 0 p)
    obtain ⟨Q', hQi, hQ'i, hQ1, hQ2⟩ := isIntegralInvertibleMatrix_colPermMatrix (F := F) (Equiv.swap 0 q)
    set g1 := rowPermMatrix (Equiv.swap 0 p) * g * colPermMatrix (Equiv.swap 0 q) with hg1
    have e1 : ∀ i j, g1 i j = g (Equiv.swap 0 p i) (Equiv.swap 0 q j) := fun i j => by
      rw [hg1, mul_colPermMatrix_apply, rowPermMatrix_mul]
    have g1_00 : g1 0 0 = g p q := by rw [e1]; simp
    have g1_le : ∀ i j, ‖g1 i j‖ ≤ ‖g1 0 0‖ := fun i j => by rw [e1, g1_00]; exact hmax _ _
    have hg1inv : (Q' * g' * P') * g1 = 1 := by
      rw [hg1]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P', hP1, Matrix.one_mul, ← Matrix.mul_assoc g', hg,
        Matrix.one_mul, hQ1]
    have hgg1 : g = P' * g1 * Q' := by
      rw [hg1]
      simp only [Matrix.mul_assoc]
      rw [hQ2, Matrix.mul_one, ← Matrix.mul_assoc, hP1, Matrix.one_mul]
    have ha0' : g1 0 0 ≠ 0 := by rw [g1_00]; exact ha0
    set c : Fin (m + 1) → F := fun i => if i = 0 then 0 else g1 i 0 / g1 0 0 with hc
    set r : Fin (m + 1) → F := fun j => if j = 0 then 0 else g1 0 j / g1 0 0 with hr
    have hcb : ∀ i, ‖c i‖ ≤ 1 := by
      intro i
      simp only [hc]
      split_ifs
      · simp
      · rw [norm_div]; exact div_le_one_of_le₀ (g1_le i 0) (norm_nonneg _)
    have hrb : ∀ j, ‖r j‖ ≤ 1 := by
      intro j
      simp only [hr]
      split_ifs
      · simp
      · rw [norm_div]; exact div_le_one_of_le₀ (g1_le 0 j) (norm_nonneg _)
    obtain ⟨L', hLi, hL'i, hL1, hL2⟩ :=
      isIntegralInvertibleMatrix_of_sq (isInt_colM c hcb) (firstColMatrix_sq c (by simp [hc]))
    obtain ⟨R', hRi, hR'i, hR1, hR2⟩ :=
      isIntegralInvertibleMatrix_of_sq (isInt_rowM r hrb) (firstRowMatrix_sq r (by simp [hr]))
    set g2 := (1 - firstColMatrix c) * g1 * (1 - firstRowMatrix r) with hg2
    have eL : ∀ i j, ((1 - firstColMatrix c) * g1) i j = g1 i j - c i * g1 0 j := by
      intro i j
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, firstColMatrix_mul]
    have e2 : ∀ i j, g2 i j = ((1 - firstColMatrix c) * g1) i j -
        ((1 - firstColMatrix c) * g1) i 0 * r j := by
      intro i j
      rw [hg2, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, mul_firstRowMatrix_apply]
    have g2_s0 : ∀ i : Fin m, g2 i.succ 0 = 0 := by
      intro i
      simp only [e2, eL]
      simp [hc, hr, Fin.succ_ne_zero]
      field_simp
      ring
    have g2_0s : ∀ j : Fin m, g2 0 j.succ = 0 := by
      intro j
      simp only [e2, eL]
      simp [hc, hr, Fin.succ_ne_zero]
      field_simp
      ring
    have g2_00 : g2 0 0 = g1 0 0 := by
      simp only [e2, eL]
      simp [hc, hr]
    have hgg2 : g1 = L' * g2 * R' := by
      rw [hg2]
      simp only [Matrix.mul_assoc]
      rw [hR2, Matrix.mul_one, ← Matrix.mul_assoc, hL1, Matrix.one_mul]
    set g2' := R' * (Q' * g' * P') * L' with hg2'
    have hg2inv : g2' * g2 = 1 := by
      rw [hg2', hg2]
      simp only [Matrix.mul_assoc]
      have hg1inv' : Q' * (g' * (P' * g1)) = 1 := by simpa only [Matrix.mul_assoc] using hg1inv
      rw [← Matrix.mul_assoc L', hL1, Matrix.one_mul, ← Matrix.mul_assoc P' g1,
        ← Matrix.mul_assoc g', ← Matrix.mul_assoc Q', hg1inv', Matrix.one_mul, hR1]
    set h : Matrix (Fin m) (Fin m) F := Matrix.of fun i j => g2 i.succ j.succ with hh
    set h' : Matrix (Fin m) (Fin m) F := Matrix.of fun i j => g2' i.succ j.succ with hh'
    have hhinv : h' * h = 1 := by
      ext i j
      have := congrFun (congrFun hg2inv i.succ) j.succ
      rw [Matrix.mul_apply, Fin.sum_univ_succ, g2_0s, mul_zero, zero_add] at this
      rw [Matrix.mul_apply]
      simpa [hh, hh', Matrix.one_apply, Fin.succ_inj] using this
    obtain ⟨k, k', d, hk, hk', hd, hkd⟩ := ih h h' hhinv
    have hblk : g2 = cornerBlockMatrix (g1 0 0) h := by
      ext i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp [g2_00]
      · simp [g2_0s]
      · simp [g2_s0]
      · simp [hh]
    have hblk2 : cornerBlockMatrix (g1 0 0) h =
        cornerBlockMatrix 1 k * Matrix.diagonal (Fin.cons (g1 0 0) d) * cornerBlockMatrix 1 k' := by
      rw [hkd, ← cornerBlockMatrix_diag, cornerBlockMatrix_mul, cornerBlockMatrix_mul, one_mul, mul_one]
    have hGP : isIntegralInvertibleMatrix P' := ⟨rowPermMatrix (Equiv.swap 0 p), hP'i, hPi, hP2, hP1⟩
    have hGQ : isIntegralInvertibleMatrix Q' := ⟨colPermMatrix (Equiv.swap 0 q), hQ'i, hQi, hQ2, hQ1⟩
    have hGL : isIntegralInvertibleMatrix L' := ⟨1 - firstColMatrix c, hL'i, hLi, hL2, hL1⟩
    have hGR : isIntegralInvertibleMatrix R' := ⟨1 - firstRowMatrix r, hR'i, hRi, hR2, hR1⟩
    refine ⟨P' * L' * cornerBlockMatrix 1 k, cornerBlockMatrix 1 k' * R' * Q', Fin.cons (g1 0 0) d,
      isIntegralInvertibleMatrix_mul (isIntegralInvertibleMatrix_mul hGP hGL) (isIntegralInvertibleMatrix_blk hk),
      isIntegralInvertibleMatrix_mul (isIntegralInvertibleMatrix_mul (isIntegralInvertibleMatrix_blk hk') hGR) hGQ, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using ha0'
      · simpa using hd i
    · calc g = P' * g1 * Q' := hgg1
        _ = P' * (L' * g2 * R') * Q' := by rw [← hgg2]
        _ = _ := by rw [hblk, hblk2]; simp only [Matrix.mul_assoc]

end AbsoluteGrothendieck
