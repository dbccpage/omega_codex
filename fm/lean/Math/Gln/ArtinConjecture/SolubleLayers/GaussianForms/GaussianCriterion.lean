import Gln.ArtinConjecture.SolubleLayers.GaussianForms.RankOne
namespace ArtinSoluble.Lin
open Matrix Polynomial
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [Infinite K] {ι m p q : Type} [Fintype m] [Fintype p] [Fintype q]
  [DecidableEq m] [DecidableEq p] [DecidableEq q]

structure Pencil (s : m → ι) (F : Matrix m m K → Matrix q p K → K) (G : Matrix m m K → Matrix p q K) : Prop where
  form : ∀ w₀, IsForm (F · w₀)
  one : F 0 0 = 1
  eq : ∀ w, Blk s s w → F w 0 ≠ 0 → ∀ w₀, F w w₀ = F w 0 * (1 + G w * w₀).det

def IsDer (s : m → ι) (F : Matrix m m K → Matrix q p K → K) (G : Matrix m m K → Matrix p q K)
    (L : Matrix m m K →ₗ[K] Matrix p q K) : Prop :=
  ∀ w, Blk s s w → ∃ H : Matrix p q K[X], H.map (eval 0) = L w ∧
    ∀ x : K, F (x • w) 0 ≠ 0 → F (x • w) 0 • (G (x • w) - G 0) = x • H.map (eval x)

variable {s : m → ι} {F : Matrix m m K → Matrix q p K → K} {G : Matrix m m K → Matrix p q K}
  {L : Matrix m m K →ₗ[K] Matrix p q K} {φ : Matrix p q K → K}

theorem Pencil.mul (h : Pencil s F G) (hφ : IsForm φ) :
    ∃ g, IsForm g ∧ ∀ w, Blk s s w → F w 0 ≠ 0 → g w = F w 0 * φ (G w - G 0) := by
  have : ∀ φ : Matrix p q K → K, IsForm φ → ∃ g, IsForm g ∧ ∀ w, Blk s s w → F w 0 ≠ 0 → g w = F w 0 * φ (G w) := by
    intro φ hφ
    induction hφ with
    | det c C => exact ⟨_, (h.form C).smul c, fun w b e => by rw [h.eq w b e]; ring⟩
    | add _ _ h1 h2 =>
      obtain ⟨f, hf, ef⟩ := h1; obtain ⟨g, hg, eg⟩ := h2
      exact ⟨_, hf.add hg, fun w b e => by rw [ef w b e, eg w b e]; ring⟩
  simpa [neg_add_eq_sub] using this _ (hφ.comp (-G 0) 1 1)

theorem Pencil.exists_der (h : Pencil s F G) : ∃ L, IsDer s F G L := by
  choose g hg eg using fun i j => h.mul (isForm_entry i j)
  choose t l P p1 p2 p3 p4 using fun i j => (hg i j).ray
  refine ⟨⟨⟨fun w => of fun i j => l i j w, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩, fun w b =>
    ⟨of fun i j => (P i j w).divX, by ext i j; simp [← coeff_zero_eq_eval_zero, p4], fun x e => ?_⟩⟩
  ext i j
  have := congrArg (eval x) (X_mul_divX_add (P i j w))
  rw [p1, eg i j _ (b.smul x) e, coeff_zero_eq_eval_zero, p1, eg i j _ (b.smul 0) (by simp [h.one])] at this
  simpa using this.symm

theorem Pencil.order (h : Pencil s F G) (hL : IsDer s F G L) (hφ : IsForm φ) {j : ℕ} (hom : ∀ (x : K) M, φ (x • M) = x ^ j * φ M)
    {w} (b : Blk s s w) {P : K[X]} (hP : ∀ x : K, F (x • w) 0 ≠ 0 → P.eval x = F (x • w) 0 * φ (G (x • w) - G 0)) :
    P.coeff j = φ (L w) ∧ ∀ i < j, P.coeff i = 0 := by
  obtain ⟨H, H0, hH⟩ := hL w b
  obtain ⟨Q, hQ⟩ := hφ.poly H
  obtain ⟨f, hf⟩ := (h.form 0).line 0 w
  simp only [zero_add] at hf
  have f0 : f.eval 0 = 1 := by simp [hf, h.one]
  have e : P * f ^ j = X ^ j * (f * Q) := poly_eq (f := f) (by rintro rfl; simp at f0) fun x hx => by
    rw [hf] at hx
    have := congrArg φ (hH x hx); rw [hom, hom] at this
    simp only [eval_mul, eval_pow, eval_X, hf, hQ, hP x hx]; linear_combination F (x • w) 0 * this
  have d : X ^ j ∣ P := prime_X.pow_dvd_of_dvd_mul_right j (by simp [X_dvd_iff, coeff_zero_eq_eval_zero, f0]) ⟨_, e⟩
  refine ⟨?_, X_pow_dvd_iff.1 d⟩
  obtain ⟨R, rfl⟩ := d
  rw [mul_assoc] at e
  simpa [coeff_X_pow_mul', coeff_zero_eq_eval_zero, f0, hQ, H0] using congrArg (eval 0) (mul_left_cancel₀ (pow_ne_zero j X_ne_zero) e)

theorem Pencil.high (h : Pencil s F G) (hL : IsDer s F G L) (hφ : IsForm φ) {j : ℕ} (hom : ∀ (x : K) M, φ (x • M) = x ^ j * φ M)
    (hj : Fintype.card m ≤ j) {w} (b : Blk s s w) (e : F w 0 ≠ 0) :
    F w 0 * φ (G w - G 0) = φ (L 1) * w.det ∧ φ (L w) = φ (L 1) * w.det ∧ (Fintype.card m < j → φ (L 1) = 0) := by
  obtain ⟨g, hg, eg⟩ := h.mul hφ
  choose t l P p1 p2 p3 p4 using hg.ray
  have o := fun w b => h.order hL hφ hom (w := w) b (P := P w) fun x hx => by rw [p1, eg _ (b.smul x) hx]
  have z : Fintype.card m < j → ∀ w, Blk s s w → φ (L w) = 0 := fun hj w b => by
    rw [← (o w b).1, coeff_eq_zero_of_natDegree_lt ((p2 w).trans_lt hj)]
  have k : φ (L w) = φ (L 1) * w.det := by
    rcases hj.eq_or_lt with rfl | hj
    · simp [← (o w b).1, ← (o 1 .one).1, p3]
    · simp [z hj w b, z hj 1 .one]
  refine ⟨?_, k, fun hj => z hj 1 .one⟩
  have := p1 w 1
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le ((p2 w).trans hj)), Finset.sum_range_succ,
    Finset.sum_eq_zero fun i hi => by simp [(o w b).2 i (Finset.mem_range.1 hi)]] at this
  simpa [(o w b).1, k, eg w b e] using this.symm

theorem Pencil.next (h : Pencil s F G) (hL : IsDer s F G L) (hφ : IsForm φ) {j : ℕ} (hom : ∀ (x : K) M, φ (x • M) = x ^ j * φ M)
    (hj : Fintype.card m = j + 1) : ∃ c, ∀ w, Blk s s w → F w 0 ≠ 0 → F w 0 * φ (G w - G 0) = φ (L w) + c * w.det := by
  obtain ⟨g, hg, eg⟩ := h.mul hφ
  choose t l P p1 p2 p3 p4 using hg.ray
  refine ⟨t, fun w b e => ?_⟩
  have o := h.order hL hφ hom b (P := P w) fun x hx => by rw [p1, eg _ (b.smul x) hx]
  have := p1 w 1
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (p2 w)), Finset.sum_range_succ, p3, hj, Finset.sum_range_succ,
    Finset.sum_eq_zero fun i hi => by simp [o.2 i (Finset.mem_range.1 hi)]] at this
  simpa [o.1, eg w b e] using this.symm

theorem isForm_det_mul_mul {n : Type} [Fintype n] [DecidableEq n] (P : Matrix n p K) (Q : Matrix q n K) :
    IsForm fun M : Matrix p q K => (P * M * Q).det := (isForm_det 0 P Q).congr (by simp)

theorem Pencil.rank_one (h : Pencil s F G) (hL : IsDer s F G L) {x y} (b : Blk s s (vecMulVec x y)) :
    ∃ u v, L (vecMulVec x y) = vecMulVec u v := by
  refine eq_vecMulVec fun a a' c d => ?_
  have hφ : IsForm fun M : Matrix p q K => M a c * M a' d - M a d * M a' c :=
    (isForm_minor ![a, a'] ![c, d]).congr fun M => by rw [det_fin_two]; rfl
  obtain ⟨g, hg, eg⟩ := h.mul hφ
  have := (h.order hL hφ (j := 2) (fun x M => by simp; ring) b (P := C (g 0) + X * C (g (vecMulVec x y) - g 0)) fun t ht => by
    rw [← eg _ (b.smul t) ht]; simpa using (hg.affine 0 x y t).symm).1
  rw [← sub_eq_zero, ← this]; simp

theorem lemma7 (h : Pencil s F G) (hL : IsDer s F G L) (hr : (L 1).rank = Fintype.card m) :
    ∃ (T : ι → Bool) (𝒢 : Matrix (m ⊕ p) (m ⊕ q) K) (P : Matrix m p K) (Q : Matrix q m K), ∀ w, Blk s s w →
      P * L w * Q = flipAt s T w ∧ ∀ w₀, F w w₀ = (1 + 𝒢 * fromBlocks (flipAt s T w) 0 0 w₀).det := by
  obtain ⟨T, U, V, P, Q, hP, hQ, h1, hl⟩ : ∃ (T : ι → Bool) (U : Matrix p m K) (V : Matrix m q K) (P : Matrix m p K) (Q : Matrix q m K),
      P * U = 1 ∧ V * Q = 1 ∧ L 1 = U * V ∧ ∀ w, Blk s s w → P * L w * Q = flipAt s T w := by
    choose u v huv using fun i : m => h.rank_one hL (x := Pi.single i 1) (y := Pi.single i 1) (fun a b e => by
      simp only [vecMulVec_apply, Pi.single_apply]; grind)
    have e : ∀ i, L (single i i 1) = (of u)ᵀ * single i i (1 : K) * of v := fun i => by
      rw [single_eq_single_vecMulVec_single, huv, mul_vecMulVec, vecMulVec_mul]; congr 1 <;> ext <;> simp
    generalize (of u)ᵀ = U, of v = V at e
    have h1 : L 1 = U * V := by
      rw [← sum_single_one, map_sum]; simp only [e, ← Matrix.sum_mul, ← Matrix.mul_sum, sum_single_one, Matrix.mul_one]
    rw [h1] at hr
    obtain ⟨P, hP⟩ := exists_leftInv (hr ▸ rank_mul_le_left U V)
    obtain ⟨Q, hQ⟩ : ∃ Q : Matrix q m K, V * Q = 1 := by
      obtain ⟨Q, hQ⟩ := exists_leftInv (U := Vᵀ) (by rw [rank_transpose, ← hr]; exact rank_mul_le_right U V)
      exact ⟨Qᵀ, by simpa using congrArg transpose hQ⟩
    obtain ⟨T, d, d0, H⟩ := rankOne s ((mulRightLinearMap m K Q).comp ((mulLeftLinearMap q K P).comp L))
      (fun i => by change P * L _ * Q = _; rw [e]; simp only [← Matrix.mul_assoc, hP]; simp [Matrix.mul_assoc, hQ]) (by
        rintro _ x y rfl b a a' c d
        obtain ⟨u, v, e⟩ := h.rank_one hL b
        simp [e, mul_vecMulVec, vecMulVec_mul, vecMulVec_apply]; ring)
    have dd : diagonal d⁻¹ * diagonal d = 1 := by simp [d0]
    have dd' : diagonal d * diagonal d⁻¹ = 1 := by simp [d0]
    generalize diagonal d⁻¹ = D', diagonal d = D at H dd dd'
    refine ⟨T, U * D, D' * V, D' * P, Q * D, ?_, ?_, ?_, fun w b => ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hP, one_mul, dd]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hQ, one_mul, dd]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, dd', Matrix.one_mul, h1]
    · have : D' * (P * L w * Q) * D = _ := congrArg (D' * · * D) (H w b)
      simp only [← Matrix.mul_assoc, dd] at this; rw [← Matrix.mul_assoc, this, one_mul, mul_assoc, dd, mul_one]
  choose C hC using fun i j : m => h.next hL ((isForm_adj i j).comp 0 P Q) (j := Fintype.card m - 1)
    (fun x M => by simp [adjugate_smul]) (by have := Fintype.card_pos_iff.2 ⟨i⟩; omega)
  refine ⟨T, fromBlocks (of C) V (-U) (G 0), P, Q, fun w b => ⟨hl w b, fun w₀ => ?_⟩⟩
  have main : ∀ w, Blk s s w → F w 0 ≠ 0 → w.det ≠ 0 →
      F w w₀ = (1 + fromBlocks (of C) V (-U) (G 0) * fromBlocks (flipAt s T w) 0 0 w₀).det := by
    intro w b e dw
    have k : ∀ (P : Matrix m p K) (Q : Matrix q m K), P * U = 1 → V * Q = 1 →
        F w 0 * (P * (G w - G 0) * Q).det = w.det ∧ (P * L w * Q).det = w.det := fun P Q hP hQ => by
      simpa [h1, ← Matrix.mul_assoc, hP, hQ] using h.high hL (isForm_det_mul_mul P Q) (fun x M => by simp) le_rfl b e
    have co := corner (G := G w - G 0) hP hQ (div_ne_zero dw e) (fun P Q hP hQ => by rw [← (k P Q hP hQ).1]; field_simp) (fun P Q => by
      obtain ⟨a, -, z⟩ := h.high hL (isForm_det_mul_mul P Q) (j := Fintype.card m + 1) (fun x M => by simp) (by omega) b e
      simpa [z (by omega), e] using a)
    obtain ⟨k1, k2⟩ := k P Q hP hQ
    have ad : F w 0 • (P * (G w - G 0) * Q).adjugate = (P * L w * Q).adjugate + w.det • of C := by
      ext i j; simpa [mul_comm w.det] using hC i j w b e
    rw [← hl w b]
    generalize P * (G w - G 0) * Q = M, P * L w * Q = l, of C = C' at co k1 k2 ad ⊢
    have el : M * (1 + C' * l) = l := smul_right_injective _ dw (by
      have := congrArg (M * · * l) ad
      simp only [Matrix.mul_smul, mul_adjugate, mul_add, add_mul, mul_assoc, adjugate_mul, smul_smul, k1, k2, Matrix.smul_mul, one_mul] at this
      simp only [this, mul_add, smul_add])
    have f0 : F w 0 = (1 + C' * l).det := mul_left_cancel₀ (right_ne_zero_of_mul (k1 ▸ dw)) (by rw [← det_mul, el, k2, mul_comm, k1])
    have : fromBlocks 1 0 (U * M) 1 * (1 + fromBlocks C' V (-U) (G 0) * fromBlocks l 0 0 w₀) =
        fromBlocks (1 + C' * l) (V * w₀) 0 (1 + G w * w₀) := by
      rw [← fromBlocks_one, fromBlocks_multiply, fromBlocks_add, fromBlocks_multiply, sub_eq_iff_eq_add.1 co]
      simp [Matrix.mul_assoc, el, Matrix.add_mul]; abel
    have := congrArg det this
    rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁] at this
    rw [h.eq w b e, f0, ← this]; simp
  generalize fromBlocks (of C) V (-U) (G 0) = 𝒢 at main
  have ln : ∀ w v : Matrix m m K, ∀ f : K[X], f ≠ 0 →
      (∀ x, f.eval x ≠ 0 → F (w + x • v) w₀ = (1 + 𝒢 * fromBlocks (flipAt s T (w + x • v)) 0 0 w₀).det) →
      ∀ x : K, F (w + x • v) w₀ = (1 + 𝒢 * fromBlocks (flipAt s T (w + x • v)) 0 0 w₀).det := by
    intro w v f hf H x
    obtain ⟨A, hA⟩ := (h.form w₀).line w v
    obtain ⟨B, hB⟩ := (isForm_det 1 𝒢 1).line (fromBlocks (flipAt s T w) 0 0 w₀) (fromBlocks (flipAt s T v) 0 0 0)
    have : ∀ x : K, flipAt s T w + x • flipAt s T v = flipAt s T (w + x • v) := fun x => by
      ext a c; simp only [flipAt, Matrix.add_apply, Matrix.smul_apply, of_apply]; split_ifs <;> rfl
    simp only [fromBlocks_smul, fromBlocks_add, smul_zero, add_zero, this, Matrix.mul_one] at hB
    simp only [← hA, ← hB] at H ⊢
    rw [poly_eq hf H]
  have m2 : ∀ w, Blk s s w → w.det ≠ 0 → F w w₀ = (1 + 𝒢 * fromBlocks (flipAt s T w) 0 0 w₀).det := fun w b dw => by
    obtain ⟨f, hf⟩ := (h.form 0).line 0 w
    simpa using ln 0 w (X * f) (mul_ne_zero X_ne_zero (by rintro rfl; simpa [h.one] using hf 0)) (fun x hx => by
      rw [eval_mul, eval_X, hf, mul_ne_zero_iff] at hx
      exact main _ (by simpa using b.smul x) hx.2 (by simp [hx.1, dw])) 1
  simpa using ln w 1 _ (charpoly_monic (-w)).ne_zero (fun x hx => m2 _ (b.add (Blk.one.smul x)) (by
    simpa [eval_charpoly, add_comm w, smul_one_eq_diagonal] using hx)) 0

end ArtinSoluble.Lin
