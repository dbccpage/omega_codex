import Gln.Functoriality.SmallRank.Heights.SymplecticFrames.Defs
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
namespace Fr
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

theorem rowHeight_HR_nonneg (R : Rows F n) : 0 ≤ RowsHeight R :=
  Finset.prod_nonneg fun _ _ => Real.iSup_nonneg fun _ => apply_nonneg _ _
theorem Red.nonneg {C : ℝ} {R : Rows F n} (h : Red C R) : 0 ≤ C := by
  by_contra hc
  have := mul_nonpos_of_nonpos_of_nonneg (not_le.1 hc).le (rowHeight_HR_nonneg R)
  linarith [h.1]
theorem Red.mono {C C' : ℝ} {R : Rows F n} (h : Red C R) (hC : C ≤ C') : Red C' R := by
  have h1 := mul_le_mul_of_nonneg_right hC (rowHeight_HR_nonneg R)
  exact ⟨h.1.trans h1, fun w => ⟨fun i j => ((h.2 w).1 i j).trans h1, fun u =>
    ((h.2 w).2 u).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))⟩⟩
theorem HR_mul_eq_prod_det_mul (δ : Matrix (Fin n) (Fin n) F) (R : Rows F n) :
    RowsHeight (δ * R) = (∏ w : InfinitePlace F, w δ.det) * RowsHeight R := by
  rw [RowsHeight, RowsHeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Real.mul_iSup_of_nonneg (apply_nonneg _ _)]
  refine iSup_congr fun σ => ?_
  rw [← map_mul, ← det_mul]
  rfl
theorem norm_vecMul_le {m k : Type} [Fintype m] [Fintype k] {A : Matrix m k ℝ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i j, |A i j| ≤ B) (u : m → ℝ) :
    ‖u ᵥ* A‖ ≤ Fintype.card m * B * ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  rw [Real.norm_eq_abs, vecMul, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (B * ‖u‖) fun i _ => ?_).trans ?_
  · rw [abs_mul, mul_comm]
    exact mul_le_mul (h i j) (norm_le_pi_norm u i) (abs_nonneg _) hB
  · rw [nsmul_eq_mul, Finset.card_univ, mul_assoc]

theorem red_mul (δ : GL (Fin n) F) (C : ℝ) :
    ∃ C', ∀ R : Rows F n, Red C R → Red C' (δ.val * R) := by
  obtain ⟨B1, hB1⟩ := Finite.exists_le
    fun p : InfinitePlace F × Fin n × Fin n => p.1 (δ.val p.2.1 p.2.2)
  obtain ⟨B2, hB2⟩ := Finite.exists_le
    fun p : InfinitePlace F × Fin n × Fin n => p.1 ((δ⁻¹).val p.2.1 p.2.2)
  set B := max 0 (max B1 B2) with hB
  have hB0 : 0 ≤ B := le_max_left _ _
  have h1 : ∀ (w : InfinitePlace F) i j, |(δ.val.map (re w)) i j| ≤ B := fun w i j => by
    rw [map_apply, abs_re]; exact (hB1 (w, i, j)).trans (le_max_of_le_right (le_max_left _ _))
  have h2 : ∀ (w : InfinitePlace F) i j, |((δ⁻¹).val.map (re w)) i j| ≤ B := fun w i j => by
    rw [map_apply, abs_re]; exact (hB2 (w, i, j)).trans (le_max_of_le_right (le_max_right _ _))
  set N := ∏ w : InfinitePlace F, w δ.val.det with hN
  have hN0 : 0 < N := Finset.prod_pos fun w _ => InfinitePlace.pos_iff.2 δ.det_ne_zero
  refine ⟨max (C / N) (max (n * B * C / N) (n * B * C)), fun R hR => ?_⟩
  have hC := hR.nonneg
  have hH := rowHeight_HR_nonneg (δ.val * R)
  have e : RowsHeight R = RowsHeight (δ.val * R) / N := by rw [HR_mul_eq_prod_det_mul, ← hN]; field_simp
  refine ⟨?_, fun w => ⟨fun i j => ?_, fun u => ?_⟩⟩
  · refine hR.1.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_left _ _) hH))
    rw [e]; ring
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) hH)
    rw [← abs_re, mul_apply, map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (B * (C * RowsHeight R)) fun l _ => ?_).trans (le_of_eq ?_)
    · rw [map_mul, abs_mul, abs_re w (R l j)]
      exact mul_le_mul (h1 w i l) ((hR.2 w).1 l j) (apply_nonneg _ _) hB0
    · rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, e]; ring
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _))
      (norm_nonneg _))
    have e1 : u = (u ᵥ* δ.val.map (re w)) ᵥ* (δ⁻¹).val.map (re w) := by
      rw [vecMul_vecMul, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _),
        vecMul_one]
    have h3 := norm_vecMul_le hB0 (h2 w) (u ᵥ* δ.val.map (re w))
    rw [← e1, Fintype.card_fin] at h3
    have h4 := (hR.2 w).2 (u ᵥ* δ.val.map (re w))
    rw [vecMul_vecMul, ← Matrix.map_mul] at h4
    refine h3.trans ?_
    rw [mul_assoc (n * B)]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)

theorem red_one : Red 1 (1 : Mat n F).toRows₂ := by
  have h : 1 ≤ RowsHeight (1 : Mat n F).toRows₂ := by
    refine le_trans (by simp) (Finset.prod_le_prod₀ (f := fun _ => (1 : ℝ))
      (fun _ _ => zero_le_one) fun w _ => ?_)
    refine le_trans (le_of_eq ?_) (le_ciSup (Finite.bddAbove_range _) Sum.inr)
    have : (1 : Mat n F).toRows₂.submatrix id Sum.inr = 1 := by
      ext i j; simp [toRows₂, one_apply]
    rw [this, det_one, map_one]
  refine ⟨by simpa using h, fun w => ⟨fun i j => ?_, fun u => ?_⟩⟩
  · refine le_trans ?_ (by simpa using h)
    simp only [toRows₂, of_apply, one_apply]
    split_ifs <;> simp
  · rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ (Sum.inr i))
    congr 1
    simp [vecMul, dotProduct, toRows₂, one_apply, apply_ite]

theorem abs_le_matrixEntrySupNorm {m k : Type} [Fintype m] [Fintype k] (A : Matrix m k ℝ) (i : m) (j : k) :
    |A i j| ≤ matrixEntrySupNorm A :=
  (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm (fun i j => A i j : m → k → ℝ) i)
theorem mnorm_le {m k : Type} [Fintype m] [Fintype k] {A : Matrix m k ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j, ‖Aᵀ j‖ ≤ B) : matrixEntrySupNorm A ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun i => (pi_norm_le_iff_of_nonneg hB).2 fun j =>
    (norm_le_pi_norm (Aᵀ j) i).trans (h j)
theorem abs_le_one_of_orth {m : Type} [Fintype m] [DecidableEq m] {k : Matrix m m ℝ}
    (h : k * kᵀ = 1) (i j : m) : |k i j| ≤ 1 := by
  have h1 : ∑ l, k i l * k i l = 1 := by simpa [mul_apply] using congrFun (congrFun h i) i
  have h2 := Finset.single_le_sum (f := fun l => k i l * k i l)
    (fun l _ => mul_self_nonneg _) (Finset.mem_univ j)
  rw [h1] at h2
  exact abs_le_one_iff_mul_self_le_one.2 h2
def mT' (n T : ℕ) : Mat n ℝ := fromBlocks ((T : ℝ)⁻¹ • 1) 0 0 ((T : ℝ) • 1)
theorem mT_mul_inverse_eq_one {T : ℕ} (hT : 1 ≤ T) : scalarLeviMatrix n ℝ T * mT' n T = 1 := by
  have : (T : ℝ) ≠ 0 := by positivity
  simp [scalarLeviMatrix, mT', fromBlocks_multiply, smul_smul, this]
theorem abs_blocks_le {T x y : ℝ} (hx : |x| ≤ T) (hy : |y| ≤ T) (i j : Fin n ⊕ Fin n) :
    |fromBlocks (x • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 (y • 1) i j| ≤ T := by
  have h0 : 0 ≤ T := (abs_nonneg _).trans hx
  rcases i with i | i <;> rcases j with j | j <;> simp [one_apply, h0] <;> split_ifs <;>
    simp [hx, hy, h0]

theorem real_bound {C : ℝ} {gL : Mat n F} (hR : Red C gL.toRows₂) {T : ℕ} (hT : 1 ≤ T)
    (w : InfinitePlace F) (g : Sp n ℝ) {G : ℝ} (hg : matrixEntrySupNorm g.val ≤ G) (hg' : matrixEntrySupNorm (g⁻¹).val ≤ G)
    (a : GL (Fin n) ℝ) {b : Matrix (Fin n) (Fin n) ℝ} {k : Mat n ℝ} (hk : k * kᵀ = 1)
    (e : gL.map (re w) * scalarLeviMatrix n ℝ T * g.val = siegelUnipotentMatrix b * siegelLeviBlockMatrix a * k) :
    matrixEntrySupNorm a.val ≤ (C * C * (2 * n) ^ 2) * (hH gL * T * G) ∧
      matrixEntrySupNorm (a⁻¹).val ≤ (C * (2 * n) ^ 3) * (hH gL * T * G) := by
  have hC := hR.nonneg
  have hG : 0 ≤ G := (norm_nonneg _).trans hg
  have hH0 := rowHeight_HR_nonneg gL.toRows₂
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hTa : |(T : ℝ)| ≤ T := by simp
  have hTb : |(T : ℝ)⁻¹| ≤ T := by
    rw [abs_of_nonneg (by positivity)]; exact (inv_le_one_of_one_le₀ hT1).trans hT1
  have hcard : (Fintype.card (Fin n ⊕ Fin n) : ℝ) = 2 * n := by simp; ring
  set R := gL.toRows₂.map (re w) with hRdef
  have e2 : R * scalarLeviMatrix n ℝ T * g.val = (a⁻¹).valᵀ * k.toRows₂ := by
    have := congrArg toRows₂ e
    rw [Matrix.mul_assoc (siegelUnipotentMatrix b), lowerRows_siegelUnipotentMatrix_mul, lowerRows_siegelLeviMatrix_mul, toRows₂_mul', toRows₂_mul'] at this
    exact this
  have hk2 : k.toRows₂ * k.toRows₂ᵀ = 1 := by
    ext i j
    simpa [mul_apply, toRows₂, one_apply] using congrFun (congrFun hk (Sum.inr i)) (Sum.inr j)
  have hkb := abs_le_one_of_orth hk
  rw [hH_eq_HR_toRows]
  constructor
  · have e3 : a.valᵀ * R = k.toRows₂ * (g⁻¹).val * mT' n T := by
      have h1 : g.val * (g⁻¹).val = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
      have h2 : a.valᵀ * (a⁻¹).valᵀ = 1 := by rw [← transpose_mul, Units.inv_mul, transpose_one]
      have h3 : k.toRows₂ = a.valᵀ * (R * scalarLeviMatrix n ℝ T * g.val) := by
        rw [e2, ← Matrix.mul_assoc, h2, Matrix.one_mul]
      rw [h3]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc g.val, h1, Matrix.one_mul, mT_mul_inverse_eq_one hT, Matrix.mul_one]
    refine mnorm_le (by positivity) fun i => ?_
    have h1 := (hR.2 w).2 (a.valᵀ i)
    have e4 : a.valᵀ i ᵥ* R = (k.toRows₂ i ᵥ* (g⁻¹).val) ᵥ* mT' n T := by
      rw [vecMul_vecMul, ← Matrix.mul_apply_eq_vecMul, ← Matrix.mul_apply_eq_vecMul, e3,
        Matrix.mul_assoc]
    have h2 := norm_vecMul_le (A := mT' n T) (by positivity) (abs_blocks_le hTb hTa)
      (k.toRows₂ i ᵥ* (g⁻¹).val)
    have h3 := norm_vecMul_le hG (fun i j => (abs_le_matrixEntrySupNorm _ i j).trans hg') (k.toRows₂ i)
    have h4 : ‖k.toRows₂ i‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => hkb (Sum.inr i) j
    rw [hcard] at h2 h3
    rw [← hRdef, e4] at h1
    calc _ ≤ C * (2 * n * T * (2 * n * G * 1)) := by
          refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
            (h3.trans ?_) (by positivity))) hC)
          gcongr
      _ = C * (2 * n) ^ 2 * T * G * 1 := by ring
      _ ≤ C * (2 * n) ^ 2 * T * G * (C * RowsHeight gL.toRows₂) := by gcongr; exact hR.1
      _ = _ := by ring
  · refine mnorm_le (by positivity) fun i => ?_
    have e3 : (a⁻¹).valᵀ = R * scalarLeviMatrix n ℝ T * g.val * k.toRows₂ᵀ := by
      rw [e2, Matrix.mul_assoc, hk2, Matrix.mul_one]
    have e4 : (a⁻¹).valᵀ i = ((R i ᵥ* scalarLeviMatrix n ℝ T) ᵥ* g.val) ᵥ* k.toRows₂ᵀ := by
      rw [vecMul_vecMul, vecMul_vecMul, ← Matrix.mul_apply_eq_vecMul, e3]
      simp only [Matrix.mul_assoc]
    have h1 := norm_vecMul_le (A := k.toRows₂ᵀ) zero_le_one (fun i j => hkb (Sum.inr j) i)
      ((R i ᵥ* scalarLeviMatrix n ℝ T) ᵥ* g.val)
    have h2 := norm_vecMul_le hG (fun i j => (abs_le_matrixEntrySupNorm _ i j).trans hg) (R i ᵥ* scalarLeviMatrix n ℝ T)
    have h3 := norm_vecMul_le (A := scalarLeviMatrix n ℝ T) (by positivity) (abs_blocks_le hTa hTb) (R i)
    have h4 : ‖R i‖ ≤ C * RowsHeight gL.toRows₂ :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
        rw [Real.norm_eq_abs, hRdef, map_apply, abs_re]; exact (hR.2 w).1 i j
    rw [hcard] at h1 h2 h3
    rw [e4]
    calc _ ≤ 2 * n * 1 * (2 * n * G * (2 * n * T * (C * RowsHeight gL.toRows₂))) := by
          refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
            (h3.trans ?_) (by positivity))) (by positivity))
          gcongr
      _ = _ := by ring

theorem leviPartRealBound_of_red {S0 : Finset (Pl F)} (𝓕 : Frames F S0 n) {C : ℝ}
    (h : ∀ L, Red C (𝓕.g L).toRows₂) : LeviPartRealBound 𝓕 := by
  refine ⟨max (C * C * (2 * n) ^ 2) (C * (2 * n) ^ 3), fun L T g a hT ha w => ?_⟩
  have hT1 : 1 ≤ T := Nat.pos_of_ne_zero fun h0 => hT.1 (by simp [h0])
  obtain ⟨b, k, -, hk, e⟩ := ha.1 w
  have hm : max (matrixEntrySupNorm (g.1 w).val) (matrixEntrySupNorm ((g.1 w)⁻¹).val) ≤ ht g :=
    le_ciSup (f := fun w => max (matrixEntrySupNorm (g.1 w).val) (matrixEntrySupNorm ((g.1 w)⁻¹).val))
      (Set.finite_range _).bddAbove w
  have hg : matrixEntrySupNorm (g.1 w).val ≤ ht g := (le_max_left _ _).trans hm
  have := real_bound (h L) hT1 w (g.1 w) hg ((le_max_right _ _).trans hm) (a.1 w) hk.2 e
  have h0 : 0 ≤ hH (𝓕.g L) * T * ht g :=
    mul_nonneg (mul_nonneg (rowHeight_HR_nonneg (𝓕.g L).toRows₂) (Nat.cast_nonneg _))
      ((show 0 ≤ matrixEntrySupNorm (g.1 w).val from norm_nonneg _).trans hg)
  exact ⟨this.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0),
    this.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h0)⟩
end Fr
end AdelicSymplecticBasics
