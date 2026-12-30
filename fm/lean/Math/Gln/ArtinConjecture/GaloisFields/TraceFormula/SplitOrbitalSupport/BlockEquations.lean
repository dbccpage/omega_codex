import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalSupport.Entries
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IwasawaCoordinateBounds
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.EntryBoundsBallVolumes

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QS G) {n r t : ℕ}

theorem nUp_det {c : ℕ} (hc : r ≤ c) (z : Fin r → Q.x.K) : (Q.nUp n r c z).det = 1 := by
  have ht : (Q.nUp n r c z).BlockTriangular id := fun i j (hij : j < i) => by
    have h' : j.val < i.val := hij
    simp only [QS.nUp, Matrix.of_apply, if_neg (ne_of_gt hij)]
    rw [dif_neg (by omega)]
  rw [det_of_isUpperTriangular ht]
  exact Finset.prod_eq_one fun i _ => by simp [QS.nUp]

theorem det_splitUnipotentSection_eq_one (bA : QL.TA n r → Q.x.K) (bB : QL.UpperTriangularTailIndex n r → Q.x.K) (Z : Fin r × Fin (n - r - 1) → Q.x.K) :
    (Q.splitUnipotentSection n r bA bB Z).det = 1 := by
  have ht : (Q.splitUnipotentSection n r bA bB Z).BlockTriangular id := fun i j (hij : j < i) => splitUnipotentSection_apply_of_gt Q bA bB Z hij
  rw [det_of_isUpperTriangular ht]
  exact Finset.prod_eq_one fun i _ => splitUnipotentSection_apply_self Q bA bB Z i

theorem det_upperLeftBlockEmbed_of_le (hr : r ≤ n) (a : Matrix (Fin r) (Fin r) Q.x.K) : (upperLeftBlockEmbed n a).det = a.det := by
  rw [upperLeftBlockEmbed_eq_lowerBlockMatrix hr, BB, det_submatrix_equiv_self, det_fromBlocks_zero₁₂, det_one, mul_one]

theorem det_orbitPoint_of_le (hr : r ≤ n) (X : Fin (n - r) → Fin r → Q.y.K) : (Q.sX n r X).det = 1 := by
  rw [orbitPoint_eq_lowerBlockMatrix Q hr, BB, det_submatrix_equiv_self, det_fromBlocks_zero₁₂, det_one, det_one, mul_one]

theorem G_det (hr : r ≤ n) (bA : QL.TA n r → Q.x.K) (bB : QL.UpperTriangularTailIndex n r → Q.x.K) (Z : Fin r × Fin (n - r - 1) → Q.x.K)
    (a : Matrix (Fin r) (Fin r) Q.x.K) (z : Fin r → Q.x.K) :
    (Q.splitUnipotentSection n r bA bB Z * upperLeftBlockEmbed n a * Q.nUp n r r z).det = a.det := by
  rw [det_mul, det_mul, det_splitUnipotentSection_eq_one, det_upperLeftBlockEmbed_of_le Q hr, nUp_det Q le_rfl, one_mul, mul_one]

theorem coordinates_submatrix_eq_fromBlocks (h : r + (t + r) = n) (bA : QL.TA n r → Q.x.K) (bB : QL.UpperTriangularTailIndex n r → Q.x.K)
    (Z : Fin r × Fin (n - r - 1) → Q.x.K) (a : Matrix (Fin r) (Fin r) Q.x.K) (z : Fin r → Q.x.K) :
    (Q.splitUnipotentSection n r bA bB Z * upperLeftBlockEmbed n a * Q.nUp n r r z).submatrix (eq3 h) (eq3 h) =
      fromBlocks a ((Q.splitUnipotentSection n r bA bB Z * upperLeftBlockEmbed n a * Q.nUp n r r z).submatrix (eq3 h) (eq3 h)).toBlocks₁₂ 0
        ((Q.splitUnipotentSection n r bA bB Z * upperLeftBlockEmbed n a * Q.nUp n r r z).submatrix (eq3 h) (eq3 h)).toBlocks₂₂ := by
  refine (fromBlocks_toBlocks _).symm.trans ?_
  congr 1
  · exact Matrix.ext fun i j => block_upper_left_eq Q bA bB Z a z h i j
  · exact Matrix.ext fun i j => block_lower_left_eq_zero Q bA bB Z a z h i j

theorem sX_submatrix_eq_fromBlocks (h : r + (t + r) = n) :
    (Q.sX n r (Q.eRS n r)).submatrix (eq3 h) (eq3 h) =
      fromBlocks 1 0 ((Q.sX n r (Q.eRS n r)).submatrix (eq3 h) (eq3 h)).toBlocks₂₁ 1 := by
  refine (fromBlocks_toBlocks _).symm.trans ?_
  congr 1
  · exact Matrix.ext fun i j => by rw [one_apply]; exact sX_apply_inl_inl Q h i j
  · exact Matrix.ext fun i j => sX_apply_inl_inr Q h i j
  · exact Matrix.ext fun i j => by rw [one_apply]; exact sX_apply_inr_inr Q h i j

theorem orbitPoint_inv_eq_fromBlocks (h : r + (t + r) = n) :
    (Q.sX n r (Q.eRS n r))⁻¹.submatrix (eq3 h) (eq3 h) =
      fromBlocks 1 0 (-((Q.sX n r (Q.eRS n r)).submatrix (eq3 h) (eq3 h)).toBlocks₂₁) 1 := by
  rw [← inv_submatrix_equiv, sX_submatrix_eq_fromBlocks Q h]
  refine inv_eq_right_inv ?_
  rw [fromBlocks_multiply]
  simp

theorem eqM {A B C : Matrix (Fin n) (Fin n) Q.x.K} (hA : IsUnit A.det) : A * (A⁻¹ * B * C) = B * C := by
  rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hA]

theorem eqN {A B C : Matrix (Fin n) (Fin n) Q.x.K} (hA : IsUnit A.det) (hC : IsUnit C.det) :
    C * (A⁻¹ * B * C)⁻¹ = B⁻¹ * A := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hA, mul_nonsing_inv_cancel_left _ _ hC]

theorem core (h : r + (t + r) = n) (c : Fin r) (hc : c.val + 1 = r)
    (bA : QL.TA n r → Q.x.K) (bB₁ bB₂ : QL.UpperTriangularTailIndex n r → Q.x.K) (Z₁ Z₂ : Fin r × Fin (n - r - 1) → Q.x.K)
    (μ₁ μ₂ : Fin r → ℤ) (k₁ k₂ : RamanujanSelberg.KO Q.x.v r) (z₁ z₂ : Fin r → Q.x.K) (ζ : Q.x.Kˣ) {R₀ R₁ : ℝ}
    (hM : EB ((ζ : Q.x.K) • ((Q.splitUnipotentSection n r bA bB₁ Z₁ * upperLeftBlockEmbed n (aI Q.D μ₁ k₁) * Q.nUp n r r z₁)⁻¹ *
      Q.sX n r (Q.eRS n r) * (Q.splitUnipotentSection n r 0 bB₂ Z₂ * upperLeftBlockEmbed n (aI Q.D μ₂ k₂) * Q.nUp n r r z₂))) R₀)
    (hN : EB (((ζ⁻¹ : Q.x.Kˣ) : Q.x.K) • ((Q.splitUnipotentSection n r bA bB₁ Z₁ * upperLeftBlockEmbed n (aI Q.D μ₁ k₁) * Q.nUp n r r z₁)⁻¹ *
      Q.sX n r (Q.eRS n r) * (Q.splitUnipotentSection n r 0 bB₂ Z₂ * upperLeftBlockEmbed n (aI Q.D μ₂ k₂) * Q.nUp n r r z₂))⁻¹) R₁) :
    ‖2 * Q.dv‖ * (Q.x.q : ℝ) ^ (-(μ₂ c)) ≤ ‖((ζ⁻¹ : Q.x.Kˣ) : Q.x.K)‖ * R₀ ∧
    ‖2 * Q.dv‖ * (Q.x.q : ℝ) ^ (-(μ₁ c)) ≤ ‖(ζ : Q.x.K)‖ * R₁ ∧
    ∀ P : ℝ, 1 ≤ P → ‖2 * Q.dv‖ ≤ P → ‖2 * Q.dv‖⁻¹ ≤ P → ‖(ζ : Q.x.K)‖ ≤ P →
      ‖((ζ⁻¹ : Q.x.Kˣ) : Q.x.K)‖ ≤ P → R₀ ≤ P → R₁ ≤ P → EB (aI Q.D μ₁ k₁) P → EB (aI Q.D μ₂ k₂) P →
      ‖(aI Q.D μ₁ k₁).det‖⁻¹ ≤ P → ‖(aI Q.D μ₂ k₂).det‖⁻¹ ≤ P →
      EB (Q.splitUnipotentSection n r bA bB₁ Z₁ * upperLeftBlockEmbed n (aI Q.D μ₁ k₁) * Q.nUp n r r z₁) (P ^ (3 * r + 8)) ∧
      EB (Q.splitUnipotentSection n r 0 bB₂ Z₂ * upperLeftBlockEmbed n (aI Q.D μ₂ k₂) * Q.nUp n r r z₂) (P ^ (3 * r + 8)) := by
  have hr : r ≤ n := by omega
  have hda : ∀ (μ : Fin r → ℤ) (k : RamanujanSelberg.KO Q.x.v r), (aI Q.D μ k).det ≠ 0 := fun μ k e => by
    have := norm_det_aI Q.D μ k
    rw [e, norm_zero] at this
    exact (zpow_pos (zero_lt_one.trans (one_lt_q Q.x)) _).ne' this.symm
  set a₁ := aI Q.D μ₁ k₁ with ha₁
  set a₂ := aI Q.D μ₂ k₂ with ha₂
  set G₁ := Q.splitUnipotentSection n r bA bB₁ Z₁ * upperLeftBlockEmbed n a₁ * Q.nUp n r r z₁ with hG₁
  set G₂ := Q.splitUnipotentSection n r 0 bB₂ Z₂ * upperLeftBlockEmbed n a₂ * Q.nUp n r r z₂ with hG₂
  set s := Q.sX n r (Q.eRS n r) with hs
  set M := G₁⁻¹ * s * G₂ with hMdef
  have hu₁ : IsUnit G₁.det := by rw [hG₁, G_det Q hr]; exact isUnit_iff_ne_zero.2 (hda _ _)
  have hu₂ : IsUnit G₂.det := by rw [hG₂, G_det Q hr]; exact isUnit_iff_ne_zero.2 (hda _ _)
  have eM : G₁ * M = s * G₂ := eqM Q hu₁
  have eN : G₂ * M⁻¹ = s⁻¹ * G₁ := eqN Q hu₁ hu₂
  set E := eq3 h with hE
  have sm : ∀ A B : Matrix (Fin n) (Fin n) Q.x.K, (A * B).submatrix E E = A.submatrix E E * B.submatrix E E :=
    fun A B => (submatrix_mul_equiv A B E E E).symm
  set w₁ := (G₁.submatrix E E).toBlocks₁₂
  set w₂ := (G₂.submatrix E E).toBlocks₁₂
  set Y₁ := (G₁.submatrix E E).toBlocks₂₂ with hY₁
  set Y₂ := (G₂.submatrix E E).toBlocks₂₂ with hY₂
  set X := (s.submatrix E E).toBlocks₂₁ with hX
  have hXl : ∀ i j, X (Sum.inl i) j = 0 := fun i j => sXl Q h i j
  have hXr : ∀ i j, X (Sum.inr i) j = if i = j then 2 * Q.dv else 0 := fun i j => sXr Q h i j
  have bG₁ : G₁.submatrix E E = fromBlocks a₁ w₁ 0 Y₁ := coordinates_submatrix_eq_fromBlocks Q h _ _ _ _ _
  have bG₂ : G₂.submatrix E E = fromBlocks a₂ w₂ 0 Y₂ := coordinates_submatrix_eq_fromBlocks Q h _ _ _ _ _
  have E1 : G₁.submatrix E E * M.submatrix E E = s.submatrix E E * G₂.submatrix E E := by
    rw [← sm, ← sm, eM]
  rw [bG₁, bG₂, sX_submatrix_eq_fromBlocks Q h, ← fromBlocks_toBlocks (M.submatrix E E), fromBlocks_multiply,
    fromBlocks_multiply] at E1
  obtain ⟨-, -, e1, e2⟩ := fromBlocks_inj.1 E1
  simp only [Matrix.zero_mul, zero_add, Matrix.one_mul, add_zero, Matrix.mul_zero] at e1 e2
  have E2 : G₂.submatrix E E * M⁻¹.submatrix E E = s⁻¹.submatrix E E * G₁.submatrix E E := by
    rw [← sm, ← sm, eN]
  rw [bG₁, bG₂, orbitPoint_inv_eq_fromBlocks Q h, ← fromBlocks_toBlocks (M⁻¹.submatrix E E), fromBlocks_multiply,
    fromBlocks_multiply] at E2
  obtain ⟨-, -, e3, e4⟩ := fromBlocks_inj.1 E2
  simp only [Matrix.zero_mul, zero_add, Matrix.one_mul, add_zero, Matrix.mul_zero] at e3 e4
  obtain ⟨hY₁l, hT₁, hrow₁⟩ := block_lower_right_structure Q bA bB₁ Z₁ a₁ z₁ h Y₁ fun i j => rfl
  obtain ⟨hY₂l', hT₂, hrow₂⟩ := block_lower_right_structure Q 0 bB₂ Z₂ a₂ z₂ h Y₂ fun i j => rfl
  have hY₂d := block_lower_right_inl_inl Q bB₂ Z₂ a₂ z₂ h Y₂ fun i j => rfl
  have hR₀ : 0 ≤ R₀ := (norm_nonneg _).trans (hM (E (Sum.inl c)) (E (Sum.inl c)))
  have hR₁ : 0 ≤ R₁ := (norm_nonneg _).trans (hN (E (Sum.inl c)) (E (Sum.inl c)))
  have mM : ∀ i j, ‖M i j‖ ≤ ‖((ζ⁻¹ : Q.x.Kˣ) : Q.x.K)‖ * R₀ := fun i j => by
    have : M i j = ((ζ⁻¹ : Q.x.Kˣ) : Q.x.K) * (((ζ : Q.x.K) • M) i j) := by
      rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    rw [this, norm_mul]; exact mul_le_mul_of_nonneg_left (hM i j) (norm_nonneg _)
  have mN : ∀ i j, ‖M⁻¹ i j‖ ≤ ‖(ζ : Q.x.K)‖ * R₁ := fun i j => by
    have : M⁻¹ i j = (ζ : Q.x.K) * ((((ζ⁻¹ : Q.x.Kˣ) : Q.x.K) • M⁻¹) i j) := by
      rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    rw [this, norm_mul]; exact mul_le_mul_of_nonneg_left (hN i j) (norm_nonneg _)
  have diagk : ∀ (μ : Fin r → ℤ) (k : RamanujanSelberg.KO Q.x.v r), aI Q.D μ k * (k.1⁻¹).val = diagonal fun i => (Q.D.ϖ ^ μ i).val :=
    fun μ k => by rw [aI, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  refine ⟨?_, ?_, ?_⟩
  · have hrow : ∀ j, M (E (Sum.inr (Sum.inr c))) (E (Sum.inl j)) = 2 * Q.dv * a₂ c j := fun j => by
      have := congrFun (congrFun e1 (Sum.inr c)) j
      rw [Matrix.mul_apply, mul_apply_inr_eq_mul hXr] at this
      rw [← this]
      simp only [hrow₁ c hc, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rfl
    have key : ∑ j, M (E (Sum.inr (Sum.inr c))) (E (Sum.inl j)) * (k₂.1⁻¹).val j c =
        2 * Q.dv * (Q.D.ϖ ^ μ₂ c).val := by
      simp only [hrow, mul_assoc, ← Finset.mul_sum]
      rw [← Matrix.mul_apply, diagk, diagonal_apply_eq]
    have := congrArg norm key
    rw [norm_mul, norm_uniformizer_zpow₃] at this
    rw [← this]
    refine norm_sum_le_of_forall_norm_le₄ _ _ (mul_nonneg (norm_nonneg _) hR₀) fun j _ => ?_
    rw [norm_mul]
    calc _ ≤ (‖((ζ⁻¹ : Q.x.Kˣ) : Q.x.K)‖ * R₀) * 1 :=
          mul_le_mul (mM _ _) ((EB_one_and_EB_inv_one_of_mem_KO k₂.2).2 j c) (norm_nonneg _) (mul_nonneg (norm_nonneg _) hR₀)
      _ = _ := mul_one _
  · have hrow : ∀ j, M⁻¹ (E (Sum.inr (Sum.inr c))) (E (Sum.inl j)) = -(2 * Q.dv * a₁ c j) := fun j => by
      have := congrFun (congrFun e3 (Sum.inr c)) j
      rw [Matrix.mul_apply, Matrix.neg_mul, Matrix.neg_apply, mul_apply_inr_eq_mul hXr] at this
      rw [← this]
      simp only [hrow₂ c hc, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rfl
    have key : ∑ j, M⁻¹ (E (Sum.inr (Sum.inr c))) (E (Sum.inl j)) * (k₁.1⁻¹).val j c =
        -(2 * Q.dv * (Q.D.ϖ ^ μ₁ c).val) := by
      simp only [hrow, neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
      rw [← Matrix.mul_apply, diagk, diagonal_apply_eq]
    have := congrArg norm key
    rw [norm_neg, norm_mul, norm_uniformizer_zpow₃] at this
    rw [← this]
    refine norm_sum_le_of_forall_norm_le₄ _ _ (mul_nonneg (norm_nonneg _) hR₁) fun j _ => ?_
    rw [norm_mul]
    calc _ ≤ (‖(ζ : Q.x.K)‖ * R₁) * 1 :=
          mul_le_mul (mN _ _) ((EB_one_and_EB_inv_one_of_mem_KO k₁.2).2 j c) (norm_nonneg _) (mul_nonneg (norm_nonneg _) hR₁)
      _ = _ := mul_one _
  · intro P hP hdP hdP' hz hz' hR₀P hR₁P ha₁P ha₂P hd₁ hd₂
    have hP0 : (0 : ℝ) ≤ P := zero_le_one.trans hP
    have bM : EB M (P ^ 2) := fun i j => (mM i j).trans (by rw [sq]; exact mul_le_mul hz' hR₀P hR₀ hP0)
    have bN : EB M⁻¹ (P ^ 2) := fun i j => (mN i j).trans (by rw [sq]; exact mul_le_mul hz hR₁P hR₁ hP0)
    obtain ⟨bY₁, bY₂, bw₁, bw₂⟩ := blocks (two_mul_splitDelta_ne_zero Q) hP hdP hdP' ha₁P ha₂P (hda _ _) (hda _ _) hd₁ hd₂ hXl hXr
      hY₁l hY₂l' hY₂d hT₁ hT₂ (M21 := (M.submatrix E E).toBlocks₂₁) (M22 := (M.submatrix E E).toBlocks₂₂)
      (N21 := (M⁻¹.submatrix E E).toBlocks₂₁) (N22 := (M⁻¹.submatrix E E).toBlocks₂₂)
      (fun i j => bM _ _) (fun i j => bM _ _) (fun i j => bN _ _) (fun i j => bN _ _) e1 e2
      (by rw [← Matrix.neg_mul]; exact e3) (by rw [sub_eq_neg_add, ← Matrix.neg_mul]; exact e4)
    have fin : ∀ (Gm : Matrix (Fin n) (Fin n) Q.x.K) (a : Matrix (Fin r) (Fin r) Q.x.K) w Y,
        Gm.submatrix E E = fromBlocks a w 0 Y → EB a P → EB w (P ^ (3 * r + 8)) → EB Y (P ^ (3 * r + 8)) →
        EB Gm (P ^ (3 * r + 8)) := fun Gm a w Y e ha hw hY i j => by
      have : Gm i j = Gm.submatrix E E (E.symm i) (E.symm j) := by simp
      rw [this, e]
      rcases E.symm i with i' | i' <;> rcases E.symm j with j' | j'
      · exact (ha i' j').trans (le_self_pow₀ hP (by omega))
      · exact hw i' j'
      · simp [pow_nonneg hP0]
      · exact hY i' j'
    exact ⟨fin G₁ a₁ w₁ Y₁ bG₁ ha₁P bw₁ bY₁, fin G₂ a₂ w₂ Y₂ bG₂ ha₂P bw₂ bY₂⟩

end ArtinGaloisProofs.IwasawaCoordinateBounds
