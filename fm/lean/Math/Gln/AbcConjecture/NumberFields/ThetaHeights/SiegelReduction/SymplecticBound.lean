module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.SymplecticGram
public import Gln.AbcConjecture.NumberFields.Preliminaries.Matrix.DeterminantMonotone

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

theorem exists_pos_mul_dotProduct_self_le {n : Type*} [Fintype n] (f : (n → ℝ) → ℝ) (hf : Continuous f)
    (hsmul : ∀ (t : ℝ) (x : n → ℝ), f (t • x) = t ^ 2 * f x) (hpos : ∀ x, x ≠ 0 → 0 < f x) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x, μ * (x ⬝ᵥ x) ≤ f x := by
  have hf0 : f 0 = 0 := by simpa using hsmul 0 0
  have hnn : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ x := fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  set S : Set (n → ℝ) := {x | x ⬝ᵥ x = 1}
  have hSc : IsCompact S := by
    refine (isCompact_closedBall (0 : n → ℝ) 1).of_isClosed_subset
      (isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const) fun x hx => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : x i * x i ≤ x ⬝ᵥ x :=
      Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    have hx1 : x ⬝ᵥ x = 1 := hx
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, sq]
    linarith
  have exists_pow_mul_mem₂ : ∀ x : n → ℝ, x ≠ 0 →
      (Real.sqrt (x ⬝ᵥ x))⁻¹ • x ∈ S ∧ f x = x ⬝ᵥ x * f ((Real.sqrt (x ⬝ᵥ x))⁻¹ • x) := by
    intro x hx
    have hpos' : 0 < x ⬝ᵥ x := lt_of_le_of_ne (hnn x) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
    have hs : Real.sqrt (x ⬝ᵥ x) ^ 2 = x ⬝ᵥ x := Real.sq_sqrt (hnn x)
    have hs0 : Real.sqrt (x ⬝ᵥ x) ≠ 0 := (Real.sqrt_pos.mpr hpos').ne'
    constructor
    · show ((Real.sqrt (x ⬝ᵥ x))⁻¹ • x) ⬝ᵥ ((Real.sqrt (x ⬝ᵥ x))⁻¹ • x) = 1
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt (hnn x), inv_mul_cancel₀ hpos'.ne']
    · rw [hsmul, inv_pow, hs, ← mul_assoc, mul_inv_cancel₀ hpos'.ne', one_mul]
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hSc.exists_isMinOn hne hf.continuousOn
    have hx₀ne : x₀ ≠ 0 := by
      rintro rfl
      have h : (0 : n → ℝ) ⬝ᵥ 0 = 1 := hx₀
      simp at h
    refine ⟨f x₀, hpos x₀ hx₀ne, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx, hf0]
    · obtain ⟨hmem, heq⟩ := exists_pow_mul_mem₂ x hx
      rw [heq, mul_comm]
      exact mul_le_mul_of_nonneg_left (isMinOn_iff.mp hmin _ hmem) (hnn x)
  · refine ⟨1, one_pos, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx, hf0]
    · exact absurd ⟨_, (exists_pow_mul_mem₂ x hx).1⟩ hne

theorem toBlocks_mul_transpose_sub_eq_one {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    γ.toBlocks₁₁.map ((↑) : ℤ → ℝ) * (γ.toBlocks₂₂.map ((↑) : ℤ → ℝ))ᵀ
      - γ.toBlocks₁₂.map ((↑) : ℤ → ℝ) * (γ.toBlocks₂₁.map ((↑) : ℤ → ℝ))ᵀ = 1 := by
  have h := SymplecticGroup.mem_iff.mp hγ
  rw [← fromBlocks_toBlocks γ] at h
  have h21 := congrArg toBlocks₂₁ h
  simp [J, fromBlocks_transpose, fromBlocks_multiply] at h21
  have h' : γ.toBlocks₁₁ * γ.toBlocks₂₂ᵀ - γ.toBlocks₁₂ * γ.toBlocks₂₁ᵀ = 1 := by
    have h21t := congrArg transpose h21
    simpa [transpose_add, transpose_mul, transpose_neg, sub_eq_add_neg] using h21t
  have h2 := congrArg (Int.castRingHom ℝ).mapMatrix h'
  rw [map_sub, map_mul, map_mul, map_one] at h2
  simpa [RingHom.mapMatrix_apply, transpose_map] using h2


def pairForm (X Y : Matrix (Fin g) (Fin g) ℝ) (q d : Fin g → ℝ) : ℝ :=
  (Xᵀ *ᵥ q + d) ⬝ᵥ (Y⁻¹ *ᵥ (Xᵀ *ᵥ q + d)) + q ⬝ᵥ (Y *ᵥ q)

theorem exists_pos_mul_le_pairForm (X : Matrix (Fin g) (Fin g) ℝ) {Y : Matrix (Fin g) (Fin g) ℝ}
    (hY : Y.PosDef) : ∃ μ : ℝ, 0 < μ ∧ ∀ q d, μ * (q ⬝ᵥ q + d ⬝ᵥ d) ≤ pairForm X Y q d := by
  have hq : Continuous fun w : Fin g ⊕ Fin g → ℝ => fun i => w (Sum.inl i) :=
    continuous_pi fun i => continuous_apply _
  have hd : Continuous fun w : Fin g ⊕ Fin g → ℝ => fun i => w (Sum.inr i) :=
    continuous_pi fun i => continuous_apply _
  have hp : Continuous fun w : Fin g ⊕ Fin g → ℝ => Xᵀ *ᵥ (fun i => w (Sum.inl i)) + fun i => w (Sum.inr i) :=
    (continuous_const.matrix_mulVec hq).add hd
  obtain ⟨μ, hμ, h⟩ := exists_pos_mul_dotProduct_self_le
    (fun w : Fin g ⊕ Fin g → ℝ => pairForm X Y (fun i => w (Sum.inl i)) (fun i => w (Sum.inr i)))
    (hp.dotProduct (continuous_const.matrix_mulVec hp) |>.add
      (hq.dotProduct (continuous_const.matrix_mulVec hq)))
    (fun t w => by
      have e1 : (fun i => (t • w) (Sum.inl i)) = t • fun i => w (Sum.inl i) := rfl
      have e2 : (fun i => (t • w) (Sum.inr i)) = t • fun i => w (Sum.inr i) := rfl
      simp only [pairForm, e1, e2, mulVec_smul, ← smul_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring)
    (fun w hw => by
      have hq0 := hY.posSemidef.dotProduct_mulVec_nonneg (fun i => w (Sum.inl i))
      have hp0 := hY.inv.posSemidef.dotProduct_mulVec_nonneg
        (Xᵀ *ᵥ (fun i => w (Sum.inl i)) + fun i => w (Sum.inr i))
      simp only [star_trivial] at hq0 hp0
      by_contra hle
      push Not at hle
      have hqz : (fun i => w (Sum.inl i)) = 0 := by
        by_contra hne
        have := hY.dotProduct_mulVec_pos hne
        simp only [star_trivial] at this
        simp only [pairForm] at hle
        linarith
      have hdz : (fun i => w (Sum.inr i)) = 0 := by
        by_contra hne
        have := hY.inv.dotProduct_mulVec_pos hne
        simp only [star_trivial] at this
        simp only [pairForm, hqz, mulVec_zero, zero_add, dotProduct_zero, add_zero] at hle
        linarith
      apply hw
      funext i
      rcases i with i | i
      · exact congrFun hqz i
      · exact congrFun hdz i)
  refine ⟨μ, hμ, fun q d => ?_⟩
  have := h (Sum.elim q d)
  simpa [dotProduct, Fintype.sum_sum_type] using this

theorem dotProduct_mul_mul_transpose_mulVec {m : Type*} [Fintype m] (M : Matrix (Fin g) m ℝ)
    (N : Matrix m m ℝ) (v : Fin g → ℝ) :
    v ⬝ᵥ ((M * N * Mᵀ) *ᵥ v) = (Mᵀ *ᵥ v) ⬝ᵥ (N *ᵥ (Mᵀ *ᵥ v)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

theorem pow_le_det_symplecticGram {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hY : (τ.map Complex.im).PosDef)
    {μ : ℝ} (hμ : 0 < μ)
    (hF : ∀ q d, μ * (q ⬝ᵥ q + d ⬝ᵥ d) ≤ pairForm (τ.map Complex.re) (τ.map Complex.im) q d) :
    μ ^ g ≤ (symplecticGram γ τ).det := by
  set X := τ.map Complex.re
  set Y := τ.map Complex.im
  set C := γ.toBlocks₂₁.map ((↑) : ℤ → ℝ) with hC
  set D := γ.toBlocks₂₂.map ((↑) : ℤ → ℝ) with hD
  set G : Matrix (Fin g) (Fin g) ℝ := C * Cᵀ + D * Dᵀ with hG
  have hGv : ∀ v, v ⬝ᵥ (G *ᵥ v) = (Cᵀ *ᵥ v) ⬝ᵥ (Cᵀ *ᵥ v) + (Dᵀ *ᵥ v) ⬝ᵥ (Dᵀ *ᵥ v) := by
    intro v
    have hc := dotProduct_mul_mul_transpose_mulVec C 1 v
    have hd := dotProduct_mul_mul_transpose_mulVec D 1 v
    rw [mul_one, one_mulVec] at hc hd
    rw [hG, add_mulVec, dotProduct_add, hc, hd]
  have hRv : ∀ v, v ⬝ᵥ (symplecticGram γ τ *ᵥ v) = pairForm X Y (Cᵀ *ᵥ v) (Dᵀ *ᵥ v) := by
    intro v
    show v ⬝ᵥ (((C * X + D) * Y⁻¹ * (C * X + D)ᵀ + C * Y * Cᵀ) *ᵥ v) = _
    rw [add_mulVec, dotProduct_add, dotProduct_mul_mul_transpose_mulVec,
      dotProduct_mul_mul_transpose_mulVec, transpose_add, transpose_mul, add_mulVec, ← mulVec_mulVec]
    rfl
  have hRherm : (symplecticGram γ τ).IsHermitian := by
    have h1 := (hY.inv.posSemidef.mul_mul_conjTranspose_same (C * X + D)).isHermitian
    have h2 := (hY.posSemidef.mul_mul_conjTranspose_same C).isHermitian
    rw [conjTranspose_eq_transpose_of_trivial] at h1 h2
    exact h1.add h2
  have hGherm : G.IsHermitian := by
    have h1 := (PosSemidef.one (n := Fin g) (R := ℝ)).mul_mul_conjTranspose_same C
    have h2 := (PosSemidef.one (n := Fin g) (R := ℝ)).mul_mul_conjTranspose_same D
    rw [conjTranspose_eq_transpose_of_trivial, mul_one] at h1 h2
    exact h1.isHermitian.add h2.isHermitian
  have hGpd : G.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hGherm fun v hv => ?_
    rw [star_trivial, hGv]
    have hc0 : 0 ≤ (Cᵀ *ᵥ v) ⬝ᵥ (Cᵀ *ᵥ v) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hd0 : 0 ≤ (Dᵀ *ᵥ v) ⬝ᵥ (Dᵀ *ᵥ v) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    by_contra hle
    push Not at hle
    have hc : Cᵀ *ᵥ v = 0 := dotProduct_self_eq_zero.mp (by linarith)
    have hd : Dᵀ *ᵥ v = 0 := dotProduct_self_eq_zero.mp (by linarith)
    apply hv
    calc v = (1 : Matrix (Fin g) (Fin g) ℝ) *ᵥ v := (one_mulVec v).symm
      _ = (γ.toBlocks₁₁.map ((↑) : ℤ → ℝ) * Dᵀ - γ.toBlocks₁₂.map ((↑) : ℤ → ℝ) * Cᵀ) *ᵥ v := by
        rw [toBlocks_mul_transpose_sub_eq_one hγ]
      _ = 0 := by rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hc, hd]; simp
  have hGdet : 1 ≤ G.det := by
    have hGz : G = (Int.castRingHom ℝ).mapMatrix
        (γ.toBlocks₂₁ * γ.toBlocks₂₁ᵀ + γ.toBlocks₂₂ * γ.toBlocks₂₂ᵀ) := by
      rw [map_add, map_mul, map_mul]
      simp [hG, hC, hD, RingHom.mapMatrix_apply, transpose_map]
    have hpos := hGpd.det_pos
    rw [hGz, ← RingHom.map_det] at hpos ⊢
    have hz : 0 < (γ.toBlocks₂₁ * γ.toBlocks₂₁ᵀ + γ.toBlocks₂₂ * γ.toBlocks₂₂ᵀ).det := by
      simpa using hpos
    have hz1 : 1 ≤ (γ.toBlocks₂₁ * γ.toBlocks₂₁ᵀ + γ.toBlocks₂₂ * γ.toBlocks₂₂ᵀ).det := hz
    simpa using (Int.cast_le (R := ℝ)).mpr hz1
  have hμG := hGpd.smul hμ
  have hPSD : (symplecticGram γ τ - μ • G).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (hRherm.sub hμG.isHermitian) fun v => ?_
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, hGv, hRv]
    linarith [hF (Cᵀ *ᵥ v) (Dᵀ *ᵥ v)]
  have hle := AbcNumberFields.Preliminaries₃.det_le_det_of_posSemidef_sub hμG hPSD
  rw [det_smul, Fintype.card_fin] at hle
  calc μ ^ g = μ ^ g * 1 := (mul_one _).symm
    _ ≤ μ ^ g * G.det := mul_le_mul_of_nonneg_left hGdet (pow_nonneg hμ.le g)
    _ ≤ _ := hle

theorem exists_le_norm_det_mobiusDenom {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ γ ∈ symplecticGroup (Fin g) ℤ, κ ≤ ‖(mobiusDenom γ τ).det‖ := by
  have hY : (τ.map Complex.im).PosDef := hτ.2
  obtain ⟨μ, hμ, hF⟩ := exists_pos_mul_le_pairForm (τ.map Complex.re) hY
  have hdetY : 0 < (τ.map Complex.im).det := hY.det_pos
  refine ⟨Real.sqrt ((τ.map Complex.im).det * μ ^ g),
    Real.sqrt_pos.mpr (mul_pos hdetY (pow_pos hμ g)), fun γ hγ => ?_⟩
  have hR := pow_le_det_symplecticGram hγ hY hμ hF
  rw [← Real.sqrt_sq (norm_nonneg (mobiusDenom γ τ).det), norm_det_mobiusDenom_sq hγ hτ]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hR hdetY.le)

end AbcNumberFields.ThetaHeights
