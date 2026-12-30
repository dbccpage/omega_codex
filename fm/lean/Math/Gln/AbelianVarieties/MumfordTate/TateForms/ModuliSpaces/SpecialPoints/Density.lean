import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.ComplexStructures.PolynomialComplexStructure
import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SpecialPoints.PolynomialCriterion
import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixExponential.StabiliserLogarithm

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

section lmC62ops
open scoped Matrix.Norms.Operator

theorem exp_half_pi_smul_of_mul_self_eq_neg_one {m : ℕ} {Z : Mat ℝ m} (hZ : Z * Z = -1) :
    NormedSpace.exp ((Real.pi / 2) • Z) = Z := by
  let f : ℂ →ₐ[ℝ] Mat ℝ m := Complex.liftAux Z hZ
  have hf : Continuous f := f.toLinearMap.continuous_of_finiteDimensional
  have h1 : f ((Real.pi / 2 : ℝ) • I) = (Real.pi / 2) • Z := by
    rw [map_smul]; simp [f]
  let f' : ℂ →+* Mat ℝ m := f
  have hf' : Continuous f' := hf
  have h2 : NormedSpace.exp ((Real.pi / 2 : ℝ) • I) = I := by
    rw [← Complex.exp_eq_exp_ℂ, Complex.real_smul]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast; ring
  have h3 : f I = Z := by simp [f]
  calc NormedSpace.exp ((Real.pi / 2) • Z) = NormedSpace.exp (f' ((Real.pi / 2 : ℝ) • I)) := by
        rw [← h1]; rfl
    _ = f' (NormedSpace.exp ((Real.pi / 2 : ℝ) • I)) := (NormedSpace.map_exp f' hf' _).symm
    _ = Z := by rw [h2]; exact h3

end lmC62ops

theorem aeval_conj_real_matrix_inv {m : ℕ} {k X : Mat ℝ m} (h1 : k⁻¹ * k = 1) (h2 : k * k⁻¹ = 1)
    (q : Polynomial ℝ) :
    Polynomial.aeval (k * X * k⁻¹) q = k * Polynomial.aeval X q * k⁻¹ := by
  have hp : ∀ n : ℕ, (k * X * k⁻¹) ^ n = k * X ^ n * k⁻¹ := by
    intro n
    induction n with
    | zero => simp [h2]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc k⁻¹ k, h1, Matrix.one_mul]
  induction q using Polynomial.induction_on' with
  | add p q hp' hq' => simp only [map_add, hp', hq', Matrix.mul_add, Matrix.add_mul]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, hp, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul]

theorem entrySumNorm_sum_le {m : ℕ} (s : Finset (Fin d)) (f : Fin d → Mat ℝ m) :
    nm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nm_add _ _).trans (by linarith)

theorem exists_rat_near_mem_stabilizer_algebra (W : Submodule ℚ (Ten ℚ J (g + g))) {E : Mat ℝ (g + g)}
    (hE : E ∈ stabL (bc ℝ W)) {η : ℝ} (hη : 0 < η) : ∃ x ∈ stabL W, nm (qr x - E) ≤ η := by
  obtain ⟨d, b, hb, -, hspan, -⟩ := exists_rational_basis_stabilizerLie W
  obtain ⟨L, hL⟩ := exists_submodule_eq_stabilizerLie W
  have hE' : E ∈ lin (fun i => qr (b i)) := by rw [← SetLike.mem_coe, hspan]; exact hE
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hE'
  set Cb : ℝ := ∑ i, nm (qr (b i)) with hCb
  have hCb0 : 0 ≤ Cb := Finset.sum_nonneg fun i _ => matrixNorm_nonneg₅ _
  have hη' : 0 < η / (Cb + 1) := by positivity
  have hq : ∀ i, ∃ t : ℚ, |(t : ℝ) - c i| ≤ η / (Cb + 1) := by
    intro i
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (show c i - η / (Cb + 1) < c i + η / (Cb + 1) by linarith)
    exact ⟨t, abs_sub_le_iff.2 ⟨by linarith, by linarith⟩⟩
  choose t ht using hq
  refine ⟨∑ i, t i • b i, ?_, ?_⟩
  · have hm : ∑ i, t i • b i ∈ L :=
      L.sum_mem fun i _ => L.smul_mem _ (by rw [← SetLike.mem_coe, hL]; exact hb i)
    rwa [← SetLike.mem_coe, hL] at hm
  · have hqr : qr (∑ i, t i • b i) - E = ∑ i, ((t i : ℝ) - c i) • qr (b i) := by
      rw [← hc]
      ext a a'
      simp [qr, Matrix.sum_apply, Finset.sum_sub_distrib, sub_mul]
    rw [hqr]
    calc nm (∑ i, ((t i : ℝ) - c i) • qr (b i)) ≤ ∑ i, nm (((t i : ℝ) - c i) • qr (b i)) :=
          entrySumNorm_sum_le _ _
      _ ≤ ∑ i, η / (Cb + 1) * nm (qr (b i)) := by
          refine Finset.sum_le_sum fun i _ => (nm_smul _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (by rw [Real.norm_eq_abs]; exact ht i) (matrixNorm_nonneg₅ _)
      _ = η / (Cb + 1) * Cb := by rw [Finset.mul_sum]
      _ ≤ η := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith

set_option maxHeartbeats 1000000 in
theorem exists_special {W : Submodule ℚ (Ten ℚ J (g + g))} {k : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k)
    (h : FrameComplexStructure₅ k ∈ stabL (bc ℝ W)) {r : ℝ} (hr : 0 < r) :
    ∃ a ∈ stabG (bc ℝ W), nm (k * a * k⁻¹ - 1) ≤ r ∧ Special (k * a) := by
  classical
  set Wr := bc ℝ W with hWr
  set E := FrameComplexStructure₅ k with hEdef
  have hk1 : k⁻¹ * k = 1 := symplectic_matrix_inv_mul_cancel hk
  have hk2 : k * k⁻¹ = 1 := symplectic_matrix_mul_inv_cancel hk
  have hc_mul : ∀ X Y : Mat ℝ (g + g), k * (X * Y) * k⁻¹ = (k * X * k⁻¹) * (k * Y * k⁻¹) := by
    intro X Y; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc k⁻¹ k, hk1, Matrix.one_mul]
  have hc_neg : ∀ X : Mat ℝ (g + g), k * (-X) * k⁻¹ = -(k * X * k⁻¹) := by
    intro X; rw [Matrix.mul_neg, Matrix.neg_mul]
  have hc_one : k * 1 * k⁻¹ = 1 := by rw [Matrix.mul_one, hk2]
  have hc_inj : ∀ X Y : Mat ℝ (g + g), k * X * k⁻¹ = k * Y * k⁻¹ → X = Y := by
    intro X Y hXY
    have e := congrArg (fun Z => k⁻¹ * Z * k) hXY
    simp only [Matrix.mul_assoc, hk1, Matrix.mul_one] at e
    simpa only [← Matrix.mul_assoc, hk1, Matrix.one_mul] using e
  have hkE : k * E * k⁻¹ = StandardAlternatingMatrix₂ ℝ g := by
    simp only [hEdef, FrameComplexStructure₅, Matrix.mul_assoc, hk2, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hk2, Matrix.one_mul]
  have hEs1 : StandardAlternatingMatrix₂ ℝ g * StandardAlternatingMatrix₂ ℝ g = -1 := symplecticForm_mul_self
  have hEE : E * E = -1 := hc_inj _ _ (by rw [hc_mul, hkE, hEs1, hc_neg, hc_one])
  have hEinv : E⁻¹ = -E := Matrix.inv_eq_left_inv (by rw [Matrix.neg_mul, hEE, neg_neg])
  have hEEi : E * E⁻¹ = 1 := by rw [hEinv, Matrix.mul_neg, hEE, neg_neg]
  have hEiE : E⁻¹ * E = 1 := by rw [hEinv, Matrix.neg_mul, hEE, neg_neg]
  have hEu : IsUnit E := ⟨⟨E, E⁻¹, hEEi, hEiE⟩, rfl⟩
  have hkEi : k * E⁻¹ * k⁻¹ = (StandardAlternatingMatrix₂ ℝ g)⁻¹ := by
    have : (StandardAlternatingMatrix₂ ℝ g)⁻¹ = -StandardAlternatingMatrix₂ ℝ g := Matrix.inv_eq_left_inv (by rw [Matrix.neg_mul, hEs1, neg_neg])
    rw [this, hEinv, hc_neg, hkE]
  obtain ⟨Lr, hLr⟩ := exists_submodule_eq_stabilizerLie Wr
  have hsm : ∀ (c : ℝ) (X : Mat ℝ (g + g)), X ∈ stabL Wr → c • X ∈ stabL Wr := by
    intro c X hX
    rw [← hLr] at hX ⊢
    exact Lr.smul_mem c hX
  obtain ⟨ε₂, hε₂, hlog⟩ := exists_log_stab ℝ g J
  set C := nm (StandardAlternatingMatrix₂ ℝ g) with hC
  have hC0 : 0 ≤ C := matrixNorm_nonneg₅ _
  set D := (C * C + 1) * (2 * C + 1) with hD
  have hD1 : 2 * C + 1 ≤ D := by nlinarith
  set μ := min ε₂ (min r (1 / 4)) with hμ
  have hμ0 : 0 < μ := lt_min hε₂ (lt_min hr (by norm_num))
  set δ := μ / D with hδ
  have hδ0 : 0 < δ := div_pos hμ0 (by linarith)
  have hδD : D * δ = μ := by
    have hD0 : D ≠ 0 := by linarith
    rw [hδ, mul_div_assoc', mul_comm D μ, mul_div_assoc, div_self hD0, mul_one]
  obtain ⟨ε, hε, hsign⟩ := exists_sign g J hδ0
  obtain ⟨W', -, hW'L⟩ := exists_stab_frame Wr hk
  set K := nm k * nm k⁻¹ + 1 with hK
  have hK0 : 0 < K := by have := mul_nonneg (matrixNorm_nonneg₅ k) (matrixNorm_nonneg₅ k⁻¹); linarith
  obtain ⟨x, hx, hxE⟩ := exists_rat_near_mem_stabilizer_algebra W h (η := ε / K) (by positivity)
  have hqx : qr x = x.map (algebraMap ℚ ℝ) := by ext i j; simp [qr]
  have hxr : qr x ∈ stabL Wr := by rw [hqx]; exact map_mem_stabilizerLie_baseChange_iff.2 hx
  set X := k * qr x * k⁻¹ with hX
  have hXi : IsInSymplecticLieAlgebra X := (mem_stabilizerLie_iff.1 hxr).1.conj hk
  have hXE : nm (X - StandardAlternatingMatrix₂ ℝ g) ≤ ε := by
    have e : X - StandardAlternatingMatrix₂ ℝ g = k * (qr x - E) * k⁻¹ := by
      rw [← hkE, hX, Matrix.mul_sub, Matrix.sub_mul]
    rw [e]
    calc nm (k * (qr x - E) * k⁻¹) ≤ nm k * nm (qr x - E) * nm k⁻¹ :=
          (matrixNorm_mul_le₄ _ _).trans (mul_le_mul_of_nonneg_right (matrixNorm_mul_le₄ _ _) (matrixNorm_nonneg₅ _))
      _ = (nm k * nm k⁻¹) * nm (qr x - E) := by ring
      _ ≤ K * (ε / K) := mul_le_mul (by linarith) hxE (matrixNorm_nonneg₅ _) hK0.le
      _ = ε := by rw [mul_div_assoc', mul_comm K ε, mul_div_assoc, div_self hK0.ne', mul_one]
  obtain ⟨q, hqq, hqE, hqW⟩ := hsign X hXi hXE
  set J' := Polynomial.aeval (qr x) q with hJ'
  have hPJ : Polynomial.aeval X q = k * J' * k⁻¹ := aeval_conj_real_matrix_inv hk1 hk2 q
  have hJ'L : J' ∈ stabL Wr := by
    have h1 : X ∈ stabL W' := (hW'L (qr x)).2 hxr
    have h2 := hqW W' h1
    rw [hPJ] at h2
    exact (hW'L J').1 h2
  have hJJ : J' * J' = -1 := hc_inj _ _ (by rw [hc_mul, ← hPJ, hqq, hc_neg, hc_one])
  have hPE : nm (k * J' * k⁻¹ - StandardAlternatingMatrix₂ ℝ g) ≤ δ := by rw [← hPJ]; exact hqE
  have hEG : E ∈ stabG Wr := by
    have h1 := exp_mem_stabiliser_of_mem_stabiliserLie (hsm (Real.pi / 2) E h)
    rwa [exp_half_pi_smul_of_mul_self_eq_neg_one hEE] at h1
  have hJ'G : J' ∈ stabG Wr := by
    have h1 := exp_mem_stabiliser_of_mem_stabiliserLie (hsm (Real.pi / 2) J' hJ'L)
    rwa [exp_half_pi_smul_of_mul_self_eq_neg_one hJJ] at h1
  set M := E⁻¹ * J' with hM
  have hMG : M ∈ stabG Wr := mul_mem_stabilizerGroup (inv_mem_stabilizerGroup hEG) hJ'G
  have hkM : k * M * k⁻¹ - 1 = StandardAlternatingMatrix₂ ℝ g * (StandardAlternatingMatrix₂ ℝ g - k * J' * k⁻¹) := by
    rw [hM, hc_mul, hkEi]
    have : (StandardAlternatingMatrix₂ ℝ g)⁻¹ = -StandardAlternatingMatrix₂ ℝ g := Matrix.inv_eq_left_inv (by rw [Matrix.neg_mul, hEs1, neg_neg])
    rw [this, Matrix.mul_sub, hEs1, Matrix.neg_mul]
    abel
  have hMn : nm (k * M * k⁻¹ - 1) ≤ C * δ := by
    have hPE' : nm (StandardAlternatingMatrix₂ ℝ g - k * J' * k⁻¹) ≤ δ := by rw [← neg_sub, entryNorm_neg]; exact hPE
    rw [hkM]; exact (matrixNorm_mul_le₄ _ _).trans (mul_le_mul_of_nonneg_left hPE' hC0)
  have hCδ : C * δ ≤ D * δ := mul_le_mul_of_nonneg_right (by nlinarith) hδ0.le
  have hμ1 : μ ≤ ε₂ := min_le_left _ _
  have hμ2 : μ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hμ3 : μ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Y, hYL, hYM, hYn⟩ := hlog Wr k M hk hMG (by linarith)
  set ρ := 2 * (C * δ) with hρ
  set Yh := k * Y * k⁻¹ with hYh
  have hYρ : nm Yh ≤ ρ := by linarith
  have hρ0 : 0 ≤ ρ := by positivity
  set R := (C * C + 1) * ρ with hR
  have hRD : R ≤ D * δ := by
    rw [hR, hρ, hD]
    have : 0 ≤ C * C + 1 := by positivity
    nlinarith
  have hρR : ρ ≤ R := by rw [hR]; nlinarith
  have hEY : E * Y * E⁻¹ = -Y := by
    have hEsu : IsUnit (StandardAlternatingMatrix₂ ℝ g) := isSymplectic_symplecticForm.isUnit
    set A := StandardAlternatingMatrix₂ ℝ g * Yh * (StandardAlternatingMatrix₂ ℝ g)⁻¹ with hA
    set B := -Yh with hB
    have hexpY : NormedSpace.exp Yh = k * M * k⁻¹ := by
      rw [hYh, Matrix.exp_conj _ _ hk.isUnit, hYM]
    have hAk : A = k * (E * Y * E⁻¹) * k⁻¹ := by rw [hc_mul, hc_mul, hkE, hkEi]
    have hBk : B = k * (-Y) * k⁻¹ := by rw [hc_neg]
    have hMi : M⁻¹ = -(J' * E) := Matrix.inv_eq_left_inv (by
      rw [hM, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E, hEEi, Matrix.one_mul, hJJ, neg_neg])
    have eA : NormedSpace.exp A = k * (E * M * E⁻¹) * k⁻¹ := by
      have hkk : ∀ Z : Mat ℝ (g + g), k⁻¹ * (k * Z) = Z := fun Z => by
        rw [← Matrix.mul_assoc, hk1, Matrix.one_mul]
      rw [hA, Matrix.exp_conj _ _ hEsu, hexpY, ← hkEi, ← hkE]
      simp only [Matrix.mul_assoc, hkk]
    have eB : NormedSpace.exp B = k * M⁻¹ * k⁻¹ := by
      rw [hBk, Matrix.exp_conj _ _ hk.isUnit, Matrix.exp_neg, hYM]
    have eM : E * M * E⁻¹ = M⁻¹ := by
      rw [hMi, hM, ← Matrix.mul_assoc E, hEEi, Matrix.one_mul, hEinv, Matrix.mul_neg]
    have hexp : NormedSpace.exp A = NormedSpace.exp B := by rw [eA, eB, eM]
    have hAn : nm A ≤ R := by
      calc nm A ≤ C * nm Yh * nm (StandardAlternatingMatrix₂ ℝ g)⁻¹ :=
            (matrixNorm_mul_le₄ _ _).trans (mul_le_mul_of_nonneg_right (matrixNorm_mul_le₄ _ _) (matrixNorm_nonneg₅ _))
        _ = C * C * nm Yh := by rw [IsSymplecticMatrix.matrixNorm_inv_of_isSymplectic isSymplectic_symplecticForm]; ring
        _ ≤ C * C * ρ := mul_le_mul_of_nonneg_left hYρ (by positivity)
        _ ≤ R := by rw [hR]; nlinarith
    have hBn : nm B ≤ R := by rw [hB, entryNorm_neg]; linarith
    have hR1 : R ≤ 1 := by linarith
    have key := entryNorm_exp_sub_exp_sub_le hAn hBn hR1
    rw [hexp, sub_self, zero_sub, entryNorm_neg] at key
    have h0 : nm (A - B) = 0 := by
      have hnn := matrixNorm_nonneg₅ (A - B)
      have hR4 : 2 * R ≤ 1 / 2 := by linarith
      have h2 : 2 * R * nm (A - B) ≤ 1 / 2 * nm (A - B) := mul_le_mul_of_nonneg_right hR4 hnn
      linarith
    have hAB : A = B := sub_eq_zero.1 (eq_zero_of_nm_eq_zero.1 h0)
    exact hc_inj _ _ (by rw [← hAk, ← hBk]; exact hAB)
  set a := NormedSpace.exp ((1 / 2 : ℝ) • Y) with ha
  have haG : a ∈ stabG Wr := exp_mem_stabiliser_of_mem_stabiliserLie (hsm _ Y hYL)
  have haSp : IsSymplecticMatrix a := (mem_stabilizerGroup_iff.1 haG).1
  have hconj : E * ((1 / 2 : ℝ) • Y) * E⁻¹ = -((1 / 2 : ℝ) • Y) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hEY, smul_neg]
  have hainv : a⁻¹ = NormedSpace.exp (-((1 / 2 : ℝ) • Y)) := by rw [Matrix.exp_neg]
  have haE : a⁻¹ * E = E * a := by
    rw [hainv, ← hconj, Matrix.exp_conj _ _ hEu, Matrix.mul_assoc, hEiE, Matrix.mul_one]
  have haa : a * a = M := by
    rw [ha, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    norm_num [hYM]
  have hJk : FrameComplexStructure₅ (k * a) = J' := by
    rw [FrameComplexStructure₅, Matrix.mul_inv_rev]
    calc a⁻¹ * k⁻¹ * StandardAlternatingMatrix₂ ℝ g * (k * a) = a⁻¹ * E * a := by
          rw [hEdef, FrameComplexStructure₅]; simp only [Matrix.mul_assoc]
      _ = E * (a * a) := by rw [haE, Matrix.mul_assoc]
      _ = J' := by rw [haa, hM, ← Matrix.mul_assoc, hEEi, Matrix.one_mul]
  refine ⟨a, haG, ?_, special_of_poly (hk.mul haSp) (mem_stabilizerLie_iff.1 hx).1 (q := q) ?_⟩
  · have e1 : k * a * k⁻¹ = NormedSpace.exp ((1 / 2 : ℝ) • Yh) := by
      rw [ha, ← Matrix.exp_conj _ _ hk.isUnit, hYh, Matrix.mul_smul, Matrix.smul_mul]
    have hs : nm ((1 / 2 : ℝ) • Yh) ≤ (1 / 2) * ρ := by
      have e2 := nm_smul (1 / 2 : ℝ) Yh
      have e3 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
      rw [e3] at e2
      have e4 : 1 / 2 * nm Yh ≤ 1 / 2 * ρ := mul_le_mul_of_nonneg_left hYρ (by norm_num)
      exact e2.trans e4
    rw [e1]
    refine (entryNorm_exp_sub_one_le (by linarith)).trans ?_
    linarith
  · rw [hJk]

end MumfordTateTateForms
