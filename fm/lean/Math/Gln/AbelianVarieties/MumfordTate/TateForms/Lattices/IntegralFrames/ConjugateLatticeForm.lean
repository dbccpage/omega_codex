import Gln.AbelianVarieties.MumfordTate.TateForms.Lattices.IntegralFrames.LatticeBasisTensors

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

theorem exists_conj_basis {γ : Mat ℚ (g + g)} (hγ : IsSymplecticMatrix γ) (hd : Den d γ) {U : Mat ℤ (g + g)}
    {χ M : ℤ} (hU : IsCoprime U.det d)
    (h : ∀ i j, d ^ 2 * M ∣ (Uᵀ * StandardAlternatingMatrix₂ ℤ g * U - χ • StandardAlternatingMatrix₂ ℤ g) i j) :
    ∃ (γ' : Mat ℚ (g + g)) (U' : Mat ℤ (g + g)), IsSymplecticMatrix γ' ∧ Den d γ' ∧ γ' * zq U' = zq U * γ ∧
      ∀ i j, M ∣ (U'ᵀ * StandardAlternatingMatrix₂ ℤ g * U' - χ • StandardAlternatingMatrix₂ ℤ g) i j := by
  classical
  obtain ⟨hd0, Γ, hΓ⟩ := hd
  choose K0 hK using h
  let K : Mat ℤ (g + g) := Matrix.of K0
  have hE : (StandardAlternatingMatrix₂ ℤ g)ᵀ = -StandardAlternatingMatrix₂ ℤ g := symplecticForm_transpose
  have hdz : (d : ℤ) ≠ 0 := by exact_mod_cast hd0
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  have he : (d : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hdz
  have hγ' : γᵀ * StandardAlternatingMatrix₂ ℚ g * γ = StandardAlternatingMatrix₂ ℚ g := hγ
  have hUK : Uᵀ * StandardAlternatingMatrix₂ ℤ g * U = χ • StandardAlternatingMatrix₂ ℤ g + ((d : ℤ) ^ 2 * M) • K := by
    ext i j
    have := hK i j
    simp only [K, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul] at this ⊢
    linarith
  have hΓE : Γᵀ * StandardAlternatingMatrix₂ ℤ g * Γ = ((d : ℤ) ^ 2) • StandardAlternatingMatrix₂ ℤ g := by
    apply intToRatMatrix_injective
    rw [intToRatMatrix_mul₂, intToRatMatrix_mul₂, intToRatMatrix_transpose, intToRatMatrix_smul, intToRatMatrix_symplecticForm, hΓ]
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hγ']
    congr 1
    push_cast
    ring
  obtain ⟨C, hC⟩ : ∃ C, C = χ • StandardAlternatingMatrix₂ ℤ g + M • (Γᵀ * K * Γ) := ⟨_, rfl⟩
  have hA : (U * Γ)ᵀ * StandardAlternatingMatrix₂ ℤ g * (U * Γ) = (d : ℤ) ^ 2 • C := by
    have h1 : (U * Γ)ᵀ * StandardAlternatingMatrix₂ ℤ g * (U * Γ) = Γᵀ * (Uᵀ * StandardAlternatingMatrix₂ ℤ g * U) * Γ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, hUK]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hΓE, hC]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  obtain ⟨B, P, Q, X, Y, hAP, hQ, hB⟩ := exists_lattice_basis_matrix_factorization (U * Γ) he
  obtain ⟨G', hG'⟩ : ∃ G', G' = Xᵀ * C * X + Xᵀ * ((U * Γ)ᵀ * (StandardAlternatingMatrix₂ ℤ g * Y)) +
      Yᵀ * (StandardAlternatingMatrix₂ ℤ g * ((U * Γ) * X)) + (d : ℤ) ^ 2 • (Yᵀ * (StandardAlternatingMatrix₂ ℤ g * Y)) := ⟨_, rfl⟩
  have hG : Bᵀ * StandardAlternatingMatrix₂ ℤ g * B = (d : ℤ) ^ 2 • G' := by
    rw [hG', hB]
    generalize U * Γ = A at hA ⊢
    have hA' : ∀ Z, Aᵀ * (StandardAlternatingMatrix₂ ℤ g * (A * Z)) = (d : ℤ) ^ 2 • (C * Z) := by
      intro Z
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hA, Matrix.smul_mul]
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hA', smul_add, smul_smul]
    abel
  have hGT : G'ᵀ = -G' := by
    have h1 : (d : ℤ) ^ 2 • G'ᵀ = (d : ℤ) ^ 2 • (-G') := by
      rw [← Matrix.transpose_smul, ← hG, smul_neg, ← hG, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hE]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    exact smul_right_injective (Mat ℤ (g + g)) he h1
  have hdetE : (StandardAlternatingMatrix₂ ℤ g).det * (StandardAlternatingMatrix₂ ℤ g).det = 1 := by
    have h1 := congrArg Matrix.det (symplecticForm_mul_self (S := ℤ) (g := g))
    rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, mul_one,
      Even.neg_one_pow ⟨g, rfl⟩] at h1
    exact h1
  have huE : IsUnit (StandardAlternatingMatrix₂ ℤ g).det := isUnit_iff_exists_inv.2 ⟨_, hdetE⟩
  have hdn : (d : ℤ) ^ (g + g) ≠ 0 := pow_ne_zero _ hdz
  have hdΓ : Γ.det ^ 2 = ((d : ℤ) ^ (g + g)) ^ 2 := by
    have h1 := congrArg Matrix.det hΓE
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin] at h1
    apply mul_right_cancel₀ huE.ne_zero
    linear_combination h1
  have h1 : (U * Γ).det = B.det * P.det := by rw [hAP, Matrix.det_mul]
  have h2 : ((d : ℤ) ^ 2) ^ (g + g) = B.det * Q.det := by
    have h3 := congrArg Matrix.det hQ
    rwa [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, Matrix.det_mul] at h3
  have h3 : B.det * (StandardAlternatingMatrix₂ ℤ g).det * B.det = ((d : ℤ) ^ 2) ^ (g + g) * G'.det := by
    have h4 := congrArg Matrix.det hG
    rwa [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul,
      Fintype.card_fin] at h4
  have hdB : (d : ℤ) ^ (g + g) ∣ B.det := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨G'.det * (StandardAlternatingMatrix₂ ℤ g).det, by linear_combination (StandardAlternatingMatrix₂ ℤ g).det * h3 - B.det ^ 2 * hdetE⟩
  obtain ⟨s, hs⟩ := hdB
  have hsd : s ∣ (d : ℤ) ^ (g + g) := by
    refine ⟨Q.det, mul_left_cancel₀ hdn ?_⟩
    rw [hs] at h2
    linear_combination h2
  have hsU : s ∣ U.det := by
    rw [Matrix.det_mul, hs] at h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hdΓ with h5 | h5
    · refine ⟨P.det, mul_right_cancel₀ hdn ?_⟩
      rw [h5] at h1
      linear_combination h1
    · refine ⟨-P.det, mul_right_cancel₀ hdn ?_⟩
      rw [h5] at h1
      linear_combination -h1
  have hsu : IsUnit s := (hU.pow_right (n := g + g)).isUnit_of_dvd' hsU hsd
  have hGdet : IsUnit G'.det := by
    have h5 : G'.det = s ^ 2 * (StandardAlternatingMatrix₂ ℤ g).det := by
      apply mul_left_cancel₀ (pow_ne_zero (g + g) he)
      rw [hs] at h3
      linear_combination -h3
    rw [h5]
    exact (hsu.pow 2).mul huE
  obtain ⟨C0, hC0⟩ := exists_symplectic_basis g
  obtain ⟨W, c, hW, -, -⟩ := hC0 G' 1 (max 2 (∑ i, ∑ j, |(G' i j : ℝ)|)) hGT
    ((Matrix.isUnit_iff_isUnit_det G').2 hGdet) (by simp) (le_max_left _ _) (by
      intro i j
      simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      refine le_trans ?_ (le_max_right _ _)
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, |(G' i j : ℝ)|)
        (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun j => |(G' i j : ℝ)|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ j))
  have hWu : IsUnit W.det := by
    have h5 := congrArg Matrix.det hW
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h5
    have h6 : IsUnit (W.det * G'.det * W.det) := by rw [h5]; exact huE
    exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h6)
  have hWW : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W hWu
  have hWinv : (W⁻¹)ᵀ * StandardAlternatingMatrix₂ ℤ g * W⁻¹ = G' := by
    rw [← hW]
    calc (W⁻¹)ᵀ * (Wᵀ * G' * W) * W⁻¹ = (W * W⁻¹)ᵀ * G' * (W * W⁻¹) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = G' := by rw [hWW, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hBW : (B * W)ᵀ * StandardAlternatingMatrix₂ ℤ g * (B * W) = (d : ℤ) ^ 2 • StandardAlternatingMatrix₂ ℤ g := by
    calc (B * W)ᵀ * StandardAlternatingMatrix₂ ℤ g * (B * W) = Wᵀ * (Bᵀ * StandardAlternatingMatrix₂ ℤ g * B) * W := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hG, Matrix.mul_smul, Matrix.smul_mul, hW]
  have hq : (zq (B * W))ᵀ * StandardAlternatingMatrix₂ ℚ g * zq (B * W) = ((d : ℚ) ^ 2) • StandardAlternatingMatrix₂ ℚ g := by
    rw [← intToRatMatrix_transpose, ← intToRatMatrix_symplecticForm, ← intToRatMatrix_mul₂, ← intToRatMatrix_mul₂, hBW, intToRatMatrix_smul]
    congr 1
  refine ⟨(d : ℚ)⁻¹ • zq (B * W), W⁻¹ * P, ?_, ⟨hd0, B * W, ?_⟩, ?_, ?_⟩
  · show ((d : ℚ)⁻¹ • zq (B * W))ᵀ * StandardAlternatingMatrix₂ ℚ g * ((d : ℚ)⁻¹ • zq (B * W)) = StandardAlternatingMatrix₂ ℚ g
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hq, smul_smul]
    convert one_smul ℚ (StandardAlternatingMatrix₂ ℚ g) using 2
    field_simp
  · rw [smul_smul, mul_inv_cancel₀ hdq, one_smul]
  · rw [Matrix.smul_mul, ← intToRatMatrix_mul₂, ← Matrix.mul_assoc, Matrix.mul_assoc B W, hWW,
      Matrix.mul_one, ← hAP, intToRatMatrix_mul₂, hΓ, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hdq,
      one_smul]
  · have hPG : (W⁻¹ * P)ᵀ * StandardAlternatingMatrix₂ ℤ g * (W⁻¹ * P) = Pᵀ * G' * P := by
      rw [← hWinv]
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    have hPC : Pᵀ * G' * P = C := by
      apply smul_right_injective (Mat ℤ (g + g)) he
      show (d : ℤ) ^ 2 • (Pᵀ * G' * P) = (d : ℤ) ^ 2 • C
      calc (d : ℤ) ^ 2 • (Pᵀ * G' * P) = Pᵀ * (Bᵀ * StandardAlternatingMatrix₂ ℤ g * B) * P := by
            rw [hG, Matrix.mul_smul, Matrix.smul_mul]
        _ = (B * P)ᵀ * StandardAlternatingMatrix₂ ℤ g * (B * P) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (d : ℤ) ^ 2 • C := by rw [← hAP, hA]
    intro i j
    rw [hPG, hPC, hC]
    refine ⟨(Γᵀ * K * Γ) i j, ?_⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

theorem exists_conj_form {γ γ' : Mat ℚ n} (hd : Den d γ) (hd' : Den d γ') {U U' : Mat ℤ n}
    (hU : IsCoprime U'.det d) (h : γ' * zq U' = zq U * γ) {w : Ten ℚ J n} {w' ψ : Ten ℤ J n}
    (hw : ∀ i, (w' i : ℚ) = d ^ Fintype.card J * w i) (hψ : ev w γ = fun i => (ψ i : ℚ)) {u N : ℤ}
    (k : ∀ i, d ^ (2 * Fintype.card J) * N ∣ ev w' U i - u * w' i) :
    ∃ ψ' : Ten ℤ J n, (ev w γ' = fun i => (ψ' i : ℚ)) ∧ ∀ i, N ∣ ev ψ' U' i - u * ψ i := by
  classical
  obtain ⟨hd0, Γ, hΓ⟩ := hd
  obtain ⟨-, Γ', hΓ'⟩ := hd'
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  have hdz : (d : ℤ) ≠ 0 := by exact_mod_cast hd0
  choose R hR using k
  have hw' : (fun i => (w' i : ℚ)) = fun i => (d : ℚ) ^ Fintype.card J * w i := funext hw
  have hwU : ev w (zq U) = fun i => (u : ℚ) * w i +
      ((d : ℚ) ^ Fintype.card J * N) * (R i : ℚ) := by
    funext I
    have h1 := congrFun (cast_ev_int_tensor w' U) I
    try simp only at h1
    rw [hw', ev_const_mul_tensor] at h1
    have h2 : ((ev w' U I : ℤ) : ℚ) - u * (w' I : ℚ) =
        (d : ℚ) ^ (2 * Fintype.card J) * N * (R I : ℚ) := by
      exact_mod_cast hR I
    rw [h1, hw I] at h2
    apply mul_left_cancel₀ (pow_ne_zero (Fintype.card J) hdq)
    linear_combination h2
  have hΦ : (fun I => ((ev w' Γ' I : ℤ) : ℚ)) =
      fun I => (d : ℚ) ^ (2 * Fintype.card J) * ev w γ' I := by
    rw [cast_ev_int_tensor, hw', hΓ', ev_const_mul_tensor, ev_smul_matrix]
    funext I
    ring
  have hkey : ev (ev w γ') (zq U') =
      fun I => (u : ℚ) * (ψ I : ℚ) + N * ((ev R Γ I : ℤ) : ℚ) := by
    rw [ev_mul, h, ← ev_mul, hwU,
      ev_linear_combination_tensor (u : ℚ) ((d : ℚ) ^ Fintype.card J * N) w (fun i => (R i : ℚ)), hψ]
    funext I
    have hc := congrFun (cast_ev_int_tensor R Γ) I
    try simp only at hc
    rw [hc, hΓ, ev_smul_matrix]
    ring
  obtain ⟨S, hS⟩ : ∃ S : Ten ℤ J n, S = fun I => u * ψ I + N * ev R Γ I := ⟨_, rfl⟩
  have hT : ev (ev w' Γ') U' = fun I => (d : ℤ) ^ (2 * Fintype.card J) * S I := by
    funext I
    apply Int.cast_injective (α := ℚ)
    have hc := congrFun (cast_ev_int_tensor (ev w' Γ') U') I
    try simp only at hc
    rw [hc, hΦ, ev_const_mul_tensor, hkey, hS]
    push_cast
    ring
  have hdiv : ∀ I, (d : ℤ) ^ (2 * Fintype.card J) ∣ ev w' Γ' I := by
    intro I
    have h1 : ev (ev (ev w' Γ') U') U'.adjugate = fun I => U'.det ^ Fintype.card J * ev w' Γ' I := by
      rw [ev_mul, Matrix.mul_adjugate, ev_smul_matrix, ev_one]
    have h2 := congrFun h1 I
    rw [hT, ev_const_mul_tensor] at h2
    try simp only at h2
    have h3 : (d : ℤ) ^ (2 * Fintype.card J) ∣ U'.det ^ Fintype.card J * ev w' Γ' I :=
      ⟨ev S U'.adjugate I, h2.symm⟩
    exact (hU.symm.pow (m := 2 * Fintype.card J) (n := Fintype.card J)).dvd_of_dvd_mul_left h3
  choose ψ' hψ' using hdiv
  refine ⟨ψ', ?_, ?_⟩
  · funext I
    have h1 := congrFun hΦ I
    try simp only at h1
    rw [hψ' I] at h1
    push_cast at h1
    exact (mul_left_cancel₀ (pow_ne_zero _ hdq) h1).symm
  · intro I
    have hΦeq : ev w' Γ' = fun I => (d : ℤ) ^ (2 * Fintype.card J) * ψ' I := funext hψ'
    have h1 := congrFun hT I
    rw [hΦeq, ev_const_mul_tensor] at h1
    try simp only at h1
    have h2 := mul_left_cancel₀ (pow_ne_zero (2 * Fintype.card J) hdz) h1
    rw [h2, hS]
    exact ⟨ev R Γ I, by ring⟩

end MumfordTateTateForms
