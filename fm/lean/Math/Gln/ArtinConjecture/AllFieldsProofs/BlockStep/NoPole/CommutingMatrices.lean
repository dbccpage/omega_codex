import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NoPoleAtZeros
open Matrix

theorem aeval_mul_of_mul_eq {A : Type} [CommRing A] {h : ℕ} {D V Y : Matrix (Fin h) (Fin h) A} (hV : D * V = V * Y) (P : Polynomial A) :
    Polynomial.aeval D P * V = V * Polynomial.aeval Y P := by
  have pw : ∀ n : ℕ, D ^ n * V = V * Y ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, hV, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, pw, mul_smul_comm]

theorem lemma3 {A : Type} [CommRing A] [IsLocalRing A] {h : ℕ} {ι : Type} [Fintype ι] (ε M Z' : Matrix (Fin h) (Fin h) A)
    (H X a b : ι → Matrix (Fin h) (Fin h) A) (hε : ε = ∑ i, H i * X i) (idem : ε * ε = ε)
    (cM : ∀ i, Commute (H i) M) (cZ : ∀ i, Commute (H i) Z') (cX : ∀ i i', Commute (H i) (X i'))
    (mirror : ∀ i i', (Z' * X i + M * a i) * X i' * M = M * X i * b i')
    (inv : ∃ N : Matrix (Fin h) (Fin h) A, N * (ε * Z' * ε) = ε ∧ ε * Z' * ε * N = ε)
    (hyp : ∃ C N₁ : Matrix (Fin h) (Fin h) A, (∀ r s, N₁ r s ∈ IsLocalRing.maximalIdeal A) ∧ ε * M = ε * M * ε * C + ε * N₁) :
    ε * M * ε ∣ ε * M := by
  classical
  have idem' : ∀ Y : Matrix (Fin h) (Fin h) A, ε * (ε * Y) = ε * Y := fun Y => by rw [← mul_assoc, idem]
  set G : Matrix (Fin h) (Fin h) A := ∑ i, H i * a i with hG
  set B : Matrix (Fin h) (Fin h) A := ∑ i', b i' * H i' with hB
  have hεM : ε * M = ∑ i', X i' * M * H i' := by
    rw [hε, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ => ?_
    calc H i' * X i' * M = X i' * H i' * M := by rw [(cX i' i').eq]
      _ = X i' * (H i' * M) := mul_assoc _ _ _
      _ = X i' * (M * H i') := by rw [(cM i').eq]
      _ = X i' * M * H i' := (mul_assoc _ _ _).symm
  have hsum : ∑ i, H i * (Z' * X i + M * a i) = Z' * ε + M * G := by
    rw [hε, hG, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, ← mul_assoc, ← mul_assoc, (cZ i).eq, (cM i).eq, mul_assoc, mul_assoc]
  have term : ∀ i i', H i * (Z' * X i + M * a i) * (X i' * M * H i') = M * (H i * X i) * (b i' * H i') := by
    intro i i'
    calc H i * (Z' * X i + M * a i) * (X i' * M * H i') = H i * ((Z' * X i + M * a i) * X i' * M) * H i' := by
          simp only [mul_assoc]
      _ = H i * (M * X i * b i') * H i' := by rw [mirror]
      _ = (H i * M) * X i * b i' * H i' := by simp only [mul_assoc]
      _ = (M * H i) * X i * b i' * H i' := by rw [(cM i).eq]
      _ = M * (H i * X i) * (b i' * H i') := by simp only [mul_assoc]
  have key : (Z' * ε + M * G) * (ε * M) = M * ε * B := by
    rw [← hsum, hεM]
    conv_rhs => rw [hε, hB]
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => term i' i
  set W : Matrix (Fin h) (Fin h) A := ε * (Z' * ε + M * G) * ε with hW
  set D' : Matrix (Fin h) (Fin h) A := ε * Z' * ε with hD'
  have hWεM : W * (ε * M) = ε * M * ε * B := by
    rw [hW, mul_assoc, idem', mul_assoc, key]; simp only [mul_assoc]
  have hWsplit : W = D' + ε * M * (G * ε) := by
    rw [hW, hD']; simp only [mul_add, add_mul, mul_assoc, idem, idem']
  obtain ⟨N, hN1, hN2⟩ := inv
  set N' : Matrix (Fin h) (Fin h) A := ε * N * ε with hN'
  have hεN' : ε * N' = N' := by rw [hN', ← mul_assoc, ← mul_assoc, idem]
  have hD'N' : D' * N' = ε := by
    calc D' * N' = (D' * N) * ε := by rw [hN', hD']; simp only [mul_assoc, idem, idem']
      _ = ε := by rw [hN2, idem]
  have hεD' : ε * D' = D' := by rw [hD', ← mul_assoc, ← mul_assoc, idem]
  set Y₀ : Matrix (Fin h) (Fin h) A := ε * B - G * ε * M with hY₀
  have hD'I : D' * (ε * M) = ε * M * Y₀ := by
    have e1 : D' * (ε * M) = W * (ε * M) - ε * M * (G * ε) * (ε * M) := by rw [hWsplit, add_mul, add_sub_cancel_right]
    rw [e1, hWεM, hY₀, mul_sub]
    congr 1
    · simp only [mul_assoc]
    · simp only [mul_assoc, idem']
  set D'' : Matrix (Fin h) (Fin h) A := D' + (1 - ε) with hD''
  set N'' : Matrix (Fin h) (Fin h) A := N' + (1 - ε) with hN''
  have hD'ε : D' * ε = D' := by rw [hD', mul_assoc, idem]
  have hD''N'' : D'' * N'' = 1 := by
    have h1 : D' * (1 - ε) = 0 := by rw [mul_sub, mul_one, hD'ε, sub_self]
    have h2 : (1 - ε) * N' = 0 := by rw [sub_mul, one_mul, hεN', sub_self]
    have h3 : (1 - ε) * (1 - ε) = 1 - ε := by rw [sub_mul, one_mul, mul_sub, mul_one, idem, sub_self, sub_zero]
    rw [hD'', hN'', add_mul, mul_add, mul_add, hD'N', h1, h2, h3]; abel
  have hD''I : D'' * (ε * M) = ε * M * Y₀ := by
    rw [hD'', add_mul, hD'I, sub_mul, one_mul, idem', sub_self, add_zero]
  have hdetU : IsUnit D''.det := by
    have : D''.det * N''.det = 1 := by rw [← det_mul, hD''N'', det_one]
    exact ⟨⟨D''.det, N''.det, this, by rw [mul_comm]; exact this⟩, rfl⟩
  have hc0 : IsUnit (D''.charpoly.coeff 0) := by
    rw [det_eq_sign_charpoly_coeff] at hdetU
    exact isUnit_of_mul_isUnit_right hdetU
  obtain ⟨u, hu⟩ := hc0
  have hCH : D'' * Polynomial.aeval D'' D''.charpoly.divX + (u : A) • (1 : Matrix (Fin h) (Fin h) A) = 0 := by
    have := aeval_self_charpoly D''
    rw [← Polynomial.X_mul_divX_add D''.charpoly, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, ← hu,
      Algebra.algebraMap_eq_smul_one] at this
    exact this
  have hN''poly : N'' = -((↑u⁻¹ : A) • Polynomial.aeval D'' D''.charpoly.divX) := by
    have hN'ε : N' * ε = N' := by rw [hN', mul_assoc, idem]
    have hN'D' : N' * D' = ε := by
      calc N' * D' = ε * (N * D') := by rw [hN', hD']; simp only [mul_assoc, idem, idem']
        _ = ε := by rw [hN1, idem]
    have hN''D'' : N'' * D'' = 1 := by
      have h1 : N' * (1 - ε) = 0 := by rw [mul_sub, mul_one, hN'ε, sub_self]
      have h2 : (1 - ε) * D' = 0 := by rw [sub_mul, one_mul, hεD', sub_self]
      have h3 : (1 - ε) * (1 - ε) = 1 - ε := by rw [sub_mul, one_mul, mul_sub, mul_one, idem, sub_self, sub_zero]
      rw [hD'', hN'', add_mul, mul_add, mul_add, hN'D', h1, h2, h3]; abel
    have e2 := congrArg (fun Q => N'' * Q) hCH
    simp only [mul_add, ← mul_assoc, hN''D'', one_mul, mul_smul_comm, mul_one, mul_zero] at e2
    have e3 : (u : A) • N'' = -Polynomial.aeval D'' D''.charpoly.divX := eq_neg_of_add_eq_zero_right e2
    calc N'' = (↑u⁻¹ : A) • ((u : A) • N'') := by rw [smul_smul, Units.inv_mul, one_smul]
      _ = _ := by rw [e3, smul_neg]
  obtain ⟨Y₁, hY₁⟩ : ∃ Y₁, N' * (ε * M) = ε * M * Y₁ := by
    refine ⟨-((↑u⁻¹ : A) • Polynomial.aeval Y₀ D''.charpoly.divX), ?_⟩
    have e4 : N'' * (ε * M) = ε * M * -((↑u⁻¹ : A) • Polynomial.aeval Y₀ D''.charpoly.divX) := by
      rw [hN''poly, neg_mul, smul_mul_assoc, aeval_mul_of_mul_eq hD''I, mul_neg, mul_smul_comm]
    have e5 : N' * (ε * M) = ε * (N'' * (ε * M)) := by
      rw [hN'', ← mul_assoc ε, mul_add, hεN', mul_sub, mul_one, idem, sub_self, add_zero]
    rw [e5, e4, ← mul_assoc, ← mul_assoc, idem]
  have hWN' : W * N' = ε + ε * M * (G * ε * N') := by
    rw [hWsplit, add_mul, hD'N']; simp only [mul_assoc]
  obtain ⟨C, N₁, hN₁, hC⟩ := hyp
  have one : -(ε * M * (G * ε * N') * (ε * M)) = ε * M - ε * M * ε * B * Y₁ := by
    have e6 : W * N' * (ε * M) = ε * M * ε * B * Y₁ := by rw [mul_assoc, hY₁, ← mul_assoc, hWεM]
    rw [hWN', add_mul, idem'] at e6
    rw [← e6]; abel
  set Q₁ : Matrix (Fin h) (Fin h) A := -(G * ε * N' * ε * N₁) with hQ₁
  set K : Matrix (Fin h) (Fin h) A := ε * M * (G * ε * N') with hK
  have e7 : ε * M - ε * M * ε * B * Y₁ = (ε * M - ε * M * ε * B * Y₁) * (ε * C) - K * (ε * N₁) := by
    rw [← one]
    calc -(K * (ε * M)) = -(K * (ε * M * ε * C + ε * N₁)) := by rw [← hC]
      _ = -(K * (ε * M)) * (ε * C) - K * (ε * N₁) := by
        rw [mul_add, neg_add, sub_eq_add_neg, neg_mul]; congr 2; simp only [mul_assoc]
  have two : ε * M = ε * M * ε * (B * Y₁ + C - B * Y₁ * ε * C) + ε * M * Q₁ := by
    calc ε * M = ε * M * ε * B * Y₁ + ((ε * M - ε * M * ε * B * Y₁) * (ε * C) - K * (ε * N₁)) := by rw [← e7]; abel
      _ = _ := by rw [hK, hQ₁]; simp only [mul_add, mul_sub, sub_mul, mul_neg, mul_assoc]; abel
  have hQm : ∀ r s, Q₁ r s ∈ IsLocalRing.maximalIdeal A := by
    intro r s
    rw [hQ₁, neg_apply, Ideal.neg_mem_iff, mul_apply]
    exact Ideal.sum_mem _ fun t _ => Ideal.mul_mem_left _ _ (hN₁ t s)
  have hunit : IsUnit (1 - Q₁).det := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [RingHom.map_det]
    have : (IsLocalRing.residue A).mapMatrix (1 - Q₁) = 1 := by
      rw [map_sub, map_one]
      have hz : (IsLocalRing.residue A).mapMatrix Q₁ = 0 := by
        ext r s
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply, IsLocalRing.residue_eq_zero_iff]
        exact hQm r s
      rw [hz, sub_zero]
    rw [this, det_one]; exact one_ne_zero
  refine ⟨(B * Y₁ + C - B * Y₁ * ε * C) * (1 - Q₁)⁻¹, ?_⟩
  have e9 : ε * M * (1 - Q₁) = ε * M * ε * (B * Y₁ + C - B * Y₁ * ε * C) := by
    rw [mul_sub, mul_one]; exact sub_eq_of_eq_add two
  calc ε * M = ε * M * (1 - Q₁) * (1 - Q₁)⁻¹ := by rw [mul_assoc, mul_nonsing_inv _ hunit, mul_one]
    _ = _ := by rw [e9, mul_assoc]

end ArtinAllFieldsProofs.NoPoleAtZeros
