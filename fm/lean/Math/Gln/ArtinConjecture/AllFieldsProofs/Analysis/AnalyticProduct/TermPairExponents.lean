import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.TermPairMinors
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DistributionProduct.WeightPolyExponents
open Matrix ArtinAllFields.EF.Op ArtinAllFieldsProofs.DistributionProduct.ReferenceLeadingMinors

theorem sum_castSucc_sub_succ_telescope {m : ℕ} (G : Fin (m + 1) → ℤ) : ∑ i : Fin m, (G i.castSucc - G i.succ) = G 0 - G (Fin.last m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have := ih (fun i => G i.castSucc)
    simp only [Fin.succ_castSucc] at this ⊢
    rw [this, Fin.castSucc_zero, Fin.succ_last]
    ring

theorem eP_cast_eq_av_sub_av_succ {n : ℕ} (V : Fin n → ℤ) (anti : StrictAnti V) (k : ℤ) (j : Fin n) (h : (j : ℕ) + 1 < n) :
    (eP V k j : ℤ) = av V j - av V ⟨j + 1, h⟩ := by
  unfold eP
  rw [dif_pos h, Int.toNat_of_nonneg]
  unfold av
  have := anti (show j < ⟨j + 1, h⟩ from Fin.lt_def.2 (by simp))
  push_cast
  omega

theorem eP_cast_last_eq_add_av_sub {n : ℕ} (V : Fin n → ℤ) (k : ℤ) (j : Fin n) (h : (j : ℕ) + 1 = n) (hk : 1 ≤ k + V j) :
    (eP V k j : ℤ) = k + av V j - n := by
  unfold eP
  rw [dif_neg (by omega), Int.toNat_of_nonneg]
  unfold av
  omega

theorem sum_rigidExponent {m : ℕ} (V : Fin (m + 1) → ℤ) (anti : StrictAnti V) (k : ℤ) (hk : 1 ≤ k + V (Fin.last m)) :
    ∑ j, (eP V k j : ℤ) = k + V 0 - (m + 1) := by
  rw [Fin.sum_univ_castSucc]
  have e1 : ∀ i : Fin m, (eP V k i.castSucc : ℤ) = av V i.castSucc - av V i.succ := fun i =>
    eP_cast_eq_av_sub_av_succ V anti k _ (by simp)
  simp only [e1]
  rw [sum_castSucc_sub_succ_telescope, eP_cast_last_eq_add_av_sub V k _ (by simp) hk]
  unfold av
  simp
  ring

theorem shiftedWeight_append_castAdd {N M : ℕ} (w : Fin N → ℤ) (w' : Fin M → ℤ) (i : Fin N) :
    av (Fin.append w w') (Fin.castAdd M i) = av w i := by
  unfold av; rw [Fin.append_left]; rfl

theorem shiftedWeight_append_natAdd {N M : ℕ} (w : Fin N → ℤ) (w' : Fin M → ℤ) (i : Fin M) :
    av (Fin.append w w') (Fin.natAdd N i) = av w' i + N := by
  unfold av; rw [Fin.append_right]; simp; ring

theorem eP_append_natAdd {N M : ℕ} (w : Fin N → ℤ) (w' : Fin M → ℤ) (k : ℤ) (i : Fin M) :
    eP (Fin.append w w') k (Fin.natAdd N i) = eP w' k i := by
  unfold eP
  by_cases h : (i : ℕ) + 1 < M
  · have h2 : ((Fin.natAdd N i : Fin (N + M)) : ℕ) + 1 < N + M := by simp; omega
    rw [dif_pos h2, dif_pos h]
    have e : (⟨(Fin.natAdd N i : ℕ) + 1, h2⟩ : Fin (N + M)) = Fin.natAdd N ⟨i + 1, h⟩ := Fin.ext (by simp; omega)
    rw [e, shiftedWeight_append_natAdd, shiftedWeight_append_natAdd]
    congr 1
    ring
  · have h2 : ¬ ((Fin.natAdd N i : Fin (N + M)) : ℕ) + 1 < N + M := by simp; omega
    rw [dif_neg h2, dif_neg h, shiftedWeight_append_natAdd]
    congr 1
    push_cast
    ring

theorem eP_append_castAdd {N M : ℕ} (w : Fin N → ℤ) (w' : Fin M → ℤ) (k : ℤ) (i : Fin N) (h : (i : ℕ) + 1 < N) :
    eP (Fin.append w w') k (Fin.castAdd M i) = eP w k i := by
  unfold eP
  have h2 : ((Fin.castAdd M i : Fin (N + M)) : ℕ) + 1 < N + M := by simp; omega
  rw [dif_pos h2, dif_pos h]
  have e : (⟨(Fin.castAdd M i : ℕ) + 1, h2⟩ : Fin (N + M)) = Fin.castAdd M ⟨i + 1, h⟩ := Fin.ext (by simp)
  rw [e, shiftedWeight_append_castAdd, shiftedWeight_append_castAdd]

theorem anti_left {N M : ℕ} {w : Fin N → ℤ} {w' : Fin M → ℤ} (anti : StrictAnti (Fin.append w w')) : StrictAnti w :=
  fun i j h => by simpa using anti (show Fin.castAdd M i < Fin.castAdd M j from h)

theorem anti_right {N M : ℕ} {w : Fin N → ℤ} {w' : Fin M → ℤ} (anti : StrictAnti (Fin.append w w')) : StrictAnti w' :=
  fun i j h => by simpa using anti (show Fin.natAdd N i < Fin.natAdd N j from Fin.lt_def.2 (by simp; exact h))

theorem rigid {R : Type} [CommRing R] {N M : ℕ} [NeZero N] [NeZero M] {w : Fin N → ℤ} {w' : Fin M → ℤ}
    (anti : StrictAnti (Fin.append w w')) (k : ℤ) (hk : ∀ i, 1 ≤ k + Fin.append w w' i)
    (A : Matrix (Fin N) (Fin N) R) (B : Matrix (Fin M) (Fin M) R) :
    (∏ j, tl j (tri (A, B) 0) ^ eP (Fin.append w w') k j) * A.det ^ M =
      (∏ j, tl j A ^ eP w k j) * ∏ j, tl j B ^ eP w' k j := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by have := NeZero.pos M; omega⟩
  have aw' := anti_right anti
  rw [Fin.prod_univ_add]
  simp only [leadingMinor_blockDiagonal_castAdd, leadingMinor_blockDiagonal_natAdd, eP_append_natAdd, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (f := fun j => tl j A ^ eP w k j)]
  have e2 : ∀ i : Fin N', eP (Fin.append w w') k (Fin.castAdd (M' + 1) i.castSucc) = eP w k i.castSucc :=
    fun i => eP_append_castAdd _ _ _ _ (by simp)
  simp only [e2, leadingMinor_last_eq_det A (Fin.last N') (by simp)]
  have hkw : 1 ≤ k + w (Fin.last N') := by simpa using hk (Fin.castAdd (M' + 1) (Fin.last N'))
  have hkw' : 1 ≤ k + w' (Fin.last M') := by have := hk (Fin.natAdd (N' + 1) (Fin.last M')); rwa [Fin.append_right] at this
  have h2 : ((Fin.castAdd (M' + 1) (Fin.last N') : Fin (N' + 1 + (M' + 1))) : ℕ) + 1 < N' + 1 + (M' + 1) := by simp
  have eV := eP_cast_eq_av_sub_av_succ (Fin.append w w') anti k _ h2
  have e : (⟨(Fin.castAdd (M' + 1) (Fin.last N') : ℕ) + 1, h2⟩ : Fin (N' + 1 + (M' + 1))) = Fin.natAdd (N' + 1) 0 :=
    Fin.ext (by simp)
  rw [e, shiftedWeight_append_castAdd, shiftedWeight_append_natAdd] at eV
  have hx : eP w k (Fin.last N') = eP (Fin.append w w') k (Fin.castAdd (M' + 1) (Fin.last N')) +
      ∑ i, eP w' k i + (M' + 1) := by
    zify
    rw [eP_cast_last_eq_add_av_sub w k _ (by simp) hkw, eV, sum_rigidExponent w' aw' k hkw']
    unfold av
    simp
    ring
  rw [hx, pow_add, pow_add]
  ring

theorem eR_cast_eq_av_rev_sub_av_rev {n : ℕ} (V : Fin n → ℤ) (anti : StrictAnti V) (k : ℤ) (j : Fin n) (h : (j : ℕ) + 1 < n) :
    (eR V k j : ℤ) = av V (Fin.rev ⟨j + 1, h⟩) - av V j.rev := by
  unfold eR
  rw [dif_pos h, Int.toNat_of_nonneg]
  unfold av
  have := anti (show Fin.rev ⟨j + 1, h⟩ < j.rev from Fin.lt_def.2 (by simp [Fin.val_rev]; omega))
  simp only [Fin.val_rev]
  omega

theorem eR_cast_last_eq_neg_sub_av_rev {n : ℕ} (V : Fin n → ℤ) (k : ℤ) (j : Fin n) (h : (j : ℕ) + 1 = n) (hm : k + av V j.rev ≤ 0) :
    (eR V k j : ℤ) = -k - av V j.rev := by
  unfold eR
  rw [dif_neg (by omega), Int.toNat_of_nonneg (by omega)]

theorem sum_movingExponent {m : ℕ} (V : Fin (m + 1) → ℤ) (anti : StrictAnti V) (k : ℤ) (hm : k + V 0 ≤ 0) :
    ∑ j, (eR V k j : ℤ) = -k - V (Fin.last m) - m := by
  rw [Fin.sum_univ_castSucc]
  have e1 : ∀ i : Fin m, (eR V k i.castSucc : ℤ) =
      (fun j => -av V (Fin.rev j)) i.castSucc - (fun j => -av V (Fin.rev j)) i.succ := fun i => by
    rw [eR_cast_eq_av_rev_sub_av_rev V anti k _ (by simp)]
    simp only
    have e : (⟨(i.castSucc : ℕ) + 1, by simp⟩ : Fin (m + 1)) = i.succ := Fin.ext (by simp)
    rw [e]
    ring
  simp only [e1]
  have hl : (Fin.last m).rev = 0 := Fin.ext (by simp)
  have h0 : (0 : Fin (m + 1)).rev = Fin.last m := Fin.ext (by simp)
  have t := sum_castSucc_sub_succ_telescope (fun j => -av V (Fin.rev j))
  rw [t, eR_cast_last_eq_neg_sub_av_rev V k _ (by simp) (by rw [hl]; unfold av; simpa using hm)]
  simp only [hl, h0]
  unfold av
  simp
  ring

theorem rev_cast_left {N M : ℕ} (i : Fin M) :
    Fin.rev ((finCongr (Nat.add_comm N M)).symm (Fin.castAdd N i)) = Fin.natAdd N i.rev :=
  Fin.ext (by simp [Fin.val_rev]; omega)

theorem rev_cast_right {N M : ℕ} (i : Fin N) :
    Fin.rev ((finCongr (Nat.add_comm N M)).symm (Fin.natAdd M i)) = Fin.castAdd M i.rev :=
  Fin.ext (by simp [Fin.val_rev]; omega)

theorem eR_append_castAdd {N M : ℕ} (w : Fin N → ℤ) (w' : Fin M → ℤ) (k : ℤ) (i : Fin M) (h : (i : ℕ) + 1 < M) :
    eR (Fin.append w w') k ((finCongr (Nat.add_comm N M)).symm (Fin.castAdd N i)) = eR w' k i := by
  unfold eR
  have h2 : (((finCongr (Nat.add_comm N M)).symm (Fin.castAdd N i) : Fin (N + M)) : ℕ) + 1 < N + M := by simp; omega
  rw [dif_pos h2, dif_pos h, rev_cast_left]
  have e : Fin.rev (⟨((finCongr (Nat.add_comm N M)).symm (Fin.castAdd N i) : ℕ) + 1, h2⟩ : Fin (N + M)) =
      Fin.natAdd N (Fin.rev ⟨i + 1, h⟩) := Fin.ext (by simp [Fin.val_rev]; omega)
  rw [e, shiftedWeight_append_natAdd, shiftedWeight_append_natAdd]
  congr 1
  ring

theorem eR_append_natAdd {N M : ℕ} (w : Fin N → ℤ) (w' : Fin M → ℤ) (k : ℤ) (i : Fin N) :
    eR (Fin.append w w') k ((finCongr (Nat.add_comm N M)).symm (Fin.natAdd M i)) = eR w k i := by
  unfold eR
  by_cases h : (i : ℕ) + 1 < N
  · have h2 : (((finCongr (Nat.add_comm N M)).symm (Fin.natAdd M i) : Fin (N + M)) : ℕ) + 1 < N + M := by simp; omega
    rw [dif_pos h2, dif_pos h, rev_cast_right]
    have e : Fin.rev (⟨((finCongr (Nat.add_comm N M)).symm (Fin.natAdd M i) : ℕ) + 1, h2⟩ : Fin (N + M)) =
        Fin.castAdd M (Fin.rev ⟨i + 1, h⟩) := Fin.ext (by simp [Fin.val_rev]; omega)
    rw [e, shiftedWeight_append_castAdd, shiftedWeight_append_castAdd]
  · have h2 : ¬ (((finCongr (Nat.add_comm N M)).symm (Fin.natAdd M i) : Fin (N + M)) : ℕ) + 1 < N + M := by simp; omega
    rw [dif_neg h2, dif_neg h, rev_cast_right, shiftedWeight_append_castAdd]

theorem det_rev {R : Type} [CommRing R] {n : ℕ} (X : Matrix (Fin n) (Fin n) R) : (X.submatrix Fin.rev Fin.rev).det = X.det :=
  det_submatrix_equiv_self Fin.revPerm X

theorem moving {R : Type} [CommRing R] {N M : ℕ} [NeZero N] [NeZero M] {w : Fin N → ℤ} {w' : Fin M → ℤ}
    (anti : StrictAnti (Fin.append w w')) (k : ℤ) (hm : k + w 0 ≤ 0)
    (A : Matrix (Fin N) (Fin N) R) (B : Matrix (Fin M) (Fin M) R) :
    (∏ j, tl j ((tri (A, B) 0).submatrix Fin.rev Fin.rev) ^ eR (Fin.append w w') k j) * B.det ^ N =
      (∏ j, tl j (A.submatrix Fin.rev Fin.rev) ^ eR w k j) * ∏ j, tl j (B.submatrix Fin.rev Fin.rev) ^ eR w' k j := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by have := NeZero.pos M; omega⟩
  have aw := anti_left anti
  have aw' := anti_right anti
  rw [tri_rev]
  simp only [leadingMinor_submatrix_finCongr]
  rw [Fintype.prod_equiv (finCongr (Nat.add_comm (N' + 1) (M' + 1))) _
    (fun j' => tl j' (tri ((B.submatrix Fin.rev Fin.rev), (A.submatrix Fin.rev Fin.rev)) 0) ^
      eR (Fin.append w w') k ((finCongr (Nat.add_comm (N' + 1) (M' + 1))).symm j')) (fun j => by simp)]
  rw [Fin.prod_univ_add]
  simp only [leadingMinor_blockDiagonal_castAdd, leadingMinor_blockDiagonal_natAdd, eR_append_natAdd, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, det_rev]
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (f := fun j => tl j (B.submatrix Fin.rev Fin.rev) ^ eR w' k j)]
  have e2 : ∀ i : Fin M', eR (Fin.append w w') k ((finCongr (Nat.add_comm (N' + 1) (M' + 1))).symm
      (Fin.castAdd (N' + 1) i.castSucc)) = eR w' k i.castSucc := fun i => eR_append_castAdd _ _ _ _ (by simp)
  simp only [e2, leadingMinor_last_eq_det (B.submatrix Fin.rev Fin.rev) (Fin.last M') (by simp), det_rev]
  have hw'0 : w' 0 < w 0 := by
    have := anti (show Fin.castAdd (M' + 1) (0 : Fin (N' + 1)) < Fin.natAdd (N' + 1) (0 : Fin (M' + 1)) from
      Fin.lt_def.2 (by simp))
    simpa using this
  have hl : ∀ m : ℕ, (Fin.last m).rev = 0 := fun m => Fin.ext (by simp)
  have h2 : (((finCongr (Nat.add_comm (N' + 1) (M' + 1))).symm (Fin.castAdd (N' + 1) (Fin.last M')) :
      Fin (N' + 1 + (M' + 1))) : ℕ) + 1 < N' + 1 + (M' + 1) := by simp
  have eV := eR_cast_eq_av_rev_sub_av_rev (Fin.append w w') anti k _ h2
  have e : Fin.rev (⟨(((finCongr (Nat.add_comm (N' + 1) (M' + 1))).symm (Fin.castAdd (N' + 1) (Fin.last M')) :
      Fin (N' + 1 + (M' + 1))) : ℕ) + 1, h2⟩ : Fin (N' + 1 + (M' + 1))) = Fin.castAdd (M' + 1) (Fin.last N') :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  rw [e, rev_cast_left, hl, shiftedWeight_append_castAdd, shiftedWeight_append_natAdd] at eV
  have hx : eR w' k (Fin.last M') = eR (Fin.append w w') k ((finCongr (Nat.add_comm (N' + 1) (M' + 1))).symm
      (Fin.castAdd (N' + 1) (Fin.last M'))) + ∑ i, eR w k i + (N' + 1) := by
    zify
    rw [eR_cast_last_eq_neg_sub_av_rev w' k _ (by simp) (by rw [hl]; unfold av; simp; omega), eV, sum_movingExponent w aw k hm, hl]
    unfold av
    simp
    ring
  rw [hx, pow_add, pow_add]
  ring

end ArtinAllFieldsProofs.DistributionProduct.WeightPolyExponents
