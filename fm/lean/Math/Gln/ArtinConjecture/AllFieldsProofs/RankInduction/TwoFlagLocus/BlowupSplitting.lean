import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.BlowupPoint
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.B
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

set_option linter.unusedSectionVars false

section Mat
variable {n : ℕ} {R : Type} [CommRing R]

theorem diag_mul_tri {up : Bool} {M N : Mat n R} (hM : M ∈ tri n R up) (hN : N ∈ tri n R up) (a : Fin (n + 1)) :
    (M * N) a a = M a a * N a a := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · intro m _ hm
    rcases lt_or_gt_of_ne hm with h | h
    · cases up
      · rw [hN m a (by simp only [Out, Bool.false_eq_true, if_false]; exact h), mul_zero]
      · rw [hM a m (by simp only [Out, if_true]; exact h), zero_mul]
    · cases up
      · rw [hM a m (by simp only [Out, Bool.false_eq_true, if_false]; exact h), zero_mul]
      · rw [hN m a (by simp only [Out, if_true]; exact h), mul_zero]
  · simp

end Mat

section Shift
variable {R : Type} [CommRing R] {k : ℕ}

theorem val_shift_zero (i : Fin (k + 1)) : (sh (n := k + k + 1) 0 i).val = i.val := by
  rw [FlaggedLoci.sh_val i (by omega)]; omega
theorem val_shift_succ (i : Fin (k + 1)) : (sh (n := k + k + 1) (k + 1) i).val = k + 1 + i.val :=
  FlaggedLoci.sh_val i (by omega)

theorem mul_shiftE_apply (H : Mat (k + k + 1) R) (a : Fin (k + k + 1 + 1)) (l : Fin (k + 1)) :
    (H * shiftE (R := R) k : Mat (k + k + 1) R) a (sh (k + 1) l) = H a (sh 0 l) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (sh 0 l)]
  · rw [shiftE_apply, if_pos (by rw [val_shift_zero, val_shift_succ]; omega), mul_one]
  · intro m _ hm
    rw [shiftE_apply, if_neg, mul_zero]
    intro h
    exact hm (Fin.ext (by rw [val_shift_zero]; rw [val_shift_succ] at h; omega))
  · simp

theorem shiftE_mul_apply (H : Mat (k + k + 1) R) (i : Fin (k + 1)) (c : Fin (k + k + 1 + 1)) :
    (shiftE (R := R) k * H : Mat (k + k + 1) R) (sh 0 i) c = H (sh (k + 1) i) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (sh (k + 1) i)]
  · rw [shiftE_apply, if_pos (by rw [val_shift_zero, val_shift_succ]; omega), one_mul]
  · intro m _ hm
    rw [shiftE_apply, if_neg, zero_mul]
    intro h
    exact hm (Fin.ext (by rw [val_shift_succ]; rw [val_shift_zero] at h; omega))
  · simp

theorem shift_conj_X (H : Mat (k + k + 1) R) (hH : H ∈ tri (k + k + 1) R true) (c : R) (i l : Fin (k + 1)) :
    ((1 - c • shiftE (R := R) k) * H * (1 + c • shiftE k) : Mat (k + k + 1) R) (sh 0 i) (sh (k + 1) l) =
      H (sh 0 i) (sh (k + 1) l) + c * H (sh 0 i) (sh 0 l) - c * H (sh (k + 1) i) (sh (k + 1) l) := by
  have e : (1 - c • shiftE (R := R) k) * H * (1 + c • shiftE k) =
      H + c • (H * shiftE k) - c • (shiftE k * H) - (c * c) • (shiftE k * (H * shiftE k)) := by
    simp only [sub_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    abel
  have z : H (sh (k + 1) i) (sh 0 l) = 0 := hH _ _ (by
    simp only [Out, if_true]; exact Fin.lt_def.2 (by rw [val_shift_zero, val_shift_succ]; omega))
  rw [e]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_shiftE_apply, shiftE_mul_apply, z]
  ring

end Shift

section Hat
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {k : ℕ} {R : Type} [CommRing R]

theorem hat_tri {v : WildPrime D.K} {y : Mat (k + k + 1) R} (hy : y ∈ tri (k + k + 1) R (up v.1)) :
    hat k v y ∈ tri (k + k + 1) R true := by
  unfold hat
  cases h : up v.1
  · rw [h] at hy
    intro a c hac
    simp only [Bool.false_eq_true, if_false, Matrix.transpose_apply]
    exact hy c a (by simpa [Out] using hac)
  · rw [h] at hy
    simpa using hy

theorem sgn_mul_self (v : WildPrime D.K) : (sgn v : R) * sgn v = 1 := by unfold sgn; split_ifs <;> simp

theorem conj_hat {v : WildPrime D.K} (hv : v ∈ DistinguishedWildPrimes D) (μ : R) (y : Mat (k + k + 1) R) :
    hat k v ((1 - μ • frameN k v) * y * (1 + μ • frameN k v)) =
      (1 - (sgn v * μ) • shiftE k) * hat k v y * (1 + (sgn v * μ) • shiftE k) := by
  unfold hat frameN sgn
  cases h : up v.1
  · simp only [hv, if_true, Bool.false_eq_true, if_false, Matrix.transpose_mul, Matrix.transpose_sub,
      Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_transpose, neg_one_mul,
      neg_smul, sub_neg_eq_add, ← sub_eq_add_neg, Matrix.mul_assoc]
  · simp [hv]

theorem across_zero {v : WildPrime D.K} {y : Mat (k + k + 1) R} (hy : y ∈ tri (k + k + 1) R (up v.1))
    (hX : ∀ i l, upperRightBlock₆ k v y i l = 0) {a c : Fin (k + k + 1 + 1)} (h : Across {k} a c) : y a c = 0 := by
  obtain ⟨j, hj, hac⟩ := h
  rw [Set.mem_singleton_iff] at hj
  rw [hj] at hac
  clear hj j
  have X := fun (i l : Fin (k + 1)) => hX i l
  simp only [upperRightBlock₆, Matrix.of_apply, hat] at X
  by_cases ha : a.1 ≤ k
  · have hc : k < c.1 := hac.1 ha
    have ea : sh (n := k + k + 1) 0 (⟨a.1, by omega⟩ : Fin (k + 1)) = a := Fin.ext (by rw [val_shift_zero])
    have ec : sh (n := k + k + 1) (k + 1) (⟨c.1 - k - 1, by omega⟩ : Fin (k + 1)) = c := Fin.ext (by rw [val_shift_succ]; simp only [Fin.val_mk]; omega)
    cases hu : up v.1
    · rw [hu] at hy
      exact hy a c (by simp only [Out, Bool.false_eq_true, if_false]; exact Fin.lt_def.2 (by omega))
    · have := X ⟨a.1, by omega⟩ ⟨c.1 - k - 1, by omega⟩
      rwa [hu, if_pos rfl, ea, ec] at this
  · have hc : ¬ k < c.1 := fun hc => ha (hac.2 hc)
    have ec : sh (n := k + k + 1) 0 (⟨c.1, by omega⟩ : Fin (k + 1)) = c := Fin.ext (by rw [val_shift_zero])
    have ea : sh (n := k + k + 1) (k + 1) (⟨a.1 - k - 1, by omega⟩ : Fin (k + 1)) = a := Fin.ext (by rw [val_shift_succ]; simp only [Fin.val_mk]; omega)
    cases hu : up v.1
    · have := X ⟨c.1, by omega⟩ ⟨a.1 - k - 1, by omega⟩
      simp only [hu, Bool.false_eq_true, if_false, Matrix.transpose_apply, ea, ec] at this
      exact this
    · rw [hu] at hy
      exact hy a c (by simp only [Out, if_true]; exact Fin.lt_def.2 (by omega))

end Hat
end ArtinAllFieldsProofs.TwoFlagLocus.B
