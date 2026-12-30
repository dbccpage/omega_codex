import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.IdempotentComplexes.ShiftedComplex
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IdempotentComplexCone
open ArtinGalois.Fam

section level
variable {R : Type} [CommRing R] {rankAtPoint rkZ : ℕ → ℕ}
  (dY : ∀ i, Matrix (Fin (rankAtPoint (i + 1))) (Fin (rankAtPoint i)) R) (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) R)
  (G : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R) (E : ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) R)

set_option maxHeartbeats 800000 in
theorem level (hdY : ∀ i, dY (i + 1) * dY i = 0) (hdZ : ∀ i, dZ (i + 1) * dZ i = 0) (hG : IsCM dY dZ G)
    (hE : IsCM dZ dZ E) (hEE : ∀ i, E i * E i = E i) (hEG : ∀ i, E i * G i = G i) (m0 : ℕ)
    (hb : ∀ i, m0 < i → rankAtPoint i = 0 ∧ rkZ i = 0)
    (inj0 : ∀ y, dY 0 *ᵥ y = 0 → G 0 *ᵥ y = 0 → y = 0)
    (inj : ∀ n y v, dY (n + 1) *ᵥ y = 0 → G (n + 1) *ᵥ y = dZ n *ᵥ v → ∃ y1, dY n *ᵥ y1 = y)
    (surj0 : ∀ z, dZ 0 *ᵥ z = 0 → E 0 *ᵥ z = z → ∃ y, dY 0 *ᵥ y = 0 ∧ G 0 *ᵥ y = z)
    (surj : ∀ n z, dZ (n + 1) *ᵥ z = 0 → E (n + 1) *ᵥ z = z →
      ∃ y v, dY (n + 1) *ᵥ y = 0 ∧ z - G (n + 1) *ᵥ y = dZ n *ᵥ v) :
    ∃ Gb : ∀ i, Matrix (Fin (rankAtPoint i)) (Fin (rkZ i)) R, IsCM dZ dY Gb ∧
      MatrixFamiliesHomotopic dY dY (fun _ => 1) (fun i => Gb i * G i) ∧ MatrixFamiliesHomotopic dZ dZ (fun i => G i * Gb i) E := by
  have hdd : ∀ n, cd dY dZ G (n + 1) * cd dY dZ G n = 0 := fun n => by
    simp only [cd]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj]
    refine ⟨by simp [hdY], by simp, ?_, by simp [shiftedDifferential_mul_shiftedDifferential dZ hdZ]⟩
    rw [Matrix.neg_mul, ← dm_succ_mul_Gm dY dZ G hG, add_neg_cancel]
  have hdP : ∀ n, cd dY dZ G n * shiftedBlockMatrix (rankAtPoint := rankAtPoint) E n = shiftedBlockMatrix (rankAtPoint := rankAtPoint) E (n + 1) * cd dY dZ G n := fun n => by
    simp only [cd, shiftedBlockMatrix, Matrix.fromBlocks_multiply]
    simp [Em_Gm G E hEG, dm_mul_Em dZ E hE]
  have hPP : ∀ n, shiftedBlockMatrix (rankAtPoint := rankAtPoint) E n * shiftedBlockMatrix E n = shiftedBlockMatrix E n := fun n => by
    simp only [shiftedBlockMatrix, Matrix.fromBlocks_multiply]
    simp [Em_Em E hEE]
  have hb' : ∀ n, m0 + 1 < n → IsEmpty (Fin (rankAtPoint n) ⊕ Fin (rkm rkZ n)) := fun n hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := (hb (k + 1) (by omega)).1
    have h2 := (hb k (by omega)).2
    refine ⟨fun x => ?_⟩
    cases x with
    | inl a => exact (Fin.cast h1 a).elim0
    | inr a => exact (Fin.cast h2 (a : Fin (rkZ k))).elim0
  have hac0 : ∀ x, cd dY dZ G 0 *ᵥ x = 0 → shiftedBlockMatrix (rankAtPoint := rankAtPoint) E 0 *ᵥ x = x → x = 0 := fun x h1 _ => by
    simp only [cd, Matrix.fromBlocks_mulVec] at h1
    have hY : dY 0 *ᵥ (x ∘ Sum.inl) = 0 := by
      have := congrArg (fun u => u ∘ Sum.inl) h1
      simpa using this
    have hGY : G 0 *ᵥ (x ∘ Sum.inl) = 0 := by
      have := congrArg (fun u => u ∘ Sum.inr) h1
      have e : dm dZ 0 = 0 := rfl
      simpa [e, ShiftedChainMap] using this
    have h0 := inj0 _ hY hGY
    refine sum_ext _ _ (fun i => congrFun h0 i) (fun j => (j : Fin 0).elim0)
  have hac : ∀ n x, cd dY dZ G (n + 1) *ᵥ x = 0 → shiftedBlockMatrix (rankAtPoint := rankAtPoint) E (n + 1) *ᵥ x = x → ∃ y, cd dY dZ G n *ᵥ y = x := by
    intro n x h1 h2
    simp only [cd, shiftedBlockMatrix, Matrix.fromBlocks_mulVec] at h1 h2
    have hY : dY (n + 1) *ᵥ (x ∘ Sum.inl) = 0 := by
      have := congrArg (fun u => u ∘ Sum.inl) h1
      simpa using this
    have hGZ : G (n + 1) *ᵥ (x ∘ Sum.inl) = dZ n *ᵥ (x ∘ Sum.inr) := by
      have := congrArg (fun u => u ∘ Sum.inr) h1
      have e := sub_eq_zero.mp (by simpa [Matrix.neg_mulVec, ← sub_eq_add_neg] using this)
      exact e
    have hEz : E n *ᵥ (x ∘ Sum.inr) = x ∘ Sum.inr := by
      have := congrArg (fun u => u ∘ Sum.inr) h2
      simpa [ShiftedEndomorphism] using this
    obtain ⟨y1, hy1⟩ := inj n _ _ hY hGZ
    set z := x ∘ Sum.inr with hz
    set w : Fin (rkZ n) → R := G n *ᵥ y1 - z with hw
    have hdw : dZ n *ᵥ w = 0 := by
      rw [hw, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hG n, ← Matrix.mulVec_mulVec, hy1, hGZ, sub_self]
    have hEGv : ∀ v, E n *ᵥ (G n *ᵥ v) = G n *ᵥ v := fun v => by rw [Matrix.mulVec_mulVec, hEG]
    have hEw : E n *ᵥ w = w := by
      rw [hw, Matrix.mulVec_sub, hEGv, hEz]
    cases n with
    | zero =>
      obtain ⟨y2, hy2, hGy2⟩ := surj0 w hdw hEw
      refine ⟨Sum.elim (y1 - y2) (fun _ => 0), ?_⟩
      simp only [cd, Matrix.fromBlocks_mulVec]
      refine sum_ext _ _ (fun i => ?_) (fun j => ?_)
      · simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr]
        rw [Matrix.mulVec_sub, hy1, hy2, sub_zero]
        simp
      · simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr]
        have e1 : ShiftedChainMap G 0 *ᵥ (y1 - y2) = z := by
          show G 0 *ᵥ (y1 - y2) = z
          rw [Matrix.mulVec_sub, hGy2, hw]; abel
        have e2 : (-dm dZ 0) *ᵥ (fun _ : Fin (rkm rkZ 0) => (0 : R)) = 0 := Matrix.mulVec_zero _
        rw [e1, e2, add_zero]
        rfl
    | succ k =>
      obtain ⟨y2, v, hy2, hv⟩ := surj k w hdw hEw
      refine ⟨Sum.elim (y1 - y2) (E k *ᵥ v), ?_⟩
      simp only [cd, Matrix.fromBlocks_mulVec]
      refine sum_ext _ _ (fun i => ?_) (fun j => ?_)
      · simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr]
        rw [Matrix.mulVec_sub, hy1, hy2, sub_zero]
        simp
      · simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr]
        have e1 : ShiftedChainMap G (k + 1) *ᵥ (y1 - y2) + (-dm dZ (k + 1)) *ᵥ (E k *ᵥ v) = z := by
          show G (k + 1) *ᵥ (y1 - y2) + (-dZ k) *ᵥ (E k *ᵥ v) = z
          have e3 : dZ k *ᵥ (E k *ᵥ v) = w - G (k + 1) *ᵥ y2 := by
            rw [Matrix.mulVec_mulVec, hE k, ← Matrix.mulVec_mulVec, ← hv, Matrix.mulVec_sub, hEw, hEGv]
          rw [Matrix.neg_mulVec, e3, Matrix.mulVec_sub, hw]; abel
        rw [e1]
        rfl
  obtain ⟨s, hs0, hs⟩ := contract (c := fun n => Fin (rankAtPoint n) ⊕ Fin (rkm rkZ n)) (cd dY dZ G) (shiftedBlockMatrix E)
    hdd hdP hPP (m0 + 1) hb' hac0 hac
  let Gb : ∀ i, Matrix (Fin (rankAtPoint i)) (Fin (rkZ i)) R := fun i => (s i).toBlocks₁₂
  have key : ∀ n, (1 : Matrix (Fin (rankAtPoint (n + 1))) (Fin (rankAtPoint (n + 1))) R) =
        dY n * (s n).toBlocks₁₁ + ((s (n + 1)).toBlocks₁₁ * dY (n + 1) + (s (n + 1)).toBlocks₁₂ * ShiftedChainMap G (n + 1)) ∧
      (0 : Matrix (Fin (rankAtPoint (n + 1))) (Fin (rkm rkZ (n + 1))) R) =
        dY n * (s n).toBlocks₁₂ + -((s (n + 1)).toBlocks₁₂ * dm dZ (n + 1)) ∧
      ShiftedEndomorphism E (n + 1) = ShiftedChainMap G n * (s n).toBlocks₁₂ + -(dm dZ n * (s n).toBlocks₂₂) +
        -((s (n + 1)).toBlocks₂₂ * dm dZ (n + 1)) := fun n => by
    have k := hs n
    rw [← Matrix.fromBlocks_toBlocks (s n), ← Matrix.fromBlocks_toBlocks (s (n + 1))] at k
    simp only [cd, shiftedBlockMatrix, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.fromBlocks_inj] at k
    obtain ⟨k11, k12, -, k22⟩ := k
    refine ⟨?_, ?_, ?_⟩
    · rw [k11]; simp
    · rw [k12]; simp
    · rw [k22]; simp [Matrix.neg_mul, Matrix.mul_neg]
  have key0 : (1 : Matrix (Fin (rankAtPoint 0)) (Fin (rankAtPoint 0)) R) = (s 0).toBlocks₁₁ * dY 0 + (s 0).toBlocks₁₂ * ShiftedChainMap G 0 := by
    have k := hs0
    rw [← Matrix.fromBlocks_toBlocks (s 0)] at k
    simp only [cd, shiftedBlockMatrix, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at k
    obtain ⟨k11, -, -, -⟩ := k
    exact k11
  refine ⟨Gb, fun i => ?_, ⟨fun i => (s i).toBlocks₁₁, ?_, fun i => ?_⟩,
    ⟨fun i => (s (i + 1)).toBlocks₂₂, ?_, fun i => ?_⟩⟩
  · have := (key i).2.1
    exact (add_neg_eq_zero.mp this.symm)
  · exact sub_eq_of_eq_add key0
  · exact sub_eq_of_eq_add ((key i).1.trans (add_assoc _ _ _).symm)
  · have k := (key 0).2.2
    have e : dm dZ 0 = 0 := rfl
    rw [e, Matrix.zero_mul, neg_zero, add_zero] at k
    have : ShiftedChainMap G 0 * (s 0).toBlocks₁₂ - ShiftedEndomorphism E 1 = (s 1).toBlocks₂₂ * dm dZ 1 := by
      rw [k, sub_add_cancel_left, neg_neg]
    exact this
  · have k := (key (i + 1)).2.2
    have : ShiftedChainMap G (i + 1) * (s (i + 1)).toBlocks₁₂ - ShiftedEndomorphism E (i + 2) =
        dm dZ (i + 1) * (s (i + 1)).toBlocks₂₂ + (s (i + 2)).toBlocks₂₂ * dm dZ (i + 2) := by
      rw [k]; abel
    exact this

end level
end ArtinGaloisProofs.IdempotentComplexCone
