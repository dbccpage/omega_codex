import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.BlockUnitriangular
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {F k : Type} [Field F] [Field k] [Algebra F k] {N : ℕ}

theorem sum_last {r : ℕ} (hr : r ≤ N) (f : Fin N → k) (h : ∀ l : Fin N, l.val < N - r → f l = 0) :
    ∑ l, f l = ∑ l : Fin r, f ⟨N - r + l.val, by omega⟩ := by
  symm
  refine Finset.sum_of_injOn (fun l : Fin r => (⟨N - r + l.val, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro x _ y _ hxy
    simp only [Fin.ext_iff] at hxy
    exact Fin.ext (by omega)
  · intro x _; simp
  · intro l _ hl
    apply h
    by_contra hc
    exact hl ⟨⟨l.val - (N - r), by omega⟩, by simp, by simp only [Fin.ext_iff]; omega⟩
  · intros; rfl

theorem mem_symmetricSpace_of_normOne_smul (c : Conj F k) {X : Matrix (Fin N) (Fin N) k} {z : k} (hz : z * c.σ z = 1)
    (h : InSymmetricSpace c (z • X)) : InSymmetricSpace c X := by
  unfold InSymmetricSpace at *
  have e : bar c (z • X) = c.σ z • bar c X := by ext i j; simp [bar]
  rw [e, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz, one_smul] at h
  exact h

theorem exists_eq_sCirc_of_zero_pattern (c : Conj F k) {r : ℕ} (hN : 2 * r < N) {E : Matrix (Fin N) (Fin N) k} (hP : IsBlockAntidiagonalMiddleOne N r E)
    (hS : InSymmetricSpace c E) : ∃ a' : Matrix (Fin r) (Fin r) k, IsUnit a'.det ∧ E = sCirc c N r a' := by
  set Y := ll E r (by omega)
  set X : Matrix (Fin r) (Fin r) k := of fun i j => E ⟨i.val, by omega⟩ ⟨N - r + j.val, by omega⟩
  have hXY : X * bar c Y = 1 := by
    refine Matrix.ext fun i j => ?_
    have e : (E * bar c E) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = (1 : Matrix (Fin N) (Fin N) k) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by
      rw [hS]
    rw [mul_apply, sum_last (r := r) (by omega)] at e
    · rw [mul_apply]
      have h1 : (1 : Matrix (Fin N) (Fin N) k) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = (1 : Matrix (Fin r) (Fin r) k) i j := by
        by_cases hij : i = j
        · subst hij; simp
        · rw [one_apply_ne hij, one_apply_ne (by simp [Fin.ext_iff]; omega)]
      rw [← h1, ← e]
      rfl
    · intro l hl
      rw [hP.1 _ _ (by unfold bo; split_ifs <;> simp_all), zero_mul]
  have ha : IsUnit (bar c Y).det := isUnit_det_of_left_inverse hXY
  refine ⟨bar c Y, ha, ?_⟩
  refine Matrix.ext fun i j => ?_
  simp only [sCirc, of_apply]
  split_ifs with h1 h2 h3
  · rw [inv_eq_left_inv hXY]
    show E i j = E ⟨(⟨i.val, h1.1⟩ : Fin r).val, by omega⟩ ⟨N - r + (⟨j.val - (N - r), by omega⟩ : Fin r).val, by omega⟩
    congr 1 <;> exact Fin.ext (by simp; omega)
  · rw [ArtinGaloisProofs.ka1.bar_bar]
    show E i j = E ⟨N - r + (⟨i.val - (N - r), by omega⟩ : Fin r).val, by omega⟩ ⟨(⟨j.val, h2.2⟩ : Fin r).val, by omega⟩
    congr 1 <;> exact Fin.ext (by simp; omega)
  · rw [hP.2 i j (by unfold bo; rw [if_neg (by omega), if_pos h3.2.1]) (by unfold bo; rw [if_neg (by omega), if_pos (by omega)]), if_pos h3.2.2]
  · by_cases hm : r ≤ i.val ∧ i.val < N - r ∧ r ≤ j.val ∧ j.val < N - r
    · have hij : i ≠ j := fun e => h3 ⟨hm.1, hm.2.1, e⟩
      rw [hP.2 i j (by unfold bo; rw [if_neg (by omega), if_pos (by omega)])
        (by unfold bo; rw [if_neg (by omega), if_pos (by omega)]), if_neg hij]
    · apply hP.1
      unfold bo
      split_ifs <;> omega

theorem act_surj (c : Conj F k) {r : ℕ} (hN : 2 * r < N) {M u v : Matrix (Fin N) (Fin N) k} {z : k}
    {a : Matrix (Fin r) (Fin r) k} (hu : IsUpperUnitriangular₆ u) (hvu : v * u = 1) (hz : z * c.σ z = 1) (hS : InSymmetricSpace c M)
    (h : v * M * bar c u = z • sCirc c N r a) :
    ∃ (y w : Matrix (Fin N) (Fin N) k) (a' : Matrix (Fin r) (Fin r) k), IsRankSectionMatrix N r y ∧ w * y = 1 ∧ IsUnit a'.det ∧
      M = z • (w * sCirc c N r a' * bar c y) := by
  have hv : IsUpperUnitriangular₆ v := unitri_inv hu hvu
  have huv : u * v = 1 := mul_eq_one_comm.mp hvu
  have g1 : blk N r v * blk N r u = 1 := blk_mul hu hvu
  have g1' : blk N r u * blk N r v = 1 := mul_eq_one_comm.mp g1
  have hSa : InSymmetricSpace c (sCirc c N r a) := by
    have := ArtinGaloisProofs.ka1.mem_symmetricSpace_twistedConj c hS ⟨hu, hv, hvu, huv⟩
    rw [h] at this
    exact mem_symmetricSpace_of_normOne_smul c hz this
  have hSE := ArtinGaloisProofs.ka1.mem_symmetricSpace_twistedConj c hSa ⟨unitri_blk hv, unitri_blk hu, g1', g1⟩
  have hPE : IsBlockAntidiagonalMiddleOne N r (blk N r u * sCirc c N r a * bar c (blk N r v)) :=
    isBlockAntidiagonalMiddleOne_mul_right (bd_bar c (bd_blk r v)) (isBlockAntidiagonalMiddleOne_mul_left (bd_blk r u) (isBlockAntidiagonalMiddleOne_rankRepresentative c hN a))
  obtain ⟨a', ha', hE⟩ := exists_eq_sCirc_of_zero_pattern c hN hPE hSE
  refine ⟨blk N r u * v, u * blk N r v, a', isRankSectionMatrix_block_mul_inverse hu hvu hN, ?_, ha', ?_⟩
  · calc u * blk N r v * (blk N r u * v) = u * (blk N r v * blk N r u) * v := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [g1, Matrix.mul_one, huv]
  · have hb : bar c u * bar c v = 1 := by rw [← ArtinGaloisProofs.ka1.bar_mul, huv, ArtinGaloisProofs.ka1.bar_one]
    have hb1 : bar c (blk N r v) * bar c (blk N r u) = 1 := by rw [← ArtinGaloisProofs.ka1.bar_mul, g1, ArtinGaloisProofs.ka1.bar_one]
    have hM : M = z • (u * sCirc c N r a * bar c v) := by
      calc M = (u * v) * M * (bar c u * bar c v) := by rw [huv, hb, Matrix.one_mul, Matrix.mul_one]
        _ = u * (v * M * bar c u) * bar c v := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h, Matrix.mul_smul, Matrix.smul_mul]
    rw [hM, ← hE, ArtinGaloisProofs.ka1.bar_mul]
    congr 1
    calc u * sCirc c N r a * bar c v
        = u * (blk N r v * blk N r u) * sCirc c N r a * (bar c (blk N r v) * bar c (blk N r u)) * bar c v := by
          rw [g1, hb1, Matrix.mul_one, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]

end ArtinGaloisProofs.RankOrbits
