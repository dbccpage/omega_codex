import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.BlockIndex
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {F k : Type} [Field F] [Field k] [Algebra F k] {N : ℕ}

theorem bo_eq_zero_or_one_or_two (r : ℕ) (i : Fin N) : bo N r i = 0 ∨ bo N r i = 1 ∨ bo N r i = 2 := by
  unfold bo; split_ifs <;> simp

theorem lt_of_bo_lt {r : ℕ} (i j : Fin N) (h : bo N r i < bo N r j) : i.val < j.val := by
  unfold bo at h; split_ifs at h <;> omega

theorem unitri_blk {r : ℕ} {u : Matrix (Fin N) (Fin N) k} (hu : IsUpperUnitriangular₆ u) : IsUpperUnitriangular₆ (blk N r u) := by
  refine ⟨fun i => ?_, fun i j h => ?_⟩
  · simp only [blk, of_apply]; split_ifs <;> simp_all [hu.1 i]
  · simp only [blk, of_apply]
    split_ifs with h1 h2
    · exact hu.2 i j h
    · subst h2; exact absurd h (lt_irrefl _)
    · rfl

theorem blk_mul {r : ℕ} {u v : Matrix (Fin N) (Fin N) k} (hu : IsUpperUnitriangular₆ u) (hvu : v * u = 1) :
    blk N r v * blk N r u = 1 := by
  have hv : IsUpperUnitriangular₆ v := unitri_inv hu hvu
  refine Matrix.ext fun i j => ?_
  by_cases hi : bo N r i = 1
  · rw [mul_single _ _ i j i (fun l hl => by rw [(bd_blk r v).2 i l hi, if_neg (Ne.symm hl), zero_mul]),
      (bd_blk r v).2 i i hi, if_pos rfl, one_mul, (bd_blk r u).2 i j hi, one_apply]
  by_cases hij : bo N r i = bo N r j
  · have key : (blk N r v * blk N r u) i j = (v * u) i j := by
      rw [mul_apply, mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : bo N r l = bo N r i
      · simp only [blk, of_apply]
        rw [if_pos ⟨hl.symm, hi⟩, if_pos ⟨hl.trans hij, by rw [hl]; exact hi⟩]
      · rw [(bd_blk r v).1 i l (Ne.symm hl), zero_mul]
        have c1 := bo_eq_zero_or_one_or_two (N := N) r i
        have c2 := bo_eq_zero_or_one_or_two (N := N) r l
        rcases c1 with c1 | c1 | c1
        · rw [hu.2 l j (lt_of_bo_lt (r := r) j l (by omega)), mul_zero]
        · exact absurd c1 hi
        · rw [hv.2 i l (lt_of_bo_lt (r := r) l i (by omega)), zero_mul]
    rw [key, hvu]
  · rw [one_apply_ne (fun e => hij (by rw [e])), mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : bo N r l = bo N r i
    · rw [(bd_blk r u).1 l j (by rw [hl]; exact hij), mul_zero]
    · rw [(bd_blk r v).1 i l (Ne.symm hl), zero_mul]

theorem isRankSectionMatrix_block_mul_inverse {r : ℕ} {u v : Matrix (Fin N) (Fin N) k} (hu : IsUpperUnitriangular₆ u) (hvu : v * u = 1) (hN : 2 * r < N) :
    IsRankSectionMatrix N r (blk N r u * v) := by
  have hv : IsUpperUnitriangular₆ v := unitri_inv hu hvu
  have huv : u * v = 1 := mul_eq_one_comm.mp hvu
  refine ⟨ArtinGaloisProofs.ka1.unitri_mul (unitri_blk hu) hv, fun i j hij hj => ?_, fun i j hij hi => ?_⟩
  · have key : (blk N r u * v) i j = (u * v) i j := by
      rw [mul_apply, mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : bo N r i = bo N r l ∧ bo N r i ≠ 1
      · simp only [blk, of_apply]; rw [if_pos hl]
      · simp only [blk, of_apply]
        rw [if_neg hl]
        by_cases e : i = l
        · subst e; rw [if_pos rfl, hu.1]
        · rw [if_neg e, zero_mul]
          have c2 := bo_eq_zero_or_one_or_two (N := N) r l
          by_cases hl0 : bo N r l = 0
          · have c1 := bo_eq_zero_or_one_or_two (N := N) r i
            rw [hu.2 i l (lt_of_bo_lt (r := r) l i (by omega)), zero_mul]
          · have : bo N r j = 0 := by unfold bo; rw [if_pos hj]
            rw [hv.2 l j (lt_of_bo_lt (r := r) j l (by omega)), mul_zero]
    rw [key, huv, one_apply_ne hij]
  · have hb : bo N r i = 2 := by unfold bo; rw [if_neg (by omega), if_neg (by omega)]
    have key : (blk N r u * v) i j = (u * v) i j := by
      rw [mul_apply, mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : bo N r l = 2
      · simp only [blk, of_apply]; rw [if_pos ⟨hb.trans hl.symm, by omega⟩]
      · rw [(bd_blk r u).1 i l (by omega), zero_mul]
        have c2 := bo_eq_zero_or_one_or_two (N := N) r l
        rw [hu.2 i l (lt_of_bo_lt (r := r) l i (by omega)), zero_mul]
    rw [key, huv, one_apply_ne hij]

end ArtinGaloisProofs.RankOrbits
