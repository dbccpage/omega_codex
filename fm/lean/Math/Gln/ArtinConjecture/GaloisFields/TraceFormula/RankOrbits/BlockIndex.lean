import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.ActionInjective
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {F k : Type} [Field F] [Field k] [Algebra F k] {N : ℕ}

def bo (N r : ℕ) (i : Fin N) : ℕ := if i.val < r then 0 else if i.val < N - r then 1 else 2

def blk (N r : ℕ) (x : Matrix (Fin N) (Fin N) k) : Matrix (Fin N) (Fin N) k :=
  of fun i j => if bo N r i = bo N r j ∧ bo N r i ≠ 1 then x i j else if i = j then 1 else 0

def IsBlockDiagonalMiddleOne (N r : ℕ) (P : Matrix (Fin N) (Fin N) k) : Prop :=
  (∀ i l, bo N r i ≠ bo N r l → P i l = 0) ∧ ∀ i l, bo N r i = 1 → P i l = if i = l then 1 else 0

def IsBlockAntidiagonalMiddleOne (N r : ℕ) (X : Matrix (Fin N) (Fin N) k) : Prop :=
  (∀ i j, bo N r i + bo N r j ≠ 2 → X i j = 0) ∧ ∀ i j, bo N r i = 1 → bo N r j = 1 → X i j = if i = j then 1 else 0

theorem bd_blk (r : ℕ) (x : Matrix (Fin N) (Fin N) k) : IsBlockDiagonalMiddleOne N r (blk N r x) := by
  refine ⟨fun i l h => ?_, fun i l h => ?_⟩
  · simp only [blk, of_apply]
    rw [if_neg (fun e => h e.1), if_neg (fun (e : i = l) => h (by rw [e]))]
  · simp only [blk, of_apply]
    rw [if_neg (fun e => e.2 h)]

theorem bd_bar (c : Conj F k) {r : ℕ} {P : Matrix (Fin N) (Fin N) k} (h : IsBlockDiagonalMiddleOne N r P) : IsBlockDiagonalMiddleOne N r (bar c P) := by
  refine ⟨fun i l hh => ?_, fun i l hh => ?_⟩
  · show c.σ (P i l) = 0
    rw [h.1 i l hh, map_zero]
  · show c.σ (P i l) = _
    rw [h.2 i l hh]; split_ifs <;> simp

theorem bd_col {r : ℕ} {P : Matrix (Fin N) (Fin N) k} (h : IsBlockDiagonalMiddleOne N r P) (i l : Fin N) (hl : bo N r l = 1) :
    P i l = if i = l then 1 else 0 := by
  by_cases hi : bo N r i = 1
  · exact h.2 i l hi
  · rw [h.1 i l (fun e => hi (e.trans hl)), if_neg (fun (e : i = l) => hi (by rw [e]; exact hl))]

theorem isBlockAntidiagonalMiddleOne_mul_left {r : ℕ} {P X : Matrix (Fin N) (Fin N) k} (hP : IsBlockDiagonalMiddleOne N r P) (hX : IsBlockAntidiagonalMiddleOne N r X) : IsBlockAntidiagonalMiddleOne N r (P * X) := by
  refine ⟨fun i j h => ?_, fun i j hi hj => ?_⟩
  · rw [mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : bo N r i = bo N r l
    · rw [hX.1 l j (hl ▸ h), mul_zero]
    · rw [hP.1 i l hl, zero_mul]
  · rw [mul_single _ _ i j i (fun l hl => by rw [hP.2 i l hi, if_neg (Ne.symm hl), zero_mul]), hP.2 i i hi, if_pos rfl,
      one_mul, hX.2 i j hi hj]

theorem isBlockAntidiagonalMiddleOne_mul_right {r : ℕ} {Q X : Matrix (Fin N) (Fin N) k} (hQ : IsBlockDiagonalMiddleOne N r Q) (hX : IsBlockAntidiagonalMiddleOne N r X) : IsBlockAntidiagonalMiddleOne N r (X * Q) := by
  refine ⟨fun i j h => ?_, fun i j hi hj => ?_⟩
  · rw [mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : bo N r l = bo N r j
    · rw [hX.1 i l (hl ▸ h), zero_mul]
    · rw [hQ.1 l j hl, mul_zero]
  · rw [mul_single _ _ i j j (fun l hl => by rw [bd_col hQ l j hj, if_neg hl, mul_zero]), bd_col hQ j j hj, if_pos rfl,
      mul_one, hX.2 i j hi hj]

theorem isBlockAntidiagonalMiddleOne_rankRepresentative (c : Conj F k) {r : ℕ} (hN : 2 * r < N) (a : Matrix (Fin r) (Fin r) k) : IsBlockAntidiagonalMiddleOne N r (sCirc c N r a) := by
  refine ⟨fun i j h => ?_, fun i j hi hj => ?_⟩
  · unfold bo at h
    apply sC_zero
    · intro e; apply h; rw [if_pos e.1, if_neg (by omega), if_neg (by omega)]
    · intro e; apply h; rw [if_neg (by omega), if_neg (by omega), if_pos e.2]
    · rcases eq_or_ne i j with e | e
      · subst e
        right
        by_contra hc
        apply h
        rw [if_neg (by omega), if_pos (by omega)]
      · left; exact e
  · unfold bo at hi
    split_ifs at hi with h1 h2
    · exact rankRepresentative_middle_row c a i j (by omega) h2
    · omega

end ArtinGaloisProofs.RankOrbits
