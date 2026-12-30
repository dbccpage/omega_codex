import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShellUnfolding.TorusShells
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.UnipotentIntegralSwap
variable {x : LF} {n : ℕ}
open ArtinGalois.ShellFunctionIntegrals

variable {m : ℕ}

theorem C0_eq (t : x.K) : C0 (n := m + 1) t = ArtinGaloisProofs.z6swap.companionShiftMatrix t := rfl

theorem C0_succ (t : x.K) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (i : Fin m) (j : Fin (m + 1)) :
    (C0 (n := m + 1) t * M) i.succ j = M i.castSucc j := by
  rw [mul_apply, Finset.sum_eq_single i.castSucc]
  · simp [C0, cm]; intro h; have := i.isLt; omega
  · intro k _ hk
    have : ¬ (i.val + 1 = k.val + 1) := fun h => hk (Fin.ext (by simp; omega))
    simp only [C0, cm, of_apply, Fin.val_succ]
    split_ifs with h1 <;> simp_all
  · simp

theorem C0_zero (t : x.K) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (j : Fin (m + 1)) :
    (C0 (n := m + 1) t * M) 0 j = t * M (Fin.last m) j := by
  rw [mul_apply, Finset.sum_eq_single (Fin.last m)]
  · simp [C0, cm]
  · intro k _ hk
    simp [C0, cm]; intro h; exact Or.inl (absurd (Fin.ext (by simp; omega)) hk)
  · simp

theorem mul_C0_cs (t : x.K) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (i : Fin (m + 1)) (j : Fin m) :
    (M * C0 (n := m + 1) t) i j.castSucc = M i j.succ := by
  rw [mul_apply, Finset.sum_eq_single j.succ]
  · simp [C0, cm]; intro h; have := j.isLt; omega
  · intro k _ hk
    have h2 : k.val ≠ j.val + 1 := fun h => hk (Fin.ext (by simp; omega))
    simp [C0, cm, h2]; intro h; have := j.isLt; omega
  · simp

theorem mul_C0_last (t : x.K) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (i : Fin (m + 1)) :
    (M * C0 (n := m + 1) t) i (Fin.last m) = M i 0 * t := by
  rw [mul_apply, Finset.sum_eq_single 0]
  · simp [C0, cm]
  · intro k _ hk
    simp [C0, cm]; intro h; exact absurd h hk
  · simp

def sh (v : UnipotentIndex (m + 1) → x.K) : UnipotentIndex (m + 1) → x.K := fun p =>
  if h : 0 < p.1.1.val then
    v ⟨(⟨p.1.1.val - 1, by omega⟩, ⟨p.1.2.val - 1, by omega⟩), by
      have := Fin.lt_def.1 p.2; rw [Fin.lt_def]; simp only; omega⟩
  else 0

theorem C0_conj (t : x.K) (v : UnipotentIndex (m + 1) → x.K) (hv : ∀ p : UnipotentIndex (m + 1), p.1.2.val + 1 = m + 1 → v p = 0) :
    C0 (n := m + 1) t * unip v = unip (sh v) * C0 t := by
  refine Matrix.ext fun i j => ?_
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.lastCases with
    | last => rw [C0_zero, mul_C0_last]; simp [unip]
    | cast j =>
      rw [C0_zero, mul_C0_cs, unip_lt v _ _ (Fin.castSucc_lt_last j)]
      simp [unip, sh]; exact (Fin.succ_ne_zero j).symm
  | succ i =>
    induction j using Fin.lastCases with
    | last =>
      rw [C0_succ, mul_C0_last, unip_lt (sh v) _ _ (Fin.succ_pos i)]
      simp only [unip, of_apply, zero_mul]
      rw [if_neg (Fin.castSucc_lt_last i).ne, dif_pos (Fin.castSucc_lt_last i)]
      exact hv _ (by simp)
    | cast j =>
      rw [C0_succ, mul_C0_cs]
      simp only [unip, of_apply, Fin.succ_inj, Fin.castSucc_inj, Fin.succ_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
      split_ifs with h1 h2
      · rfl
      · simp only [sh, Fin.val_succ]
        rw [dif_pos (by omega)]
        congr 1
      · rfl

theorem sum_sup (v : UnipotentIndex n → x.K) (i : Fin n) :
    (∑ j, if i.val + 1 = j.val then unip v i j else 0) =
      if h : i.val + 1 < n then v ⟨(i, ⟨i.val + 1, h⟩), by rw [Fin.lt_def]; simp⟩ else 0 := by
  by_cases h : i.val + 1 < n
  · rw [dif_pos h, Finset.sum_eq_single ⟨i.val + 1, h⟩]
    · have h1 : i ≠ ⟨i.val + 1, h⟩ := fun e => by have := congrArg Fin.val e; simp at this
      have h2 : i < ⟨i.val + 1, h⟩ := by rw [Fin.lt_def]; simp
      simp [unip, h1, h2]
    · intro j _ hj
      rw [if_neg]; intro e; exact hj (Fin.ext e.symm)
    · simp
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]; intro e; have := j.isLt; omega

theorem unipotentCharacter_shift (D : Ms x) (v : UnipotentIndex (m + 1) → x.K) (hv : ∀ p : UnipotentIndex (m + 1), p.1.2.val + 1 = m + 1 → v p = 0) :
    psiN D (sh v) = psiN D v := by
  rw [unipotentCharacter_eq, unipotentCharacter_eq]
  congr 2
  unfold sup
  simp_rw [sum_sup]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [sh]
  simp
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · rw [hv _ (by simp; omega)]

end ArtinGaloisProofs.UnipotentIntegralSwap
