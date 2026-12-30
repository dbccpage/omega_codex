import Gln.ArtinConjecture.GaloisFields.LFunctions.ShellIntegrals.Continuity
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding Filter Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShellIntegralContinuity
variable {x : LF}

variable {k : ℕ}

def vL (v : Fin (k + 1) → x.K) : UnipotentIndex (k + 2) → x.K := fun p =>
  if h : p.1.2.val = k + 1 then v ⟨p.1.1.val, by have := Fin.lt_def.1 p.2; omega⟩ else 0

theorem uL_eq_shellCoordinates (v : Fin (k + 1) → x.K) : uL (n := k + 2) v = unip (vL v) := by
  ext i j
  simp only [uL, unip, vL, Matrix.of_apply]
  by_cases hij : i = j
  · simp [hij]
  rw [if_neg hij, if_neg hij]
  by_cases hj : j.val = k + 1
  · have hi : i.val < k + 1 := by
      have := i.isLt; have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
    have hlt : i < j := Fin.lt_def.2 (by omega)
    rw [dif_pos ⟨by omega, by omega⟩, dif_pos hlt, dif_pos hj]
  · rw [dif_neg (by omega)]
    by_cases hlt : i < j
    · rw [dif_pos hlt, dif_neg hj]
    · rw [dif_neg hlt]

theorem unipotentCharacter_vL (D : Ms x) (v : Fin (k + 1) → x.K) : psiN D (vL v) = (D.ψ (v (Fin.last k)) : ℂ) := by
  unfold psiN
  congr 2
  rw [Finset.sum_eq_single (Fin.castSucc (Fin.last (k + 0)) : Fin (k + 2))]
  · rw [Finset.sum_eq_single (Fin.last (k + 1))]
    · have hne : (Fin.castSucc (Fin.last (k + 0)) : Fin (k + 2)) ≠ Fin.last (k + 1) := Fin.castSucc_lt_last _ |>.ne
      rw [if_pos (by simp)]
      simp only [unip, vL, Matrix.of_apply]
      rw [if_neg hne, dif_pos (Fin.castSucc_lt_last _), dif_pos (by simp)]
      rfl
    · intro j _ hj
      rw [if_neg]
      intro h; apply hj; ext; simp at h ⊢; omega
    · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h1
    · simp only [unip, vL, Matrix.of_apply]
      have hne : i ≠ j := fun h => by rw [h] at h1; omega
      rw [if_neg hne, dif_pos (Fin.lt_def.2 (by omega)), dif_neg]
      intro h2; apply hi; ext; simp; omega
    · rfl
  · simp

theorem psiL_cons_eq_last (D : Ms x) (t : x.K) (v : Fin (k + 1) → x.K) :
    psiL D (Fin.cons t v : Fin (k + 2) → x.K) = (D.ψ (v (Fin.last k)) : ℂ) := by
  unfold psiL
  congr 2
  rw [Finset.sum_eq_single (Fin.last (k + 1))]
  · simp only [Fin.val_last, if_true]
    rfl
  · intro j _ hj
    rw [if_neg]
    intro h; apply hj; ext; simp; omega
  · simp

theorem companionMatrix_unipotentCoordinates (t : x.K) (v : Fin (k + 1) → x.K) :
    ArtinGalois.ShellFunctionIntegrals.C0 (n := k + 2) t * uL (n := k + 2) v = cm (Fin.cons t v : Fin (k + 2) → x.K) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.cases with
    | zero =>
      simp [ArtinGalois.ShellFunctionIntegrals.C0, cm, uL, Fin.val_last]
      rw [Finset.sum_eq_zero fun l _ => by
        have := l.isLt; split_ifs <;> first | rfl | omega]
      simp
    | succ i =>
      simp [ArtinGalois.ShellFunctionIntegrals.C0, cm, uL, Fin.val_last]
      have hi := i.isLt
      rw [Finset.sum_eq_single i (fun l _ hl => by
        have := l.isLt
        have h3 : (i : ℕ) ≠ l := fun h => hl (Fin.ext h.symm)
        simp [h3]) (by simp)]
      have h4 : ¬ ((i : ℕ) = k + 1) := by omega
      have h5 : (i : ℕ) ≤ k := by omega
      simp [h4, h5]
  | cast j =>
    simp [ArtinGalois.ShellFunctionIntegrals.C0, cm, uL, Fin.val_last]
    have hj := j.isLt
    have h1 : ¬ ((j : ℕ) = k + 1) := by omega
    rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl, h1]) (by simp)]
    simp [h1, (Fin.castSucc_lt_last j).ne']

end ArtinGaloisProofs.ShellIntegralContinuity
