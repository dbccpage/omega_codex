import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.HeckeOperators.PieriDeterminantBound

open Matrix Finset

noncomputable section
namespace GeneralLinearForms.Proofs₂.PieriBound
open GeneralLinearForms.SymmetricFunctions

variable {n : ℕ}

def DominantDeterminant (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) (l : Fin n → ℤ) : ℂ := if Antitone l then (M U l).det else 0

theorem pieri_Dp (a : Multiset ℂ) (z : Fin n → ℂ) (ha : a = univ.val.map z) (hc : a.card = n) (hne : a.prod ≠ 0)
    (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hU : (U : Matrix (Fin n) (Fin n) ℂ) = UpperBidiagonalMatrix z) : Pieri a (DominantDeterminant U) where
  card := hc
  ne := hne
  zero := fun l hl => if_neg hl
  rule := by
    intro l hl i _
    rw [show DominantDeterminant U l = (M U l).det from if_pos hl, ha, Finset.esymm_map_val, ← rule_M U z hU l i]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases h : Antitone (l + ind I)
    · exact if_pos h
    · exact (show DominantDeterminant U (l + ind I) = 0 from if_neg h).trans (M_zero_of U l hl I h).symm

theorem pieri_sub {a : Multiset ℂ} {s t : (Fin n → ℤ) → ℂ} (hs : Pieri a s) (ht : Pieri a t) : Pieri a (s - t) where
  card := hs.card
  ne := hs.ne
  zero := fun l hl => by simp [hs.zero l hl, ht.zero l hl]
  rule := fun l hl i hi => by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hs.rule l hl i hi, ht.rule l hl i hi, mul_sub]

theorem succ_le_two_pow : ∀ n : ℕ, n + 1 ≤ 2 ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ]; have := succ_le_two_pow n; omega

theorem Cm_norm (z : Fin n → ℂ) (Q : ℝ) (hQ : 1 ≤ Q) (hz : ∀ j, ‖z j‖ ≤ Q) (i j : Fin n) : ‖UpperBidiagonalMatrix z i j‖ ≤ Q := by
  simp only [UpperBidiagonalMatrix]
  split_ifs
  · exact hz i
  · simpa using hQ
  · simp; linarith

theorem shift {a : Multiset ℂ} {s : (Fin n → ℤ) → ℂ} (hp : Pieri a s) (l : Fin n → ℤ) (hl : Antitone l) :
    ∀ m : ℕ, s (fun j => l j + m) = a.prod ^ m * s l
  | 0 => by simp
  | m + 1 => by
    have hlm : Antitone (fun j => l j + (m : ℤ)) := fun x y h => by simp only; linarith [hl h]
    have hr := hp.rule (fun j => l j + m) hlm n le_rfl
    rw [show powersetCard n (univ : Finset (Fin n)) = {univ} by
      simpa using Finset.powersetCard_self (univ : Finset (Fin n)), sum_singleton] at hr
    have hes : a.esymm n = a.prod := by rw [← hp.card]; simp [Multiset.esymm, Multiset.powersetCard_self]
    have e : (fun j => l j + ((m + 1 : ℕ) : ℤ)) = (fun j => l j + m) + fun j => if j ∈ (univ : Finset (Fin n)) then 1 else 0 := by
      funext j; simp; ring
    rw [e, hr, hes, shift hp l hl m, pow_succ]; ring

end GeneralLinearForms.Proofs₂.PieriBound
