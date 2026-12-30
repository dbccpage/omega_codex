import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.ExponentVectors

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

def PullbackCoeffVector (N : ℕ) (mm : ℤ) (i0 i : Fin N) : Fin (N + 1 + 1) → ℤ :=
  Fin.cons 1 (Fin.cons (if i = i0 then mm else 0)
    (fun j => (if j = i then 1 else 0) - (if i = i0 then 1 else 0)))

def SignedPullbackVectorFamily (N : ℕ) (mm : ℤ) (i0 : Fin N) (σ : Fin N → ℤ) :
    Option (Fin N) → (Fin (N + 1 + 1) → ℤ)
  | none => Fin.cons mm (Fin.cons 1 0)
  | some i => σ i • PullbackCoeffVector N mm i0 i

theorem signedPullbackVectorFamily_none_zero (N : ℕ) (mm : ℤ) (i0 : Fin N) (σ : Fin N → ℤ) :
    SignedPullbackVectorFamily N mm i0 σ none 0 = mm := by simp [SignedPullbackVectorFamily]

theorem signedPullbackVector_some_zero (N : ℕ) (mm : ℤ) (i0 : Fin N) (σ : Fin N → ℤ) (i : Fin N) :
    SignedPullbackVectorFamily N mm i0 σ (some i) 0 = σ i := by simp [SignedPullbackVectorFamily, PullbackCoeffVector]

theorem signedPullbackVectorFamily_none_one (N : ℕ) (mm : ℤ) (i0 : Fin N) (σ : Fin N → ℤ) :
    SignedPullbackVectorFamily N mm i0 σ none (0 : Fin (N + 1)).succ = 1 := by simp [SignedPullbackVectorFamily]

theorem signedPullbackVectorFamily_some_succ_zero (N : ℕ) (mm : ℤ) (i0 : Fin N) (σ : Fin N → ℤ) (i : Fin N) :
    SignedPullbackVectorFamily N mm i0 σ (some i) (0 : Fin (N + 1)).succ = σ i * (if i = i0 then mm else 0) := by
  simp [SignedPullbackVectorFamily, PullbackCoeffVector]

theorem signedPullbackVectorFamily_none_succ_succ (N : ℕ) (mm : ℤ) (i0 : Fin N) (σ : Fin N → ℤ) (j : Fin N) :
    SignedPullbackVectorFamily N mm i0 σ none j.succ.succ = 0 := by simp [SignedPullbackVectorFamily]

theorem signedPullbackVectorFamily_some_succ_succ (N : ℕ) (mm : ℤ) (i0 : Fin N) (σ : Fin N → ℤ) (i j : Fin N) :
    SignedPullbackVectorFamily N mm i0 σ (some i) j.succ.succ =
      σ i * ((if j = i then 1 else 0) - (if i = i0 then 1 else 0)) := by
  simp [SignedPullbackVectorFamily, PullbackCoeffVector]

theorem signedPullbackVectorFamily_injective (N : ℕ) (mm : ℤ) (hmm : 2 ≤ mm) (i0 : Fin N) (σ : Fin N → ℤ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) : Function.Injective (SignedPullbackVectorFamily N mm i0 σ) := by
  have hσ0 : ∀ i, σ i ≠ 0 := fun i => by rcases hσ i with h | h <;> omega
  rintro (_ | i) (_ | i') hE
  · rfl
  · have := congrFun hE 0
    rw [signedPullbackVectorFamily_none_zero, signedPullbackVector_some_zero] at this
    rcases hσ i' with h | h <;> omega
  · have := congrFun hE 0
    rw [signedPullbackVector_some_zero, signedPullbackVectorFamily_none_zero] at this
    rcases hσ i with h | h <;> omega
  · by_cases hii : i = i'
    · rw [hii]
    exfalso
    by_cases hi : i = i0
    · have := congrFun hE (0 : Fin (N + 1)).succ
      rw [signedPullbackVectorFamily_some_succ_zero, signedPullbackVectorFamily_some_succ_zero] at this
      simp only [hi, if_true, show i' ≠ i0 from fun h => hii (hi.trans h.symm), if_false,
        mul_zero] at this
      rcases hσ i0 with h | h <;> rw [h] at this <;> omega
    · by_cases hi' : i' = i0
      · have := congrFun hE (0 : Fin (N + 1)).succ
        rw [signedPullbackVectorFamily_some_succ_zero, signedPullbackVectorFamily_some_succ_zero] at this
        simp only [hi', if_true, hi, if_false, mul_zero] at this
        rcases hσ i0 with h | h <;> rw [h] at this <;> omega
      · have := congrFun hE i.succ.succ
        rw [signedPullbackVectorFamily_some_succ_succ, signedPullbackVectorFamily_some_succ_succ] at this
        simp only [hi, hi', if_true, if_false, hii, sub_zero, mul_one, mul_zero] at this
        exact hσ0 i this

end PadicSections.G.ThetaVarieties
