import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.ReductionOnIntegers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace UnitCoefficientShift
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1))

theorem co_shift {ti : K} (hti : ∀ m, L.co ti j m = if m = -1 then 1 else 0) (y : K) (m : ℤ) :
    L.co (y * ti) j m = L.co y j (m + 1) := by
  have h := L.mu y ti j m
  have e : (fun i' : ℤ => L.co y j i' * L.co ti j (m - i')) = fun i' => if i' = m + 1 then L.co y j (m + 1) else 0 := by
    funext i'
    rw [hti]
    by_cases h1 : i' = m + 1
    · subst h1; simp
    · rw [if_neg (by omega), if_neg h1, mul_zero]
  rw [e] at h
  exact h.unique (hasSum_ite_eq _ _)

theorem co_inv {t ti : K} (ht : L.co t j = Pi.single 1 1) (h1 : t * ti = 1) (m : ℤ) :
    L.co ti j m = if m = -1 then 1 else 0 := by
  have h := L.mu t ti j (m + 1)
  rw [h1, co_one] at h
  have e : (fun i' : ℤ => L.co t j i' * L.co ti j (m + 1 - i')) = fun i' => if i' = 1 then L.co ti j m else 0 := by
    funext i'
    rw [ht]
    by_cases h2 : i' = 1
    · subst h2; simp
    · simp [Pi.single_apply, h2]
  rw [e] at h
  have h3 := h.unique (hasSum_ite_eq _ _)
  by_cases hm : m = -1
  · subst hm; rw [if_pos rfl]; simpa using h3.symm
  · rw [if_neg hm, ← h3, if_neg (by omega)]

theorem co_shift_pow {ti : K} (hti : ∀ m, L.co ti j m = if m = -1 then 1 else 0) (y : K) (N : ℕ) (m : ℤ) :
    L.co (y * ti ^ N) j m = L.co y j (m + N) := by
  induction N generalizing m with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, ← mul_assoc, co_shift L j hti, ih]
    push_cast; ring_nf
end UnitCoefficientShift
end PadicSections.G.LocalCurveModels
