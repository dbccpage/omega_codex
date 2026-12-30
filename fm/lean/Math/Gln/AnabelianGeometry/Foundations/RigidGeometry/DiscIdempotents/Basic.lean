import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientField
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.PointFactorCoefficients
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section G
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K)

def DiscIdempotent (j : Fin (r + 1)) : K := L.of (Pi.single j (Pi.single 0 1))

theorem coeff_discIdempotent (j : Fin (r + 1)) : L.co (DiscIdempotent L j) = Pi.single j (Pi.single 0 1) := by
  refine DeL.laurent_coeff_of_bddBelow_support L _ ⟨‖(1 : S)‖, fun j' i => ?_⟩ ⟨0, fun j' i hi => ?_⟩
  · by_cases h : j' = j
    · subst h; by_cases h' : i = 0
      · subst h'; simp
      · simp [Pi.single_apply, h']
    · simp [Pi.single_apply, h]
  · by_cases h : j' = j
    · subst h; have : i ≠ 0 := by omega
      simp [Pi.single_apply, this]
    · simp [Pi.single_apply, h]

theorem coeff_const_mul_idempotent (a : S) (x : K) (j : Fin (r + 1)) (n : ℤ) : L.co (L.c a * x) j n = a * L.co x j n := by
  have hs := L.mu (L.c a) x j n
  have h1 : HasSum (fun i => L.co (L.c a) j i * L.co x j (n - i)) (a * L.co x j n) := by
    have := hasSum_single (f := fun i => L.co (L.c a) j i * L.co x j (n - i)) (0 : ℤ) (fun i hi => by
      simp only [L.cs, if_neg hi, zero_mul])
    simpa [L.cs] using this
  exact hs.unique h1

theorem coeff_discIdempotent_mul (j : Fin (r + 1)) (x : K) (j' : Fin (r + 1)) (n : ℤ) :
    L.co (DiscIdempotent L j * x) j' n = if j' = j then L.co x j' n else 0 := by
  have hs := L.mu (DiscIdempotent L j) x j' n
  rw [coeff_discIdempotent] at hs
  by_cases h : j' = j
  · subst h
    have := hasSum_single (f := fun i => (Pi.single j' (Pi.single (0 : ℤ) (1 : S)) : LaurentCoefficientFamily r S) j' i * L.co x j' (n - i)) (0 : ℤ) (fun i hi => by
      simp [Pi.single_apply, hi])
    rw [if_pos rfl]
    exact hs.unique (by simpa using this)
  · rw [if_neg h]
    have h0 : (fun i => (Pi.single j (Pi.single (0 : ℤ) (1 : S)) : LaurentCoefficientFamily r S) j' i * L.co x j' (n - i)) = fun _ => 0 := by
      funext i; simp [Pi.single_apply, h]
    rw [h0] at hs
    exact hs.unique hasSum_zero

theorem discIdempotent_mul_self (j : Fin (r + 1)) : DiscIdempotent L j * DiscIdempotent L j = DiscIdempotent L j := by
  apply DeL.eq_of_laurent_coeff_eq L
  funext j' n
  rw [coeff_discIdempotent_mul]
  by_cases h : j' = j
  · rw [if_pos h]
  · rw [if_neg h, coeff_discIdempotent]; simp [Pi.single_apply, h]

theorem discIdempotent_mul_eq_zero_iff (j : Fin (r + 1)) (x : K) : DiscIdempotent L j * x = 0 ↔ ∀ n, L.co x j n = 0 := by
  constructor
  · intro h n
    have := coeff_discIdempotent_mul L j x j n
    rw [h, if_pos rfl, map_zero] at this
    exact this.symm.trans rfl |>.symm ▸ (by simpa using this.symm)
  · intro h
    apply DeL.eq_of_laurent_coeff_eq L
    funext j' n
    rw [coeff_discIdempotent_mul, map_zero]
    by_cases hj : j' = j
    · subst hj; rw [if_pos rfl, h]; rfl
    · rw [if_neg hj]; rfl

end G
end PadicSections.G.LocalCurveModels.Q
