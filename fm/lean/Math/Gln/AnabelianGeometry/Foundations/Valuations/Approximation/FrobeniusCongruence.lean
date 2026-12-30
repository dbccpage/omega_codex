import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Approximation.FrobeniusCongruenceBase
import Gln.AnabelianGeometry.Foundations.Valuations.Approximation.RootFrobeniusPeriod

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem exists_uniform_frobenius_congr (p : ℕ) [Fact p.Prime] (L : IntermediateField (RatFunc (ZMod p)) (HE.RatFuncZModClosure p))
    [FiniteDimensional (RatFunc (ZMod p)) L] (W : ValuationSubring (HE.RatFuncZModClosure p)) (hW : W ≠ ⊤) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ x ∈ L, x ∈ W → W.valuation (x ^ (p ^ m) - x) < 1 := by
  classical
  have := charP_residueField_valuationSubring₃ p W
  obtain ⟨D, hD1, hD⟩ := exists_uniform_frobenius_congr_ratFunc p W hW
  set n := Module.finrank (RatFunc (ZMod p)) L with hn
  refine ⟨D * n.factorial, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega)
    (Nat.factorial_ne_zero n)), fun x hxL hxW => ?_⟩
  have hdep : ¬ LinearIndependent (RatFunc (ZMod p))
      (fun j : Fin (n + 1) => (⟨x, hxL⟩ : L) ^ (j : ℕ)) := fun h => by
    have := h.fintype_card_le_finrank
    simp [← hn] at this
  obtain ⟨a, ha, j1, hj1⟩ := Fintype.not_linearIndependent_iff.1 hdep
  set A : Fin (n + 1) → HE.RatFuncZModClosure p := fun j => algebraMap (RatFunc (ZMod p)) (HE.RatFuncZModClosure p) (a j)
    with hAdef
  have hsum : ∑ j, A j * x ^ (j : ℕ) = 0 := by
    have := congrArg (fun y : L => (y : HE.RatFuncZModClosure p)) ha
    simpa [A, Algebra.smul_def] using this
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => W.valuation (A j))
    ⟨j1, Finset.mem_univ _⟩
  have hA1 : A j1 ≠ 0 := by
    simpa [A] using hj1
  have hA0 : A j0 ≠ 0 := by
    intro h
    have h1 := hj0 j1 (Finset.mem_univ _)
    rw [h, map_zero] at h1
    exact hA1 ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le))
  have hv0 : 0 < W.valuation (A j0) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hA0)
  set Bf : Fin (n + 1) → HE.RatFuncZModClosure p := fun j => A j / A j0 with hBf
  have hBmem : ∀ j, Bf j ∈ W := fun j => by
    rw [← W.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hj0 j (Finset.mem_univ _)) hv0.le
  have hBK : ∀ j, Bf j = algebraMap (RatFunc (ZMod p)) (HE.RatFuncZModClosure p) (a j / a j0) := fun j => by
    simp [Bf, A, map_div₀]
  have hB0 : Bf j0 = 1 := div_self hA0
  have hsumB : ∑ j, Bf j * x ^ (j : ℕ) = 0 := by
    have : ∑ j, Bf j * x ^ (j : ℕ) = (∑ j, A j * x ^ (j : ℕ)) / A j0 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by simp only [Bf]; ring
    rw [this, hsum, zero_div]
  set ρ := IsLocalRing.residue W
  set u := ρ ⟨x, hxW⟩ with hu
  set c : Fin (n + 1) → IsLocalRing.ResidueField W := fun j => ρ ⟨Bf j, hBmem j⟩ with hc
  have hcpow : ∀ j, c j ^ (p ^ D) = c j := fun j => by
    have h1 := hD (a j / a j0) (by rw [← hBK]; exact hBmem j)
    rw [← hBK] at h1
    have h2 := (valuation_sub_lt_one_iff_residue_eq W (W.toSubring.pow_mem (hBmem j) _) (hBmem j)).1 h1
    calc c j ^ p ^ D = ρ ((⟨Bf j, hBmem j⟩ : W) ^ (p ^ D)) := (map_pow _ _ _).symm
      _ = ρ ⟨Bf j ^ p ^ D, W.toSubring.pow_mem (hBmem j) _⟩ := congrArg ρ (Subtype.ext (by simp))
      _ = c j := h2
  have hcu : ∑ j, c j * u ^ (j : ℕ) = 0 := by
    have hz : (∑ j, (⟨Bf j, hBmem j⟩ : W) * (⟨x, hxW⟩ : W) ^ (j : ℕ)) = 0 := by
      apply Subtype.ext
      simpa using hsumB
    have := congrArg ρ hz
    rw [map_sum, map_zero] at this
    simp only [map_mul, map_pow] at this
    exact this
  have hc0 : c j0 = 1 := by
    show ρ ⟨Bf j0, hBmem j0⟩ = 1
    have : (⟨Bf j0, hBmem j0⟩ : W) = 1 := Subtype.ext hB0
    rw [this, map_one]
  have hper := root_pow_pow_mul_factorial_eq_self p n D c j0 hc0 hcpow u hcu
  rw [valuation_sub_lt_one_iff_residue_eq W (W.toSubring.pow_mem hxW _) hxW]
  calc ρ ⟨x ^ p ^ (D * n.factorial), W.toSubring.pow_mem hxW _⟩
      = ρ ((⟨x, hxW⟩ : W) ^ (p ^ (D * n.factorial))) := congrArg ρ (Subtype.ext (by simp))
    _ = u := by rw [map_pow]; exact hper

end G
end PadicSections
