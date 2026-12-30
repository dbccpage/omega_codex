import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.Defs

namespace PadicSections
namespace G

open B WeilBoundSetting

theorem w1_of (hC : W1CountLeaf) (h1 : FixedPlaceUpperBound) (h2 : FixedPlaceTwoSidedBoundOfUpperBound) (h3 : RootBoundOfPowerSumBound)
    (h4 : NormSqEqOfNormProdEq) (h5 : CharpolyOnPicZeroTorsionOfTraceFormula) (hTF : FrobeniusTraceFormula.TraceFormulaModPrimePower) : AuxiliaryStatementTwentyEight := by
  intro p k L _ _ _ g d s hs
  obtain ⟨P, hm, hdeg, hprod, hj⟩ := hC p k L g d s hs
  obtain ⟨a, ha, C, hC'⟩ := h2 h1 p k L g d s hs
  have hQ1 : (1 : ℝ) ≤ ((p ^ d : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow _ _ hs.prime.pos
  have hQ : (0 : ℝ) < ((p ^ d : ℕ) : ℝ) := by linarith
  have hbound : ∀ j : ℕ, 1 ≤ j → ‖((complexRoots P).map (· ^ (a * j))).sum‖ ≤
      (C + 1) * Real.sqrt ((p ^ d : ℕ) : ℝ) ^ (a * j) := by
    intro j hj1
    have haj : 1 ≤ a * j := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    obtain ⟨-, hN, -, -⟩ := hj (a * j) haj
    have hc : ((complexRoots P).map (· ^ (a * j))).sum =
        ((((p ^ d : ℕ) : ℝ) ^ (a * j) + 1 - (((PlacesFixedByIterate s (a * j)).ncard : ℕ) : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one,
        Complex.ofReal_natCast, Complex.ofReal_natCast, hN]; ring
    rw [hc, Complex.norm_real, Real.norm_eq_abs]
    have hs1 : 1 ≤ Real.sqrt ((p ^ d : ℕ) : ℝ) ^ (a * j) :=
      one_le_pow₀ (Real.one_le_sqrt.mpr hQ1)
    have key := hC' j hj1
    have e : ((p ^ d : ℕ) : ℝ) ^ (a * j) + 1 - (((PlacesFixedByIterate s (a * j)).ncard : ℕ) : ℝ) =
        -((((PlacesFixedByIterate s (a * j)).ncard : ℕ) : ℝ) - ((p ^ d : ℕ) : ℝ) ^ (a * j)) + 1 := by ring
    rw [e]
    calc |-((((PlacesFixedByIterate s (a * j)).ncard : ℕ) : ℝ) - ((p ^ d : ℕ) : ℝ) ^ (a * j)) + 1|
        ≤ |(((PlacesFixedByIterate s (a * j)).ncard : ℕ) : ℝ) - ((p ^ d : ℕ) : ℝ) ^ (a * j)| + 1 := by
          refine (abs_add_le _ _).trans ?_; rw [abs_neg, abs_one]
      _ ≤ C * Real.sqrt ((p ^ d : ℕ) : ℝ) ^ (a * j) + 1 := by linarith
      _ ≤ (C + 1) * Real.sqrt ((p ^ d : ℕ) : ℝ) ^ (a * j) := by nlinarith
  have hle := h3 _ hQ (complexRoots P) a ha (C + 1) hbound
  have hcard : Multiset.card (complexRoots P) = 2 * g := by
    unfold complexRoots
    rw [IsAlgClosed.card_roots_eq_natDegree, hm.natDegree_map, hdeg]
  have hnorm : ‖(complexRoots P).prod‖ = ((p ^ d : ℕ) : ℝ) ^ g := by
    rw [hprod, Complex.norm_natCast]; push_cast; ring
  have hRH := h4 _ hQ (complexRoots P) g hcard hle hnorm
  exact ⟨P, hm, hdeg, hRH, hj, h5 hTF p k L g d s hs P hm hdeg hRH hj⟩

end G
end PadicSections
