import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Defs
import Gln.AnabelianGeometry.Foundations.Analysis.Equidistribution.FactorialResidues

noncomputable section

namespace PadicSections
namespace G
namespace FarPositionStep

open Finset KummerReductionSourceData

variable {K : Type} [Field K]

theorem far_step (p : ℕ) (X : Src K) (hS : SrcAx p X) (hF : Far X) (C : ℕ) :
    ∃ i0 : ℕ, ∀ i, i0 ≤ i → ∀ j j' : Fin X.J, j ≠ j' → ∀ z : ℤ,
      z ≡ ((X.la j i.factorial).val : ℤ) - (X.la j' i.factorial).val [ZMOD i.factorial] →
      (C : ℤ) < |z| := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hcast, -⟩ := hS
  have hp : ∀ q : Fin X.J × Fin X.J, ∃ i0 : ℕ, q.1 ≠ q.2 → ∀ i, i0 ≤ i → ∀ c : ℤ, |c| ≤ C →
      X.la q.1 i.factorial - X.la q.2 i.factorial ≠ (c : ZMod i.factorial) := by
    intro q
    by_cases hq : q.1 = q.2
    · exact ⟨0, fun h => (h hq).elim⟩
    obtain ⟨i0, hi0⟩ := PadicSections.G.TorusEquidistribution.d5p_holds (fun n => X.la q.1 n - X.la q.2 n)
      (by
        intro m n h _ hn
        rw [map_sub, ZMod.castHom_apply, ZMod.castHom_apply, hcast q.1 m n hn h, hcast q.2 m n hn h])
      (by
        intro c
        by_contra hc
        push Not at hc
        exact hF q.1 q.2 hq ⟨c, hc⟩)
      C
    exact ⟨i0, fun _ => hi0⟩
  choose f hf using hp
  refine ⟨univ.sup f, fun i hi j j' hjj z hz => ?_⟩
  have hne := hf (j, j') hjj i (le_trans (Finset.le_sup (f := f) (mem_univ _)) hi)
  by_contra hle
  push Not at hle
  apply hne z hle
  have : NeZero i.factorial := ⟨Nat.factorial_ne_zero i⟩
  have h1 := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hz
  rw [h1]
  push_cast
  simp

end FarPositionStep
end G
end PadicSections
