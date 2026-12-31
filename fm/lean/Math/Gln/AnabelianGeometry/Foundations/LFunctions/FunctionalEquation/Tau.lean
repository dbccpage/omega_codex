import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.DivisorFunction
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.PlaceDegree

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem ne_top_of_below_ne_top {K : Type} [Field K] (w : ValuationSubring (HE.Cl K))
    (h : HE.below w ≠ ⊤) : w ≠ ⊤ := by
  rintro rfl
  apply h
  ext a
  simp [HE.below]

theorem bTau_holds : FrobeniusNormalisedTraceSq := by
  intro l p _ hp hlp ka K _ _ _ _ _ hF E _ _ _ _ _ j W hW s hsc hs2 hs1 x w hw gg hg
  have hex : ∃ g, IsFrobeniusOverPlace x g := ⟨gg, w, hw, hg⟩
  obtain ⟨w', hw', hg'⟩ : IsFrobeniusOverPlace x (frX x) := Classical.epsilon_spec hex
  have hwt : w ≠ ⊤ := ne_top_of_below_ne_top w (by rw [hw]; exact x.2.2)
  have ht : HE.tau W (frX x) = HE.tau W gg :=
    PlaceBelowFiniteField.tau_eq_of_below W hW.1 w w' hwt (hw'.trans hw.symm) gg (frX x) hg hg'
  rw [← ht]
  have hs0 : (s (frX x) : EllAdicAlgClosure l) ≠ 0 := Units.ne_zero _
  unfold y0 HE.tau
  rw [div_pow, hs2, map_div₀, map_pow]
end FunctionFieldLFunctionRoots
end G
end PadicSections
