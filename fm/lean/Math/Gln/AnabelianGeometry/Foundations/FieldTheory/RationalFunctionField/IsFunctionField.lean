import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaElements.CentraliserStatements

noncomputable section

namespace PadicSections
namespace G

private theorem isAlgebraic_ratFunc_C {K : Type} [Field K] (c : K) :
    IsAlgebraic K (RatFunc.C c : RatFunc K) := by
  have : (RatFunc.C c : RatFunc K) = algebraMap K (RatFunc K) c := rfl
  rw [this]
  exact isAlgebraic_algebraMap c

theorem ratFunc_isFunctionField : RatFuncZModIsFunctionField := by
  intro p _
  have hT : Transcendental (ZMod p) (RatFunc.X : RatFunc (ZMod p)) := RatFunc.transcendental_X
  have hX : ¬ ∃ c, (RatFunc.X : RatFunc (ZMod p)) = RatFunc.C c := by
    rintro ⟨c, hc⟩
    exact hT (hc ▸ isAlgebraic_ratFunc_C c)
  refine ⟨⟨{RatFunc.X}, ?_⟩, ⟨RatFunc.X, hT, RatFunc.isAlgebraic_adjoin_simple_X' _ hX⟩, ?_⟩
  · rw [Finset.coe_singleton]
    exact RatFunc.adjoin_X
  · intro a ha
    by_contra hn
    refine RatFunc.transcendental_of_ne_C a ?_ ha
    rintro ⟨c, rfl⟩
    exact hn ⟨c, rfl⟩

end G
end PadicSections
