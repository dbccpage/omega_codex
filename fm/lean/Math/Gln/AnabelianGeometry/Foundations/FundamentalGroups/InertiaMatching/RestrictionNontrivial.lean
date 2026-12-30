import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaMatching.ApproximationReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaMatching.StabilizerMaximalIdeal

noncomputable section

namespace PadicSections
namespace G

theorem placeRestrictionProper_holds : PlaceRestrictionProper := by
  intro p l k L A _ _ _ _ _ _hp _hl _hlp hs W H _hH htop
  obtain ⟨-, -, -, -, hA, -⟩ := hs
  have hLM : Algebra.IsAlgebraic L (maximalProLExtension k L A l) :=
    ⟨fun x => (IntermediateField.isAlgebraic_iff).mpr (Algebra.IsAlgebraic.isAlgebraic _)⟩
  have hEM : Algebra.IsAlgebraic (fixedLayer H) (maximalProLExtension k L A l) :=
    Algebra.IsAlgebraic.tower_top (K := L) (fixedLayer H)
  have hsub : ((fixedLayer H : IntermediateField L (maximalProLExtension k L A l)) : Set (maximalProLExtension k L A l)) ⊆ W.1 := by
    intro x hx
    have : (⟨x, hx⟩ : fixedLayer H) ∈ W.1.comap (fixedLayer H).val.toRingHom := by rw [htop]; trivial
    exact this
  exact W.2.1 (sbResTop_holds L (maximalProLExtension k L A l) (fixedLayer H) W.1 hsub hEM)

end G
end PadicSections

end
