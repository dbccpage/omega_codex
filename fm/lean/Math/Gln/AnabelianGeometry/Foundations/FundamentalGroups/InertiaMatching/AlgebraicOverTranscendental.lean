import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaMatching.ResidueActionReduction

noncomputable section

namespace PadicSections
namespace G

open Cardinal

theorem algebraicOverTranscendentalSubfield_holds : AlgebraicOverTranscendentalSubfield := by
  intro k L M _ _ _ _ _ _ _ hF hLM a ha
  obtain ⟨-, ⟨x, -, hxL⟩, -⟩ := hF
  have hL : Algebra.trdeg k L ≤ 1 := by
    have : Algebra.IsAlgebraic (Algebra.adjoin k ({x} : Set L)) L :=
      IntermediateField.isAlgebraic_adjoin_iff_top.1 hxL
    have h := Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({x} : Set L)
    simpa using h
  have hLM0 : Algebra.trdeg L M = 0 := trdeg_eq_zero
  have hM : Algebra.trdeg k M ≤ 1 := by
    rw [← trdeg_add_eq k L (A := M), hLM0, add_zero]
    exact hL
  have hb : IsTranscendenceBasis k (fun _ : Unit => a) :=
    AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite (algebraicIndependent_unique_type_iff.2 ha)
      (by simpa using hM)
  have h2 := hb.isAlgebraic
  rw [Set.range_const] at h2
  exact IntermediateField.isAlgebraic_adjoin_iff_top.2 h2

end G
end PadicSections

end
