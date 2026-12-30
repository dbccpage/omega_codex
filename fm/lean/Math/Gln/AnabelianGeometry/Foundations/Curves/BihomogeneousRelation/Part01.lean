import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.Reduction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem funFieldTrdegOne_holds : PadicSections.G.FunFieldTrdegOne := by
  intro k K _ _ _ hF
  obtain ⟨x, hx, halg⟩ := hF.2.1
  have hind : AlgebraicIndependent k (fun _ : Unit => x) :=
    (algebraicIndependent_singleton_iff (x := fun _ : Unit => x) ()).mpr hx
  have hr : Set.range (fun _ : Unit => x) = {x} := Set.range_const
  have halg' : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (fun _ : Unit => x))) K := by
    rw [hr]
    exact (IntermediateField.isAlgebraic_adjoin_iff_top).mp halg
  have hb : IsTranscendenceBasis k (fun _ : Unit => x) :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hind, halg'⟩
  rw [← hb.cardinalMk_eq_trdeg]
  simp

end G
end PadicSections

end
