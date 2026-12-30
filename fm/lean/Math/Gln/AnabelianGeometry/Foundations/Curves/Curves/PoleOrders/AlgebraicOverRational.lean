import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PoleOrders.Statements

universe u

namespace PadicSections
namespace V

open B

theorem algebraicOverTranscendental_holds : AlgebraicOverTranscendental.{u} := by
  intro L _ FL _ _ hF a ha
  obtain ⟨-, ⟨x, hx, halg⟩, -⟩ := hF
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin L {x}) FL :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
  have htb : IsTranscendenceBasis L (fun _ : PUnit.{u+1} => x) := by
    refine (algebraicIndependent_unique_type_iff.2 hx).isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [Set.range_const]; exact h1
  have hta : IsTranscendenceBasis L (fun _ : PUnit.{u+1} => a) :=
    (algebraicIndependent_unique_type_iff.2 ha).isTranscendenceBasis_of_trdeg_le_of_finite
      htb.cardinalMk_eq_trdeg.symm.le
  have h2 := hta.isAlgebraic_field
  rw [Set.range_const] at h2
  exact h2

end V
end PadicSections
