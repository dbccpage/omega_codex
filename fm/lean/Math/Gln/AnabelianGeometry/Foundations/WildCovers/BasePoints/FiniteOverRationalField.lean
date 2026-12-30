import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

universe u

namespace PadicSections
namespace Y

theorem Fin_fd {k F : Type u} [Field k] [Field F] [Algebra k F]
    (hF : PadicSections.B.IsFunField k F) {x : F} (hx : Transcendental k x) :
    FiniteDimensional (IntermediateField.adjoin k ({x} : Set F)) F := by
  obtain ⟨hfg, ⟨x0, hx0, halg⟩, -⟩ := hF
  have hb0 : IsTranscendenceBasis k (fun _ : PUnit.{u+1} => x0) := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_unique_type_iff.2 hx0, ?_⟩
    rw [Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact halg
  have hb : IsTranscendenceBasis k (fun _ : PUnit.{u+1} => x) := by
    refine AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite
      (algebraicIndependent_unique_type_iff.2 hx) ?_
    rw [← hb0.cardinalMk_eq_trdeg]
  have halg' := hb.isAlgebraic_field
  rw [Set.range_const] at halg'
  set K := IntermediateField.adjoin k ({x} : Set F)
  obtain ⟨S, hS⟩ := hfg
  have hS' : IntermediateField.adjoin K (S : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    have ha : a ∈ IntermediateField.adjoin k (S : Set F) := by rw [hS]; trivial
    have hle : IntermediateField.adjoin k (S : Set F) ≤
        (IntermediateField.adjoin K (S : Set F)).restrictScalars k :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin K (S : Set F))
    exact hle ha
  have hfd : FiniteDimensional K (IntermediateField.adjoin K (S : Set F)) :=
    IntermediateField.finiteDimensional_adjoin
      (fun a _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) a).isIntegral)
  rw [hS'] at hfd
  exact (IntermediateField.topEquiv (F := K) (E := F)).toLinearEquiv.finiteDimensional

end Y
end PadicSections
