import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem exists_separating_transcendental₂ {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k]
    (hL : IsFunField k L) :
    ∃ x : L, Transcendental k x ∧ Algebra.IsSeparable (IntermediateField.adjoin k {x}) L := by
  have : Algebra.EssFiniteType k L := IntermediateField.fg_top_iff.1 hL.1
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k L
  obtain ⟨x0, hx0, halg⟩ := hL.2.1
  have hb0 : IsTranscendenceBasis k (fun _ : Unit => x0) := by
    refine (algebraicIndependent_unique_type_iff.2 hx0).isTranscendenceBasis_iff_isAlgebraic.2 ?_
    have hr : Set.range (fun _ : Unit => x0) = {x0} := Set.range_const
    rw [hr]
    exact (IntermediateField.isAlgebraic_adjoin_iff_top).1 halg
  have hc := hs.lift_cardinalMk_eq hb0
  simp only [Cardinal.mk_fintype, Fintype.card_unit, Nat.cast_one, Cardinal.lift_one,
    Cardinal.lift_natCast, Nat.cast_eq_one, Fintype.card_coe] at hc
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hc
  subst hx
  refine ⟨x, ?_, ?_⟩
  · have := hs.1
    exact (algebraicIndependent_unique_type_iff (ι := ({x} : Finset L))).1 this
  · have e : ((({x} : Finset L)) : Set L) = {x} := Finset.coe_singleton x
    rw [e] at hsep
    exact hsep

end G
end PadicSections
