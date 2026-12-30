import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Hypotheses

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O
open IntermediateField IntermediateField.algebraAdjoinAdjoin in
theorem finiteOverTranscendentalUnconditional_holds (q : ℕ) : FiniteOverTranscendentalUnconditional.{u} q := by
  intro k F _ _ _ _ _ hq hF a ha
  obtain ⟨hfg, ⟨x, hx, hxa⟩, -⟩ := hF
  have hr : ∀ y : F, Set.range ![y] = {y} := fun y => by simp
  have hbx : IsTranscendenceBasis k ![x] := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_iff_transcendental.mpr hx, ?_⟩
    rw [hr]
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin k {x}) (IntermediateField.adjoin k {x}) F
  have htr : Algebra.trdeg k F = 1 := by
    have h := hbx.lift_cardinalMk_eq_trdeg
    simpa [eq_comm] using h
  have hba : IsTranscendenceBasis k ![a] :=
    (algebraicIndependent_iff_transcendental.mpr ha).isTranscendenceBasis_of_lift_trdeg_le_of_finite
      (by rw [htr]; simp)
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k {a}) F := by
    have := hba.isAlgebraic_field; rwa [hr] at this
  obtain ⟨S, hS, hSe⟩ := fg_def.mp hfg
  have htop : IntermediateField.adjoin (IntermediateField.adjoin k {a}) S = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin k S := by rw [hSe]; trivial
    have hle : IntermediateField.adjoin k S ≤
        (IntermediateField.adjoin (IntermediateField.adjoin k {a}) S).restrictScalars k :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin _ S)
    exact hle hz
  have : Finite S := hS.to_subtype
  have hfd := IntermediateField.finiteDimensional_adjoin (K := IntermediateField.adjoin k {a}) (S := S)
    fun y _ => (halg.isAlgebraic y).isIntegral
  rw [htop] at hfd
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

end Z
end PadicSections
