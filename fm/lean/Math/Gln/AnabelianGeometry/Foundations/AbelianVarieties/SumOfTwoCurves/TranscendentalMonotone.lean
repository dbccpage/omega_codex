import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.SubfieldGeneration

noncomputable section

open Classical

namespace PadicSections.G.Mv

open scoped IntermediateField.algebraAdjoinAdjoin

theorem AlgebraicTranscendentalTransfer.mem_of_alg {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (L : IntermediateField K Ω) (hL : IsAlgClosed L) {a : Ω} (ha : IsAlgebraic L a) : a ∈ L := by
  obtain ⟨b, hb⟩ := PadicSections.G.TranscendenceExchange.mem_range_of_alg ha
  rw [← hb]; exact b.2

theorem AlgebraicTranscendentalTransfer.alg_down {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {M L : IntermediateField K Ω} (hML : M ≤ L) (halg : ∀ a ∈ L, IsAlgebraic M a) {x : Ω}
    (hx : IsAlgebraic L x) : IsAlgebraic M x := by
  let L' : IntermediateField M Ω := IntermediateField.extendScalars hML
  haveI : Algebra.IsAlgebraic M L' := ⟨fun a => by
    have h1 := halg a.1 a.2
    exact (isAlgebraic_algebraMap_iff (algebraMap L' Ω).injective).mp h1⟩
  have hx' : IsAlgebraic L' x := hx
  exact hx'.restrictScalars M

theorem AlgebraicTranscendentalTransfer.transc_up {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {M L : IntermediateField K Ω} (hML : M ≤ L) (halg : ∀ a ∈ L, IsAlgebraic M a) {x : Ω}
    (hx : Transcendental M x) : Transcendental L x :=
  fun h => hx (AlgebraicTranscendentalTransfer.alg_down hML halg h)

theorem AlgebraicTranscendentalTransfer.transc_down {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {M L : IntermediateField K Ω} (hML : M ≤ L) {x : Ω} (hx : Transcendental L x) :
    Transcendental M x := by
  intro h
  let L' : IntermediateField M Ω := IntermediateField.extendScalars hML
  apply hx
  have : IsAlgebraic L' x := h.extendScalars (algebraMap M L').injective
  exact this

end PadicSections.G.Mv
