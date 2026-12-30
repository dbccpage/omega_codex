import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.TranscendentalMonotone

noncomputable section

open Classical

namespace PadicSections.G.Mv

open scoped IntermediateField.algebraAdjoinAdjoin

theorem TranscendentalExchangeSymmetry.sym {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (k₀ M₂ L : IntermediateField K Ω) (x y : Ω) (hkM : k₀ ≤ M₂) (hxM : x ∈ M₂) (hkL : k₀ ≤ L)
    (hyL : y ∈ L) (hx : Transcendental k₀ x) (hy : Transcendental M₂ y)
    (hL : ∀ a ∈ L, IsAlgebraic (IntermediateField.adjoin k₀ {y}) a) : Transcendental L x := by
  intro hxL
  let L₁ : IntermediateField k₀ Ω := IntermediateField.extendScalars hkL
  let M₁ : IntermediateField k₀ Ω := IntermediateField.extendScalars hkM
  have hAL : IntermediateField.adjoin k₀ {y} ≤ L₁ := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact hyL
  have h1 : IsAlgebraic (IntermediateField.adjoin k₀ {y}) x :=
    AlgebraicTranscendentalTransfer.alg_down hAL (fun a ha => hL a ha) (show IsAlgebraic L₁ x from hxL)
  have h2 : IsAlgebraic (Algebra.adjoin k₀ {y}) x :=
    IntermediateField.isAlgebraic_adjoin_iff.mp h1
  have h3 : IsAlgebraic (Algebra.adjoin k₀ {x}) y := PadicSections.G.TranscendenceExchange.exch y x hx h2
  have h4 : IsAlgebraic (IntermediateField.adjoin k₀ {x}) y :=
    IntermediateField.isAlgebraic_adjoin_iff.mpr h3
  have hAM : IntermediateField.adjoin k₀ {x} ≤ M₁ := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact hxM
  exact AlgebraicTranscendentalTransfer.transc_down hAM (show Transcendental M₁ y from hy) h4

end PadicSections.G.Mv
