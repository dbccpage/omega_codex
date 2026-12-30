import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MultiplicityOne.StrongMultiplicityOne

noncomputable section
namespace ProPGrothendieck.MultiplicityOne₅
open Topology MeasureTheory
def ForAllExtensionsWithHaarMeasure (T : ℕ → ℕ → (_ _ _ _ : Prop) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω Q E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (M : IntermediateField K Ω)
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] (g : ℕ) (a b : Fin g → Q) (h : Ge M →* Q) (j : Q →* E)
  (π : E →* (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω)), p ≠ 2 → Cv M ∅ → IsProPSurfaceGroup p a b → Continuous h → Function.Surjective h → h.ker = MaxProPUnramifiedKernel M ∅ p → Continuous j → Function.Injective j → Continuous π →
  Function.Surjective π → π.ker = j.range → ∀ [MeasurableSpace (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω)] [BorelSpace (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω)] (μ : Measure _) [μ.IsHaarMeasure],
  T p g ((∃ ι : algebraicClosure K Ω →+* _, Lc p ι) ∨ (⊤ : IntermediateField ℚ K).FG) (μ (closure {x | ∃ θ, CarriesOuterActionAt h j π θ x} \ {x | ∃ θ, CarriesOuterActionAt h j π θ x ∧ ∀ᶠ y in 𝓝 1, CarriesOuterActionAt h j π θ y}) = 0) (μ {x | ∃ θ, CarriesOuterActionAt h j π θ x} ≠ 0) (IsGroupOfFormOfCurve p M π)
def PositiveMeasureMultiplicityOne : Prop := ForAllExtensionsWithHaarMeasure fun _ _ l z u c => l → z ∧ (u ↔ c)
def PositiveMeasureBothCasesOccur : Prop := ∀ q r : ℕ, q.Prime → q ≠ 2 → 2 ≤ r → (¬ ForAllExtensionsWithHaarMeasure fun p g l _ u _ => p = q → g = r → l → ¬ u) ∧ ¬ ForAllExtensionsWithHaarMeasure fun p g l _ u _ => p = q → g = r → l → u
end ProPGrothendieck.MultiplicityOne₅
