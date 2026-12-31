import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.BigImageDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MultiplicityOne.MultiplierStatements

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves ProPGrothendieck.HyperbolicCurves.PrymTorelli ProPGrothendieck.MultiplicityOne₅
def ForAllBigImageActions (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (G : Type) [Group G] [TopologicalSpace G], (G →* MulAut Y.Q) → Prop) : Prop := CurveTowers.ForAllGeometricGroupMaps fun p _ _ _ _ Y _ _ => ∀ (G : Type) [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] (β : G →* MulAut Y.Q),
  (Continuous fun z : G × Y.Q => β z.1 z.2) → 7 ≤ Y.g → BigImageAtGeneralCharacters p β → NoLineKeepsTraces p β → T p Y G β
def ConjugateOnOneLayerOfEqualTraces : Prop := ForAllBigImageActions fun p _ Y G _ _ β => ∀ (α : G →* MulAut Y.Q) (x : G), (Continuous fun z : G × Y.Q => α z.1 z.2) → α x = β x → HasMultiplierOfInfiniteOrder (β x) →
  (∀ ψ : CharacterDisc p Y.Q, HyperbolicCurves.Tr ψ → ∀ m : ℤ, ∀ᶠ g in 𝓝 1, ψ.1 = ψ.1 ∘ β ((g * x) ^ m) → traceOnCocycles ψ (α ((g * x) ^ m)) = traceOnCocycles ψ (β ((g * x) ^ m))) → ∃ c ∈ closure (Subgroup.zpowers x : Set G), ∀ᶠ w in 𝓝 1, IsTrivialOnHoms p ⊤ ((β (c * w))⁻¹ * α w * β c)
def TracePreservingMapsFiniteOnForms : Prop := ForAllBigImageActions fun p _ Y _ _ _ β => ∃ F : Finset (MulAut Y.Q), ∀ φ : MulAut Y.Q, Continuous φ → (∀ ψ : CharacterDisc p Y.Q, HyperbolicCurves.Tr ψ → ∀ᶠ g in 𝓝 1, traceOnCocycles ψ (φ * β g * φ⁻¹) = traceOnCocycles ψ (β g)) → ∃ f ∈ F, IsTrivialOnHoms p ⊤ (f⁻¹ * φ)
end ProPGrothendieck.BigImage₂
