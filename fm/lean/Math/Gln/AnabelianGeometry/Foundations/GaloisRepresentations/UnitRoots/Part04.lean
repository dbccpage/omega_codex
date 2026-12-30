import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.UnitRoots.KummerElement
import Gln.AnabelianGeometry.Foundations.Statements.Tripod.SmallImage

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences
namespace UnitRootSeriesOnCovers

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums StableImageTrace

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
variable (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) {s : ℕ}
def UnitRootPlaceSetExists : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ θ => ∀ X₀ : Cv K, FiniteDimensional K X₀.F → X₀.S.Finite → ∃ S₁ : Set (ValuationSubring X₀.F), S₁.Finite ∧ X₀.S ⊆ S₁ ∧
  ∀ (Y₀ X Y : Cv K) C₀ C a b y x₁ x₂ ρ V, Cor p l X₀ Y₀ C₀ → C ≤ C₀ → IsConstantFieldExtension₃ p X₀ a X → IsConstantFieldExtension₃ p Y₀ a Y → y ∈ Y₀.F → IsHighSystemFamily p l θ X Y C a b ![y] ![x₁] ![x₂] ρ V →
    (∃ a' α, IsUnitRootKummerElement₂ p l 𝒪 r₀ X a' (tr l (V 0)) α) ∧ ∀ a' α, IsUnitRootKummerElement₂ p l 𝒪 r₀ X a' (tr l (V 0)) α →
      (∀ g ∈ GeometricProLKernelSet p l X₀, (∀ f, l ^ b ∣ p ^ f - 1 → g (α ^ (2 * (p ^ f - 1))) = α ^ (2 * (p ^ f - 1))) ∧ ∀ γ ∈ X₀.G, g ((γ α / α) ^ 2) = (γ α / α) ^ 2) ∧
      ∀ w, Gd X₀.F S₁ w → ∀ i ∈ X₀.G, HE.InertAt i w → i (α ^ 2) = α ^ 2

end UnitRootSeriesOnCovers
end AffineCurveCorrespondences
end G
end PadicSections
