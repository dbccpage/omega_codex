import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AffineCurves.Defs

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

def UnramifiedCocycleBoundedOrder : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F →
  ∃ e₀ : ℕ, ∀ (e : ℕ) (ψ : HE.GK K → HE.Cl K), (∀ g ∈ X.G, ∀ h ∈ X.G, ψ (g * h) = ψ g * g (ψ h)) →
    (∀ g ∈ X.G, ψ g ^ l ^ e = 1) →
    (∃ U : Subgroup (HE.GK K), IsOpen (U : Set (HE.GK K)) ∧ ∀ g ∈ U, g ∈ X.G → ψ g = 1) →
    (∀ (w : ValuationSubring (HE.Cl K)) i, w ≠ ⊤ → i ∈ X.G → HE.InertAt i w → ψ i = 1) →
    ∀ g ∈ HE.barPart (K := K) p X.G, ψ g ^ l ^ e₀ = 1

end AffineCurveCorrespondences
end G
end PadicSections
