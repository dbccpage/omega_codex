import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.Statement

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots

def DecompositionGroupBasics : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → (∀ (M : IntermediateField K (HE.Cl K)) w', (∀ z ∈ M, z ∈ w ↔ z ∈ w') →
    ∃ τ ∈ M.fixingSubgroup, HE.act τ w' = w) ∧ (∀ g : HE.GK K, HE.InertAt g w ↔ HE.act g w = w ∧ ∀ c ∈ HE.kSet (K := K) p, g c = c) ∧
  (∀ x ∈ w, ∃ c ∈ HE.kSet (K := K) p, w.valuation (x - c) < 1) ∧ IsClosed {g : HE.GK K | HE.act g w = w} ∧ ∀ F : IntermediateField K (HE.Cl K), FiniteDimensional K F →
    (∃ u, IsUniformiserOfSubfield F.toSubfield w u) ∧ ∀ u, IsUniformiserOfSubfield F.toSubfield w u → IsUniformiserOfSubfield (Subfield.closure ((F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)) w u
def InertiaTransitiveOnRadicals : Prop := ForallGlobalFunctionField fun _ _ _ _ K _ _ => ∀ (F : IntermediateField K (HE.Cl K)) w (t ζ : HE.Cl K) (m : ℕ), FiniteDimensional K F → 1 ≤ m → IsUniformiserOfSubfield F.toSubfield w (t ^ m) → ζ ^ m = 1 →
  ∃ i ∈ F.fixingSubgroup, HE.InertAt i w ∧ i t = ζ * t
def WildInertiaIsPGroup : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (L : IntermediateField K (HE.Cl K)) w (π : HE.Cl K) (y : HE.GK K), FiniteDimensional K L → IsUniformiserOfSubfield L.toSubfield w π →
  (∀ z ∈ L, y z ∈ L) → HE.InertAt y w → w.valuation (y π / π - 1) < 1 → ∃ c : ℕ, y ^ p ^ c ∈ L.fixingSubgroup
def InertiaTransitivityReduction : Prop := DecompositionGroupBasics → InertiaTransitiveOnRadicals
def TameInertiaReduction : Prop := DecompositionGroupBasics → InertiaTransitiveOnRadicals → WildInertiaIsPGroup → TameLocalGroupStructure

end AffineCurveCorrespondences
end G
end PadicSections
