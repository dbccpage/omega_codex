import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AffineCurves.Defs

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ)

def ThreeCuspsAboveOfLandsOfHit : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) (a : ℕ) C, FiniteDimensional K X.F → X.S.Finite → Y.IsAdmissibleCurve p a → Cor p l X Y C →
  (∀ w i, w ≠ ⊤ → i ∈ X.G → HE.InertAt i w → (i, (1 : HE.GK K)) ∉ C → ∃ w', w' ≠ ⊤ ∧ ¬ Gd Y.F Y.S w' ∧ ∀ g ∈ X.G, HE.act g w = w →
    ∃ g', (g, g') ∈ C ∧ HE.act g' w' = w') →
  (∀ w', w' ≠ ⊤ → ¬ Gd Y.F Y.S w' → ∃ w i i' h, w ≠ ⊤ ∧ h ∈ Y.G ∧ HE.InertAt i w ∧ HE.InertAt i' (HE.act h w') ∧ (i, i') ∈ C ∧ i' ∉ GeometricProLKernelSet p l Y) →
  (3 : ℕ∞) ≤ {v | v ∈ X.S ∧ v ≠ ⊤}.encard

def CuspInertiaMeetDecomposition : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a : ℕ), Y.IsAdmissibleCurve p a → ∀ (w₁ w₂ : ValuationSubring (HE.Cl K)) (i g : HE.GK K),
  w₁ ≠ ⊤ → w₂ ≠ ⊤ → ¬ Gd Y.F Y.S w₁ → ¬ Gd Y.F Y.S w₂ →
  w₁.comap (algebraMap Y.F (HE.Cl K)) ≠ w₂.comap (algebraMap Y.F (HE.Cl K)) → i ∈ Y.G → HE.InertAt i w₁ → g ∈ Y.G → HE.act g w₂ = w₂ →
  i⁻¹ * g ∈ GeometricProLKernelSet p l Y → i ∈ GeometricProLKernelSet p l Y

end AffineCurveCorrespondences
end G
end PadicSections
