import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AffineCurves.Defs

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ)

def InertiaLandsAtCusp : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) (a : ℕ) C, FiniteDimensional K X.F → X.S.Finite → Y.IsAdmissibleCurve p a → Cor p l X Y C →
  ∀ w i, w ≠ ⊤ → i ∈ X.G → HE.InertAt i w → (i, (1 : HE.GK K)) ∉ C → ∃ w', w' ≠ ⊤ ∧ ¬ Gd Y.F Y.S w' ∧ ∀ g ∈ X.G, HE.act g w = w →
    ∃ g', (g, g') ∈ C ∧ HE.act g' w' = w'

def EveryCuspIsHit : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) (a : ℕ) C, FiniteDimensional K X.F → X.S.Finite → Y.IsAdmissibleCurve p a → Cor p l X Y C →
  ∀ w', w' ≠ ⊤ → ¬ Gd Y.F Y.S w' → ∃ w i i' h, w ≠ ⊤ ∧ h ∈ Y.G ∧ HE.InertAt i w ∧ HE.InertAt i' (HE.act h w') ∧ (i, i') ∈ C ∧ i' ∉ GeometricProLKernelSet p l Y

def ThreeCuspsAboveOfHit : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) (a : ℕ) C, FiniteDimensional K X.F → X.S.Finite → Y.IsAdmissibleCurve p a → Cor p l X Y C →
  (∀ w', w' ≠ ⊤ → ¬ Gd Y.F Y.S w' → ∃ w i i' h, w ≠ ⊤ ∧ h ∈ Y.G ∧ HE.InertAt i w ∧ HE.InertAt i' (HE.act h w') ∧ (i, i') ∈ C ∧ i' ∉ GeometricProLKernelSet p l Y) →
  (3 : ℕ∞) ≤ {v | v ∈ X.S ∧ v ≠ ⊤}.encard

end AffineCurveCorrespondences
end G
end PadicSections
