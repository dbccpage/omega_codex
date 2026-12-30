import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AffineCurves.Defs

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ)

def InertIffFixesPlaceAndConstants : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (g : HE.GK K) (w : ValuationSubring (HE.Cl K)), w ≠ ⊤ →
  (HE.InertAt g w ↔ HE.act g w = w ∧ ∀ c ∈ HE.kSet (K := K) p, g c = c)

def PlacesOverPlaceConjugate : Prop := ForallGlobalFunctionField fun _ _ _ _ K _ _ => ∀ (F : IntermediateField K (HE.Cl K)) (w₁ w₂ : ValuationSubring (HE.Cl K)), FiniteDimensional K F →
  w₁.comap (algebraMap F (HE.Cl K)) = w₂.comap (algebraMap F (HE.Cl K)) → ∃ h ∈ F.fixingSubgroup, HE.act h w₁ = w₂

def H6U : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (Y : Cv K) (a : ℕ) (w₁ w₂ : ValuationSubring (HE.Cl K)), Y.IsAdmissibleCurve p a → w₁ ≠ ⊤ → w₂ ≠ ⊤ →
  w₁.comap (algebraMap Y.F (HE.Cl K)) ≠ w₂.comap (algebraMap Y.F (HE.Cl K)) → ∃ f : HE.Cl K, f ∈ Y.F ∧ f ≠ 0 ∧
  (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → w.comap (algebraMap Y.F (HE.Cl K)) ≠ w₁.comap (algebraMap Y.F (HE.Cl K)) →
    w.comap (algebraMap Y.F (HE.Cl K)) ≠ w₂.comap (algebraMap Y.F (HE.Cl K)) → w.valuation f = 1) ∧
  ∃ w : ValuationSubring (HE.Cl K), w ≠ ⊤ ∧ w.valuation f ≠ 1

def H6K : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a : ℕ) (f : HE.Cl K), Y.IsAdmissibleCurve p a → f ∈ Y.F → f ≠ 0 →
  (∀ w, Gd Y.F Y.S w → w.valuation f = 1) → (∃ w : ValuationSubring (HE.Cl K), w ≠ ⊤ ∧ w.valuation f ≠ 1) →
  ∃ χ : ℕ → HE.GK K → HE.Cl K, (∀ e g h, χ e (g * h) = χ e g * g (χ e h)) ∧ (∀ e g, g ∈ Y.G → χ e g ^ l ^ e = 1) ∧
    (∀ e g, g ∈ GeometricProLKernelSet p l Y → χ e g = 1) ∧ (∀ e, ∃ U : Subgroup (HE.GK K), IsOpen (U : Set (HE.GK K)) ∧ ∀ g ∈ U, χ e g = 1) ∧
    (∀ e (w : ValuationSubring (HE.Cl K)) i, w ≠ ⊤ → w.valuation f = 1 → i ∈ Y.G → HE.InertAt i w → χ e i = 1) ∧
    ∀ U : Subgroup (HE.GK K), IsOpen (U : Set (HE.GK K)) → ∀ e₀ : ℕ, ∃ e h, h ∈ U ∧ h ∈ HE.barPart (K := K) p Y.G ∧ χ e h ^ l ^ e₀ ≠ 1

def H6V : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) (a : ℕ) C, FiniteDimensional K X.F → X.S.Finite → Y.IsAdmissibleCurve p a → Cor p l X Y C →
  ∃ e₀ : ℕ, ∀ (e : ℕ) (χ : HE.GK K → HE.Cl K), (∀ g h, χ (g * h) = χ g * g (χ h)) → (∀ g ∈ Y.G, χ g ^ l ^ e = 1) →
    (∀ g ∈ GeometricProLKernelSet p l Y, χ g = 1) → (∃ U : Subgroup (HE.GK K), IsOpen (U : Set (HE.GK K)) ∧ ∀ g ∈ U, χ g = 1) →
    (∀ (w : ValuationSubring (HE.Cl K)) i i', w ≠ ⊤ → i ∈ X.G → HE.InertAt i w → (i, i') ∈ C → χ i' = 1) →
    ∀ g g', g ∈ HE.barPart (K := K) p X.G → (g, g') ∈ C → χ g' ^ l ^ e₀ = 1

def ExistsCoverSplittingCusp : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a : ℕ) (w' : ValuationSubring (HE.Cl K)), Y.IsAdmissibleCurve p a → w' ≠ ⊤ → ¬ Gd Y.F Y.S w' →
  ∃ (Y' : Cv K) (a' : ℕ) (h₁ h₂ : HE.GK K), Y'.IsAdmissibleCurve p a' ∧ Y.F ≤ Y'.F ∧ GeometricProLKernelSet p l Y' = GeometricProLKernelSet p l Y ∧ (∀ w, Gd Y'.F Y'.S w ↔ Gd Y.F Y.S w) ∧
    h₁ ∈ Y.G ∧ h₂ ∈ Y.G ∧ (HE.act h₁ w').comap (algebraMap Y'.F (HE.Cl K)) ≠ (HE.act h₂ w').comap (algebraMap Y'.F (HE.Cl K))

end AffineCurveCorrespondences
end G
end PadicSections
