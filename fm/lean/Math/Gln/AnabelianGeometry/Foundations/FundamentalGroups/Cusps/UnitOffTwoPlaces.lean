import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AffineCurves.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLQuotient.AdmissibleSubgroups

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ)

def ExistsUnitOffTwoPlaces : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (Y : Cv K) (a : ℕ) (w₁ w₃ : ValuationSubring (HE.Cl K)), Y.IsAdmissibleCurve p a → w₁ ≠ ⊤ → w₃ ≠ ⊤ →
  w₁.comap (algebraMap Y.F (HE.Cl K)) ≠ w₃.comap (algebraMap Y.F (HE.Cl K)) → ∃ f : HE.Cl K, f ∈ Y.F ∧ f ≠ 0 ∧
  (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → w.comap (algebraMap Y.F (HE.Cl K)) ≠ w₁.comap (algebraMap Y.F (HE.Cl K)) →
    w.comap (algebraMap Y.F (HE.Cl K)) ≠ w₃.comap (algebraMap Y.F (HE.Cl K)) → w.valuation f = 1) ∧ w₁.valuation f ≠ 1

def KummerCocycleTrivialOffSupport : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a : ℕ) (f : HE.Cl K) (w₁ : ValuationSubring (HE.Cl K)) (i : HE.GK K),
  Y.IsAdmissibleCurve p a → f ∈ Y.F → f ≠ 0 → (∀ w, Gd Y.F Y.S w → w.valuation f = 1) → w₁ ≠ ⊤ → w₁.valuation f ≠ 1 → i ∈ Y.G →
  HE.InertAt i w₁ → i ∉ GeometricProLKernelSet p l Y →
  ∃ (c : HE.GK K → HE.Cl K) (U : Subgroup (HE.GK K)), IsAdmissibleSubgroup p l Y U ∧ (∀ g h, c (g * h) = c g * g (c h)) ∧
    (∀ g ∈ U, c g = 1) ∧
    (∀ (w : ValuationSubring (HE.Cl K)) (j : HE.GK K), w ≠ ⊤ → w.valuation f = 1 → j ∈ Y.G → HE.act j w = w →
      (∀ x ∈ HE.kSet (K := K) p, j x = x) → c j = 1) ∧ c i ≠ 1

end AffineCurveCorrespondences
end G
end PadicSections
