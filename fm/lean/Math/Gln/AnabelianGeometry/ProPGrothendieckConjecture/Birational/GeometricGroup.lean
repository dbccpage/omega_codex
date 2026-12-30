import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.FractionMapStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
def Bd.D (X : Bd) : Subgroup X.P := fixingSubgroup _ {z : X.T | IsAlgebraic ℤ z}
def IntertwinesConjugation {X Y : Bd} (z : X.D ≃ₜ* Y.D) (g : X.P) (h : Y.P) : Prop := ∀ u v : X.D, v.1 = g * u * g⁻¹ → (z v).1 = h * z u * h⁻¹
def GeometricIsoIsFieldIso : Prop := ∀ (X Y : Bd) (z : X.D ≃ₜ* Y.D) (U : OpenSubgroup X.P) (V : OpenSubgroup Y.P), X.HasOddPrimeBaseCondition → Y.HasOddPrimeBaseCondition → (∀ g ∈ U, ∃ h, IntertwinesConjugation z g h) → (∀ h ∈ V, ∃ g, IntertwinesConjugation z g h) →
  ∃ θ : X.T ≃+* Y.T, (∀ θ' : X.T ≃+* Y.T, (∀ (u : X.D) x, θ' (u.1 x) = (z u).1 (θ' x)) ↔ θ' = θ) ∧
    ∀ (t : X.T) (s : Y.T) (a : X.F = IntermediateField.adjoin X.L {t.1}) (b : Y.F = IntermediateField.adjoin Y.L {s.1}), HyperbolicCurves.IsThreePointSet t.1 (a ▸ X.C) → HyperbolicCurves.IsThreePointSet s.1 (b ▸ Y.C) →
      θ t ∈ ({s, 1 - s, s⁻¹, 1 - s⁻¹, (1 - s)⁻¹, (1 - s⁻¹)⁻¹} : Set Y.T)
def OfN : Prop := W0 → Z2 → GrothendieckOverSubPadicTowers → GeometricIsoIsFieldIso
end ProPGrothendieck.Birational₂
