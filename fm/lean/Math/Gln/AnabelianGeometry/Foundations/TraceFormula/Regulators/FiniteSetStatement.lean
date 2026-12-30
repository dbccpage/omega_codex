import Gln.AnabelianGeometry.Foundations.TraceFormula.Regulators.Statement

noncomputable section
namespace PadicSections
namespace G
namespace TowerRegulators

open B HR AffineCurveCorrespondences FermatCoverSystems RamifiedWittVectors EulerProductAndPowerSums Classical

def RegulatorsFiniteSet : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ Z y w a S (X Y : Cv (K0 p)) (aX aY r : ℕ) tX tY H E (z : ℤ_[p] →+* RamifiedWittVector p E (k0 p))
  (ζ : RamifiedWittVector p E (k0 p)), LiR p Z y a → TakesValueAt p w y (some 0) → some 0 ∈ S → S.Finite → X.IsAdmissibleCurve p aX → Y.IsAdmissibleCurve p aY → OvR p Z y S X (r := r) tX →
  OvR p Z y S Y (r := r) tY → Eis p E → 1 ≤ r → IsPrimitiveRoot ζ r → DnR p Z y w a H →
  (∀ h ∈ H, IsContinuousAdditiveOn₄ p Z h ∧ ∀ u v, TakesValueAt p u y v → v ∉ S → ∀ i ∈ Z, HE.InertAt i u → h i = 0) → (∀ h ∈ CharacterCoefficientSpan z H, LFunctionDivisionAllConstants p E ζ X Y tX tY h) →
  ∀ σ : G0 p, Ge p σ → (∀ g ∈ Z, g⁻¹ * σ * g ∈ X.G ⊓ Y.G) → ∀ b B, IsDecompositionCosetTransversal p Z w Y b B → ∃ b' B', IsDecompositionCosetTransversal p Z w X b' B' ∧
    (B'.card : RamifiedWittVector p E (k0 p)) * ∑ c ∈ B, tz ζ tY (c⁻¹ * σ * c) = B.card * ∑ c ∈ B', tz ζ tX (c⁻¹ * σ * c)

end TowerRegulators
end G
end PadicSections
