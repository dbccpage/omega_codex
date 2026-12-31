import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.Defs

noncomputable section

namespace PadicSections
namespace G

open B

def PointClassEquivalenceOnPoints : Prop :=
  ∀ (k₁ F : Type) [Field k₁] [Field F] [Algebra k₁ F] (p : ℕ) (O : ValuationSubring k₁) (z : F),
    GrdSet (k₁ := k₁) p z →
    (∀ u ∈ pointsBelowGaussRings O z, samePointClass O z u u) ∧
    (∀ u u', samePointClass O z u u' → samePointClass O z u' u) ∧
    (∀ u ∈ pointsBelowGaussRings O z, ∀ u' ∈ pointsBelowGaussRings O z, ∀ u'' ∈ pointsBelowGaussRings O z,
      samePointClass O z u u' → samePointClass O z u' u'' → samePointClass O z u u'') ∧
    (∀ u W W', GrdGauss O z W → GrdGauss O z W' → u < W → u < W' → W = W') ∧
    ∀ u ∈ pointsBelowGaussRings O z, {u' | u' ∈ pointsBelowGaussRings O z ∧ samePointClass O z u u'}.Finite

end G
end PadicSections
