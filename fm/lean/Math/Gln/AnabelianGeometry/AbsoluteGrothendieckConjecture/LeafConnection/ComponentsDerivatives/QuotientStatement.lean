import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantStatements

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.De
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0

variable (p : ℕ) [Fact p.Prime]

def quotientCoefficientGenerators {g m : ℕ} {G : GaussField₂ p g} (B : LatticeWithFormBasis G m) (k0 : Fin g) : Set G.CC :=
  Set.range G.io ∪ G.θ '' {k | k = k0 ∨ B.c k = 0}

def ThetaApproxByQuotient : Prop := ∀ (g m : ℕ) (G : GaussField₂ p g) (B : LatticeWithFormBasis G m) (k0 : Fin g), B.c k0 ≠ 0 →
    ∀ (r : Fin (m + 1) → ℝ) (ν : PS m G.CC → ℝ), Gen B.β r → IsMultiplicativeSpectralNorm B.β r ν →
    ∀ (k : ℕ) (j : Fin g) (ε : ℝ), 0 < ε →
      ∃ v ∈ GroupRingImage₂ B.β (quotientCoefficientGenerators p B k0) (pA p B.h k), ∃ w ∈ GroupRingImage₂ B.β (quotientCoefficientGenerators p B k0) (pA p B.h k),
        0 < ν v ∧ ν (MvPowerSeries.C (G.θ j) * v - w) ≤ ε * ν v

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.De
