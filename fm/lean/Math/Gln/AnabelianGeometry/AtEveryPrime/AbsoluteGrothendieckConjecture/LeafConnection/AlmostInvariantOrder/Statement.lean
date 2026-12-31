import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantOrder.Statement

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.AlmostInvariantOrder
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable (p)

def LogarithmicDerivativeProjectionBoundAtEveryPrime : Prop := 2 ≤ p → ∀ (g m : ℕ) (G : GaussField₂ p g) (B : LatticeWithFormBasis G m) (Y : Gal G B.H0) (H : Subgroup Y.Γ) (C0 : ℝ),
    IsOpen (H : Set Y.Γ) → ∀ (r : Fin (m + 1) → ℝ) (ν : PS m G.CC → ℝ), Gen B.β r → IsMultiplicativeSpectralNorm B.β r ν →
    (∀ u ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ, ∀ i, ν (MvPowerSeries.pderiv (R := G.CC) i u) ≤ C0 * ν u) →
    (∀ u ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ, u ≠ 0 → 0 < ν u) ∧
    ∀ η : ℝ, 0 < η → ∃ H' : Subgroup Y.Γ, IsOpen (H' : Set Y.Γ) ∧ H' ≤ H ∧
    ∀ u ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ, ∀ v ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ, u ≠ 0 → v ≠ 0 → ∀ i : Fin (m + 1),
    ∃ gq kq : MvPolynomial (Fin (m + 1)) G.CC, (∀ I, MvPolynomial.coeff I gq ∈ Y.RestrictionKernelFixedSet H) ∧
      (∀ I, MvPolynomial.coeff I kq ∈ Y.RestrictionKernelFixedSet H) ∧ kq ≠ 0 ∧ polyGaussNorm₂ r gq ≤ (2 * C0 + 1) * polyGaussNorm₂ r kq ∧
      ∀ σ ∈ H', ∀ t : Fin B.h → ℤ_[p],
        polyGaussNorm₂ r (MvPolynomial.C (Y.ch σ (B.wt i)) * galoisTwistPolynomial Y B.wt σ gq * kq - gq * galoisTwistPolynomial Y B.wt σ kq
            + MvPolynomial.C (B.β i t) * kq * galoisTwistPolynomial Y B.wt σ kq) ≤
          max (2 * C0 * (ν (Y.act B.wt σ u * br B.β t * v - u * Y.act B.wt σ v) / (ν u * ν v))) η *
            (polyGaussNorm₂ r kq * polyGaussNorm₂ r (galoisTwistPolynomial Y B.wt σ kq))

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.AlmostInvariantOrder
