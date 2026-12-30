import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantStatements

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.AlmostInvariantOrder
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def galoisTwistPolynomial {g m : ℕ} {G : GaussField₂ p g} {H0 : Subgroup (padicInertiaSubgroup p)} (Y : Gal G H0) (w : Fin (m + 1) → ℤ)
    (σ : Y.Γ) (f : MvPolynomial (Fin (m + 1)) G.CC) : MvPolynomial (Fin (m + 1)) G.CC :=
  MvPolynomial.aeval (fun j => MvPolynomial.C (Y.ch σ (w j)) * MvPolynomial.X j)
    (MvPolynomial.map (MulSemiringAction.toRingHom Y.Γ G.CC σ) f)

def polyGaussNorm₂ {CC : Type} [NontriviallyNormedField CC] {m : ℕ} (r : Fin (m + 1) → ℝ)
    (f : MvPolynomial (Fin (m + 1)) CC) : ℝ :=
  polyradiusGaussNorm r (f : MvPowerSeries (Fin (m + 1)) CC)

variable (p)

def Pt_Cut : Prop := ∀ (g m : ℕ) (G : GaussField₂ p g) (H0 : Subgroup (padicInertiaSubgroup p)) (Y : Gal G H0) (H : Subgroup Y.Γ)
    (r : Fin (m + 1) → ℝ) (w : Fin (m + 1) → ℤ), IsOpen (H : Set Y.Γ) → (∀ j, 0 < r j ∧ ∃ t : G.CC, ‖t‖ = r j) →
    (∀ (σ : Y.Γ) (f : MvPolynomial (Fin (m + 1)) G.CC), polyGaussNorm₂ r (galoisTwistPolynomial Y w σ f) = polyGaussNorm₂ r f) ∧
    ∀ η : ℝ, 0 < η → ∃ H'' : Subgroup Y.Γ, IsOpen (H'' : Set Y.Γ) ∧
    ∀ k : MvPolynomial (Fin (m + 1)) G.CC, (∀ I, MvPolynomial.coeff I k ∈ Y.RestrictionKernelFixedSet H) → k ≠ 0 →
    ∃ P : Fin (m + 1) → G.CC, (∀ j, P j ∈ Y.RestrictionKernelFixedSet H) ∧ (∀ j, ‖P j‖ = r j) ∧
      0 < polyGaussNorm₂ r k ∧ ‖MvPolynomial.eval P k‖ = polyGaussNorm₂ r k ∧
      (∀ f : MvPolynomial (Fin (m + 1)) G.CC, ‖MvPolynomial.eval P f‖ ≤ polyGaussNorm₂ r f) ∧
      ∀ σ ∈ H'', ∀ f : MvPolynomial (Fin (m + 1)) G.CC,
        ‖σ • MvPolynomial.eval P f - MvPolynomial.eval P (galoisTwistPolynomial Y w σ f)‖ ≤ η * polyGaussNorm₂ r f

def Proj_Cut : Prop := 3 ≤ p → ∀ (g m : ℕ) (G : GaussField₂ p g) (B : LatticeWithFormBasis G m) (Y : Gal G B.H0) (H : Subgroup Y.Γ) (C0 : ℝ),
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
