import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantStatements

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable (p)

def GaloisTheoryStatementAtEveryPrime : Prop := 2 ≤ p → ∀ (g : ℕ) (G : GaussField₂ p g) (H0 : Subgroup (padicInertiaSubgroup p)), 0 < g →
    IsOpen (H0 : Set (padicInertiaSubgroup p)) → Nonempty (Gal G H0)

def ConstantIndependentOfOpenSubgroupAtEveryPrime : Prop := 2 ≤ p → ∀ (H : Subgroup (padicInertiaSubgroup p)), IsOpen (H : Set (padicInertiaSubgroup p)) → ∀ (w : ℤ), w ≠ 0 →
    ∀ (r : ℕ) (ρ : H →* ((Fin r → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p]))), (∀ v, Continuous fun σ : H => ρ σ v) →
    ∃ cT : ℝ, ∀ U : Subgroup (padicInertiaSubgroup p), IsOpen (U : Set (padicInertiaSubgroup p)) → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ (o : ℂ_[p]) (ε : ℝ), (∀ σ : H, (σ : padicInertiaSubgroup p) ∈ U → (∀ v, ρ σ v - v ∈ pA p r ν) →
        ‖chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) →
        ‖chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ^ w * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • o - o‖ ≤ ε) →
      ‖o‖ ≤ (p : ℝ) ^ ((ν : ℝ) + cT) * ε

def AlmostInvariantLowLevelBoundAtEveryPrime : Prop := 2 ≤ p → ∀ (g m : ℕ) (G : GaussField₂ p g) (B : LatticeWithFormBasis G m) (Y : Gal G B.H0) (H : Subgroup Y.Γ) (C0 : ℝ),
    IsOpen (H : Set Y.Γ) → ∃ cR : ℝ, 1 ≤ cR ∧ ∀ (r : Fin (m + 1) → ℝ) (ν : PS m G.CC → ℝ), Gen B.β r → IsMultiplicativeSpectralNorm B.β r ν →
    (∀ u ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ, ∀ i, ν (MvPowerSeries.pderiv (R := G.CC) i u) ≤ C0 * ν u) →
    ∃ ν1 : ℕ, ∀ (k j : ℕ) (a : Fin B.h → ℤ_[p]), j + ν1 ≤ k → a ∉ pA p B.h (j + 1) →
      ∀ u ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ, ∀ v ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ, v ≠ 0 → ∀ ε : ℝ,
      (∀ σ ∈ H, ∀ t, B.ac Y σ a - a = (p : ℤ_[p]) ^ k • t →
        ν (Y.act B.wt σ u * br B.β t * v - u * Y.act B.wt σ v) ≤ ε * ν v ^ 2) → ν u ≤ cR * ε * ν v

def AlmostInvariantFromLowLevelAtEveryPrime : Prop := 2 ≤ p → ∀ (g m : ℕ) (G : GaussField₂ p g) (B : LatticeWithFormBasis G m) (Y : Gal G B.H0) (H : Subgroup Y.Γ),
    IsOpen (H : Set Y.Γ) → ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ e : ℕ, ∀ r, GenericAtAllScales B.β r → ∃ n1 : ℕ,
    ∀ (t t' : ℕ) (ν : PS m G.CC → ℝ) (κ : G.CC), t ≤ t' → IsMultiplicativeSpectralNorm B.β (pr p (n1 + t' : ℕ) r) ν → κ ≠ 0 →
    ∀ x ∈ CharacterSumFunctions B.β Set.univ (pr p (n1 + t' : ℕ) r), ∀ y ∈ CharacterSumFunctions B.β Set.univ (pr p (n1 + t' : ℕ) r), y ≠ 0 →
      ν x ≤ ‖κ‖ * ν y →
      (∀ σ ∈ H, ν (Y.act B.wt σ x * y - x * Y.act B.wt σ y) ≤ ε * ‖κ‖ * ν y ^ 2) →
      ∃ x0 ∈ GroupRingImage₂ B.β Set.univ Set.univ, ∃ y0 ∈ GroupRingImage₂ B.β Set.univ Set.univ, y0 ≠ 0 ∧
        ν (x ^ p ^ e * sc p t y0 - MvPowerSeries.C (κ ^ p ^ e) * y ^ p ^ e * sc p t x0) ≤
          (p : ℝ)⁻¹ * (‖κ‖ * ν y) ^ p ^ e * ν (sc p t y0)

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent
