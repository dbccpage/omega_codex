import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.LowDegreeStatements

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries ProPGrothendieck.SO.F ProPGrothendieck.SO.P
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg)
open scoped Classical
def DualSumRows : Prop := ForallInfiniteMultiplierWeights fun p _ Y G s U φ e κ => ∀ (k : ℕ) t x a E h (z : Fin h ⊕ Fin h → U) (χ : U →* IR.SurfacePowerSeriesRing p h), k ≠ 0 → e = (k + 2) * κ → OnlyWeightsMoveOn G s κ (Set.Icc 2 (k + 1)) U → Tq G s U t κ (2 * κ) x a → E = PlaneCharacter x a (1 : U →* _) → IR.IsUniversalSurfaceCharacter z χ →
  ∀ (J L : Type) [Fintype J] [Fintype L] (c : J → U → PolynomialPowerSeries ℂ_[p]⟦X⟧) (ν : J → ℂ_[p]) (u : L → Y.Q → ℂ_[p]) (ω : L → ℂ_[p]) (N : ℕ),
    (∀ b, c b ∈ PlaneCocycles E ∧ ActsOnCoefficients (lg s) (c b) (D0 κ (2 * κ) ∘ c b - ν b • c b) ∧ φ e ≤ φ (-ν b)) → (∀ a, IsZeroExtendedHom U (u a) ∧ HasGeneralizedWeight s (ω a) (u a) ∧ φ (ω a) < φ e) → LinearIndependent ℂ_[p] u →
    ∃ Λ : L → Fin h ⊕ Fin h → PolynomialPowerSeries ℂ_[p]⟦X⟧, (∀ a n i, cf 0 (n + 1) 0 (Λ a i) = 0) ∧ (∀ a a', ∑ i, cf 0 0 0 (Λ a i) * u a' (z i) = if a = a' then 1 else 0) ∧ (∀ a b, HasOrderAtLeast N (∑ i, Λ a i * c b (z i))) ∧
      ∀ b d, d ∈ PlaneCocycles E → ActsOnCoefficients (lg t) (c b) ((fun y => X * dw (c b y)) - d) → ∀ a a', HasOrderAtLeast N ((∑ i, Λ a i * (E (z i) - 1)) * (∑ i, Λ a' i * d (z i)) - (∑ i, Λ a' i * (E (z i) - 1)) * ∑ i, Λ a i * d (z i))
end ProPGrothendieck.SO.A.U
