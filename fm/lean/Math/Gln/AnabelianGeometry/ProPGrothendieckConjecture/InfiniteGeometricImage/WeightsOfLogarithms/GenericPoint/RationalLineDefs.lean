import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GenericPoint.TwistedDifference

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries ProPGrothendieck.SO.P ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
def GLi : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (U : Subgroup Q) h (z : Fin h ⊕ Fin h → U) (χ : U →* SurfacePowerSeriesRing p h)
    (x : Q → ℚ_[p]) (x' : Q → ℂ_[p]), p ≠ 2 → ProP p Q → IsUniversalSurfaceCharacter z χ → x' = algebraMap _ ℂ_[p] ∘ x → IsZeroExtendedHom U x' → x' ≠ 0 → ∃ π : SurfacePowerSeriesRing p h →+* MvPowerSeries Unit ℤ_[p], Continuous π ∧
  ∀ η ∈ FiniteOrderCharacters₂ p (Multiplicative (Unit → ℤ_[p])), ∃ (t : U →* ℂ_[p]) (ε : MvPowerSeries Unit ℤ_[p] →+* ℂ_[p]⟦X⟧), t ∈ FiniteOrderCharacters₂ p U ∧ (∀ y : U, x' y = 0 → t y = 1) ∧ (η (.ofAdd (Pi.single () 1)) ≠ 1 → t ≠ 1) ∧ Continuous ε ∧
    1 + constantCoeff (ε (MvPowerSeries.X ())) = η (.ofAdd (Pi.single () 1)) ∧ ∀ y, ε (π (χ y)) = t y • rescale (x' y) (exp ℂ_[p])
def GWn : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (U : Subgroup Q) (θ d : MulAut Q →₀ ℂ_[p]) (x : Q → ℂ_[p]), WeightOneNearLine θ d U x 1 → ∃ m, ∀ t ∈ FiniteOrderCharacters₂ p U, (∀ y : U, x y = 0 → t y = 1) →
  ∀ Ψ : U →* ℂ_[p]⟦X⟧, (∀ y, Ψ y = t y • rescale (x y) (exp ℂ_[p])) → ∀ c ∈ ContinuousTwistedCocycles Ψ, ∀ i, ∀ y ∈ commutator U, ad θ d 0 1 (m + 1) (lec c i) y = 0
def GTr : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (U : Subgroup Q) (d : MulAut Q →₀ ℂ_[p]) (x : Q → ℂ_[p]) (t : U →* ℂ_[p]) (Ψ : U →* ℂ_[p]⟦X⟧), (∀ y, Ψ y = t y • rescale (x y) (exp ℂ_[p])) →
  ∀ b ∈ ContinuousTwistedCocycles Ψ, ∀ F : ℂ_[p]⟦X⟧, (∀ i (y : U), coeff i (F * (Ψ y - 1)) = lw d (lec b i) y) → ∃ b' ∈ PlaneCocycles (PlaneCharacter x 0 t), ∃ f : PolynomialPowerSeries ℂ_[p]⟦X⟧, (∀ y, cf 0 0 0 (b' y) = constantCoeff (b y)) ∧ ActsOnCoefficients (lw d) b' (f • (PlaneCharacter x 0 t - 1))
end ProPGrothendieck.SO.F
