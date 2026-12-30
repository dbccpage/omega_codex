import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.GroupStatements

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries ProPGrothendieck.SO.F ProPGrothendieck.SO.P
open ProPGrothendieck.HyperbolicCurves (lg)
section
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} (s : MulAut Y.Q) (U : Subgroup Y.Q) (c : ℕ) (φ : ℂ_[p] →+ ℝ)
def IsLowDegreeFunction (f : Y.Q → ℂ_[p]) : Prop := Continuous f ∧ (∀ y ∉ U, f y = 0) ∧ f 1 = 0 ∧ ∀ l : List Y.Q, l.length = c → (∀ y ∈ l, y ∈ U) → SurfaceGroupOuterActions.IteratedDifference₂ l f = 0
def HighWeightSpan (r : ℝ) : Submodule ℂ_[p] (Y.Q → ℂ_[p]) := .span _ {f | IsLowDegreeFunction U c f ∧ ∃ ω, r ≤ φ ω ∧ HasGeneralizedWeight s ω f}
def CoproductMapsInto (H V : Set (Y.Q → ℂ_[p])) : Prop := ∀ f ∈ V, (fun z : U × U => f (z.1 * z.2) - f z.1 - f z.2) ∈ Submodule.span ℂ_[p] {F | ∃ h ∈ H, ∃ v ∈ V, F = fun z : U × U => h z.1 * v z.2}
end
def HighCochainsStayHigh : Prop := ForallGroupMultiplierLayer fun p _ Y G s _ _ U => ∀ (φ : ℂ_[p] →+ ℝ) c r (H V : Set (Y.Q → ℂ_[p])), GeneratorWeightsBelowDegree G s U c (φ · ≤ 1) → (∀ t ∈ G, ∀ β l, SurfaceGroupOuterActions.C.IsZeroExtendedHom U l → HasGeneralizedWeight s β l → lg t l ≠ 0 → 2 ≤ φ β ∧ φ β < r) → H ⊆ HighWeightSpan s U c φ 1 → V ⊆ HighWeightSpan s U c φ r →
  CoproductMapsInto U H H → CoproductMapsInto U H V → (∀ h ∈ H, ∀ y z : U, h (y * z) = h (z * y)) → ∀ t ∈ G, ∀ f ∈ V, ∀ a b : U →₀ ℂ_[p], (∀ g ∈ HighWeightSpan s U c φ r, (a.sum fun y u => u * g y) = 0 ∧ (b.sum fun y u => u * g y) = 0) →
    (a.sum fun y u => b.sum fun z v => u * v * (lg t f (y * z) - lg t f (z * y))) = 0
def PairDefectNilpotent : Prop := ForallGroupMultiplierLayer fun p _ _ G s _ _ U => ∀ t α β x a, α ≠ 0 → Tq G s U t α β x a → ∃ N, ∀ c : ℕ → U → PolynomialPowerSeries ℂ_[p]⟦X⟧, c 0 ∈ PlaneCocycles (PlaneCharacter x a (1 : U →* _)) → (∀ i, ActsOnCoefficients (ad (.single s 1) (.single t 1) α β 1) (c i) (c (i + 1))) → c N = 0
def OfF : Prop := HighCochainsStayHigh → PairDefectNilpotent → StablePieceAtOne
end ProPGrothendieck.SO.A.U
