import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open NumberField Filter

def Extension.IsCurveAtOnePlace {K : Type} [Field K] [NumberField K] (X : Extension K) : Prop :=
  ∃ (v : Place K) (k : Type) (_ : Field k) (_ : Algebra K k) (_ : Algebra (v.adicCompletion K) k),
    IsScalarTower K (v.adicCompletion K) k ∧ FiniteDimensional (v.adicCompletion K) k ∧
      X.IsCurveOver k

def LawWithoutRamification : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
    [X.IsCurve, ∀ᶠ v : Place K in cofinite, X.IsCurveOver (v.adicCompletion K),
      (∀ᶠ v in cofinite, X.WeightsAt v) ∧
        ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), ∀ (Y : X.Level) (V : Y.Layer ℓ), ¬ HasCoinvariants V.ρ].TFAE

def OnePlaceCriterion : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (g n : ℕ) (a b : Fin g → X.Δ)
    (c : Fin n → X.Δ), 2 < 2 * g + n → IsSurfacePresentation a b c →
    ((∃ C, (X.withCusps C).IsCurve) ↔ X.IsHodgeTate ∧ ∃ C, (X.withCusps C).IsCurveAtOnePlace)

def SmoothOrNodal : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime], X.IsHyperbolic →
    X.IsHodgeTate → p ≠ 2 → X.HodgeTateAt p → X.HasWeightOneAt p →
    (X.IsCurve ↔ ¬ X.IsNodalCurve) ∧ (X.IsCurve ↔ ¬ X.HasFiniteOrbit)

def HodgeTateComplements : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (g n : ℕ), 2 < 2 * g + n → X.HasType g n →
    (∀ R : OpenSubgroup X.E, ∃ Y : (X.withCusps ∅).Level, Y.R = R ∧
      ∀ (p : ℕ) [Fact p.Prime], Nonempty (Y.Layer p)) ∧
    (X.IsCurve → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → X.HodgeTateAt p ∧ X.HasWeightOneAt p)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
