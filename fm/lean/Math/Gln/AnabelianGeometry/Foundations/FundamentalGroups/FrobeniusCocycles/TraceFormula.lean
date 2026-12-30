import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.PermutationZetaFunctions
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.NoCuspsTraceFormula

namespace PadicSections
namespace G
namespace Kal
open B MultiplicityOne₂ FrattiniFrame Matrix

def CocycleTraceFormula : Prop := ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (Q : ℕ) (ph : twT C.k C.L C.A l ∅ ≃+* twT C.k C.L C.A l ∅), twHypS (∅ : Set (HPlace C.k C.L)) → twFrob Q ph →
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (al : towerGaloisGroup₂ C.k C.L C.A l ∅ ≃ₜ* F) (φ : MulAut F), (∀ s s', twIsConj ph s s' → al s' = φ (al s)) →
  ∀ g (x : J g → F) ab, IsSurfacePresentation₂ l x ab → ∀ t, (∀ f, t.1 (ab (φ f)) = t.1 (ab f)) → ∀ T : TwistedContinuousCocycles₂ ab t →ₗ[Kb l] TwistedContinuousCocycles₂ ab t,
    (∀ z f, (T z).1 (φ f) = z.1 f) → ∀ (W : HPlace C.k C.L → towerPlace C.k C.L C.A l ∅) (γ : HPlace C.k C.L → towerGaloisGroup₂ C.k C.L C.A l ∅),
    (∀ y, CurveTraceFormula.phFix ph y → CurveTraceFormula.lies (W y) y ∧ CurveTraceFormula.keeps ph (γ y) (W y)) →
    ∑ᶠ y ∈ {y | CurveTraceFormula.phFix ph y}, t.1 (ab (al (γ y))) = Q * (1 - LinearMap.trace _ _ T) + if t = 1 then 1 else 0
def PresentationGenusEqGenus : Prop := ∀ (l : ℕ) [Fact l.Prime] (C : Cv l), twHypS (∅ : Set (HPlace C.k C.L)) → ∀ g (x : J g → towerGaloisGroup₂ C.k C.L C.A l ∅) ab, IsSurfacePresentation₂ l x ab → IsGenus C.k C.L g
def CocycleTraceFormulaReduction : Prop := TwistedCocycleSpaceProperty → LefschetzNoCusps → CocycleTraceFormula
def FrobeniusActionDeterminantReduction : Prop := WeilWeightProperties → TwistedCocycleSpaceProperty → FrobeniusActionClosureProperties → FrobeniusActionOnCocycles → PresentationGenusEqGenus → CocycleTraceFormula → PermutationZetaEulerProduct → MatrixTraceNewtonIdentities → TowerFrobeniusReciprocity → TopCoefficientDivisible → FrobeniusActionDeterminant

end Kal
end G
end PadicSections
