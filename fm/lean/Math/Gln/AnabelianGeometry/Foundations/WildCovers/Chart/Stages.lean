import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.Assembly
import Gln.AnabelianGeometry.Foundations.WildCovers.Frame.FormsAndChart

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

def ChartOverFormsHypotheses {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F)
    (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h) : Prop :=
  L0Good D ∧ B.Basis D.C.ta D.C.l D.C.ResidueIndexSet D.C.ζl ∧ B.FormsMatrixIntegralInvertible ∧ B.MatrixEntriesInCyclotomicExtClosure ∧ B.Cls ∧ B.ClsRed ∧
    B.Key ∧ B.TorsionFunctionsFixed D.C ∧ (∀ γ : D.C.Γ, D.C.IsIsom γ → B.MatrixEquivariant (D.C.act γ) (D.C.sE γ)) ∧
    B.DeckActsOnClasses D.C.ta

def ChartTiedToCurveExists₂ : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F)
    (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h), ChartOverFormsHypotheses D B →
    ∃ c : CurveChartData D.q D.C.E D.C.FZ D.C.h, c.x0 = D.C.xs 0 ∧
      c.t0 = D.C.t0 - algebraMap D.C.E D.C.FZ (D.C.tx 0) ∧ c.tt = D.C.tt - D.C.io (D.C.tx 0) ∧
      (c.d : ℤ) = 2 * D.C.G.genus - 2 ∧
      (∀ m, ∃ γ : D.C.Γ, D.C.IsIsom γ ∧ ∀ x : D.C.E, c.geo.ps m (D.C.io x) = D.C.io (D.C.sE γ x)) ∧
      (∃ bred Qred, ChartPlacesAreDiscCharts D.C c bred Qred) ∧ ChartCurveCompatibility c D.C.io B.et B.Pe ∧
      ChartSubfieldsTiedToCurve D.C c B.Pe B.tl ∧ FormNonvanishingAtReducedPoint D.C B.et B.Pe c.geo.e0 ∧
      BranchSeriesConverge c.geo ∧ BranchSimpleZeroAtCentre c.geo ∧ ConjugationIsIsometry c.geo ∧
      (∀ x : ℂ_[D.q], ‖x‖ ≤ 1 → ‖c.geo.ph x - x ^ D.q‖ < 1) ∧
      ∀ m : ℕ, (∃ M, c.geo.A m = 1 + ((D.q : ℤ_[D.q]) ^ m) • M) ∧ c.geo.A m ≠ 1 ∧
        (∀ x, ‖c.geo.ps m x‖ = ‖x‖) ∧
        ∀ x : ℚ_[D.q], c.geo.ps m (algebraMap ℚ_[D.q] ℂ_[D.q] x) = algebraMap ℚ_[D.q] ℂ_[D.q] x

def CoordinateIndependenceFromCurve : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F)
    (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h) (c : CurveChartData D.q D.C.E D.C.FZ D.C.h), ChartOverFormsHypotheses D B →
    (∃ bred Qred, ChartPlacesAreDiscCharts D.C c bred Qred) → ChartCurveCompatibility c D.C.io B.et B.Pe →
    BranchCoordinatesIndependent c.geo

def ScalarCriterionFromCurve : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F)
    (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h) (c : CurveChartData D.q D.C.E D.C.FZ D.C.h), ChartOverFormsHypotheses D B →
    (∃ bred Qred, ChartPlacesAreDiscCharts D.C c bred Qred) → ChartCurveCompatibility c D.C.io B.et B.Pe →
    BranchSeriesConverge c.geo → BranchScalarOfDependent c.geo

def BranchIndependenceFromCurve : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F)
    (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h) (c : CurveChartData D.q D.C.E D.C.FZ D.C.h), ChartOverFormsHypotheses D B →
    (∃ bred Qred, ChartPlacesAreDiscCharts D.C c bred Qred) → ChartCurveCompatibility c D.C.io B.et B.Pe →
    BranchSeriesConverge c.geo → BranchSimpleZeroAtCentre c.geo → ConjugationIsIsometry c.geo →
    (∀ x : ℂ_[D.q], ‖x‖ ≤ 1 → ‖c.geo.ph x - x ^ D.q‖ < 1) →
    ConjugateBranchesIndependent c.geo

theorem chartExistsOverForms_of_construction (hB : ChartTiedToCurveExists₂) (hC : CoordinateIndependenceFromCurve) (hE : ScalarCriterionFromCurve) (hGB : BranchIndependenceFromCurve) :
    ChartExistsOverForms := by
  intro K F _ _ _ _ D hIn B hBa hPe hPR hCl hCR hKey hDm hEq hTa
  have hH : ChartOverFormsHypotheses D B := ⟨hIn, hBa, hPe, hPR, hCl, hCR, hKey, hDm, hEq, hTa⟩
  obtain ⟨c, hx0, ht0, htt, hd, hγ, hDisc, hL, hb, hStar, hS, hZ, hPh, hph, hA⟩ := hB K F D B hH
  have hAct : IsometryActsOnBranches c.geo := isometryActsOnBranches_of_isometry c D.C.io B.Pe hL.2.1 hL.2.2.2.1 hL.2.2.2.2 hA
  exact ⟨c, hx0, ht0, htt, hd, hγ, hDisc, hL,
    ⟨hS, hZ, hAct, hPh, hC K F D B c hH hDisc hL, hE K F D B c hH hDisc hL hS,
      hGB K F D B c hH hDisc hL hS hZ hPh hph⟩, hb, hStar⟩

end Y
end PadicSections
