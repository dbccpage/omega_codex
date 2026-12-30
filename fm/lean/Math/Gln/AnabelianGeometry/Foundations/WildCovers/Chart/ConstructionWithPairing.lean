import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.Construction
import Gln.AnabelianGeometry.Foundations.WildCovers.Frame.NewFormsAndChart
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HolomorphicForms.WeilPairing
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HolomorphicForms.IsometryStability
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HolomorphicForms.SubgroupStability

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B PadicSections.O

def ChartHypothesesNewForms {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F)
    (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h) : Prop :=
  ChartOverFormsHypotheses D B ∧ PadicSections.K.ClassesLieInEigenpart D B

def IsChartTiedToCurve {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F)
    (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h) (c : CurveChartData D.q D.C.E D.C.FZ D.C.h) : Prop :=
  c.x0 = D.C.xs 0 ∧ c.t0 = D.C.t0 - algebraMap D.C.E D.C.FZ (D.C.tx 0) ∧
    c.tt = D.C.tt - D.C.io (D.C.tx 0) ∧ (c.d : ℤ) = 2 * D.C.G.genus - 2 ∧
    (∀ m, ∃ γ : D.C.Γ, D.C.IsIsom γ ∧ (∀ x : D.C.E, c.geo.ps m (D.C.io x) = D.C.io (D.C.sE γ x)) ∧
      ∀ j k, (D.C.act γ).σ (B.ea j k) = B.ea j k ∧ (D.C.act γ).σ (B.eb j k) = B.eb j k) ∧
    (∃ bred Qred, ChartPlacesAreDiscCharts D.C c bred Qred) ∧ ChartCurveCompatibility c D.C.io B.et B.Pe ∧
    FormNonvanishingAtReducedPoint D.C B.et B.Pe c.geo.e0 ∧ BranchSeriesConverge c.geo ∧ BranchSimpleZeroAtCentre c.geo ∧ ConjugationIsIsometry c.geo ∧
    (∀ x : ℂ_[D.q], ‖x‖ ≤ 1 → ‖c.geo.ph x - x ^ D.q‖ < 1) ∧
    ∀ m : ℕ, (∃ M, c.geo.A m = 1 + ((D.q : ℤ_[D.q]) ^ m) • M) ∧ c.geo.A m ≠ 1 ∧
      (∀ x, ‖c.geo.ps m x‖ = ‖x‖) ∧
      ∀ x : ℚ_[D.q], c.geo.ps m (algebraMap ℚ_[D.q] ℂ_[D.q] x) = algebraMap ℚ_[D.q] ℂ_[D.q] x

def ReducedFormsExpandOnDiscs {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F)
    (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h) (c : CurveChartData D.q D.C.E D.C.FZ D.C.h)
    (bred : Fin c.d → HPlace (IsLocalRing.ResidueField ((PadicComplexInt D.q).comap D.C.io)) D.C.Fb) :
    Prop :=
  (∀ i, ∃ ex : D.C.G.discRing2 (bred i) →+* PowerSeries ((PadicComplexInt D.q).comap D.C.io),
    D.C.G.IsDiscExp2 (bred i) (c.localParameter₂ i) ex ∧ ∀ j, ∃ b : D.C.G.discRing2 (bred i),
      B.et j = (b : D.C.FZ) • KaehlerDifferential.D D.C.E D.C.FZ (c.localParameter₂ i) ∧
      ∀ n, ((PowerSeries.coeff n (ex b) : (PadicComplexInt D.q).comap D.C.io) : D.C.E) =
        c.cexp i j n) ∧
  ∃ ωb : Fin D.C.h → KaehlerDifferential D.kq D.C.Fb, (∀ j, D.C.G.FormRedTo (B.et j) (ωb j)) ∧
    LinearIndependent D.kq ωb ∧ Submodule.span D.kq (Set.range ωb) = OrbitNewForms D.q D.C.l D.cZq

def ReducedFormsExpansionExists : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F)
    (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h) (c : CurveChartData D.q D.C.E D.C.FZ D.C.h) bred Qred,
    ChartHypothesesNewForms D B → ChartPlacesAreDiscCharts D.C c bred Qred → ChartCurveCompatibility c D.C.io B.et B.Pe →
    ReducedFormsExpandOnDiscs D B c bred

def BranchIndependenceFromReduction : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F)
    (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h) (c : CurveChartData D.q D.C.E D.C.FZ D.C.h), ChartHypothesesNewForms D B →
    (∃ bred Qred, ChartPlacesAreDiscCharts D.C c bred Qred ∧ ReducedFormsExpandOnDiscs D B c bred) →
    ChartCurveCompatibility c D.C.io B.et B.Pe →
    BranchSeriesConverge c.geo → BranchSimpleZeroAtCentre c.geo → ConjugationIsIsometry c.geo →
    (∀ x : ℂ_[D.q], ‖x‖ ≤ 1 → ‖c.geo.ph x - x ^ D.q‖ < 1) →
    ConjugateBranchesIndependent c.geo

def ScalarCriterionFromReduction : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F)
    (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h) (c : CurveChartData D.q D.C.E D.C.FZ D.C.h), ChartHypothesesNewForms D B →
    (∃ bred Qred, ChartPlacesAreDiscCharts D.C c bred Qred ∧ ReducedFormsExpandOnDiscs D B c bred) →
    ChartCurveCompatibility c D.C.io B.et B.Pe → BranchSeriesConverge c.geo → BranchScalarOfDependent c.geo

def ChartConstruction : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F)
    (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h), ChartHypothesesNewForms D B →
    HasCentreAndDiscCharts D B → HasLocalDivisorExpansion D B → FrobeniusIsometriesExist D B →
    ∃ c : CurveChartData D.q D.C.E D.C.FZ D.C.h, IsChartTiedToCurve D B c

def CentreAndDiscChartsExist : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F)
    (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h), ChartHypothesesNewForms D B → HasCentreAndDiscCharts D B

def LocalDivisorExpansionExists : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F)
    (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h), ChartHypothesesNewForms D B → HasLocalDivisorExpansion D B

def ChartMapsConstruction : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F)
    (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h), ChartHypothesesNewForms D B → FrobeniusIsometriesExist D B

def ChartOfWeilPairing : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F)
    (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h) (c : CurveChartData D.q D.C.E D.C.FZ D.C.h), ChartHypothesesNewForms D B →
    V.WeilPairingExists₂.{0} →
    PadicSections.K.WeilPairingIsotropic D.C → B.Perf D.C → PadicSections.K.PrincipalReductionTorsionIsometryStable D B → PadicSections.K.PrincipalReductionTorsionAddSubClosed D B →
    IsChartTiedToCurve D B c →
    ChartSubfieldsTiedToCurve D.C c B.Pe B.tl

theorem chartExistsOverPairingForms_of_chartOfWeilPairing (hOm : PadicSections.K.WeilPairingPrincipalReduction) (hOmS : PadicSections.K.FormsPrincipalReductionTorsionStable)
    (hyp236 : PadicSections.K.FormsPrincipalReductionTorsionAddSub)
    (hPairStatement : V.WeilPairingExists₂.{0}) (hBd : ChartConstruction) (hDi : CentreAndDiscChartsExist)
    (hLo : LocalDivisorExpansionExists) (hPh : ChartMapsConstruction) (hL2b : ChartOfWeilPairing) (hC : CoordinateIndependenceFromCurve) (hE : ScalarCriterionFromReduction)
    (hRed : ReducedFormsExpansionExists) (hGB : BranchIndependenceFromReduction) : ChartExistsOverNewFormsForPairing := by
  intro K F _ _ _ _ D hD B hBa hPe hPR hCl hCR hNew hKey hDm hEq hTa
  have hH : ChartOverFormsHypotheses D B := ⟨hD, hBa, hPe, hPR, hCl, hCR, hKey, hDm, hEq, hTa⟩
  have hHb : ChartHypothesesNewForms D B := ⟨hH, hNew⟩
  obtain ⟨hIso, hPf⟩ := hOm K F D hD B hBa hPe hPR hCl hCR hNew hKey hDm hEq hTa
  obtain ⟨c, hc⟩ := hBd K F D B hHb (hDi K F D B hHb) (hLo K F D B hHb) (hPh K F D B hHb)
  have hSt := hOmS K F D hD B hBa hPe hPR hCl hCR hNew hKey hDm hEq hTa
  have hSt2 := hyp236 K F D hD B hBa hPe hPR hCl hCR hNew hKey hDm hEq hTa
  have hb := hL2b K F D B c hHb hPairStatement hIso hPf hSt hSt2 hc
  obtain ⟨hx0, ht0, htt, hd, hγ, hDisc, hL, hStar, hS, hZ, hPhi, hph, hA⟩ := hc
  have hAct : IsometryActsOnBranches c.geo := isometryActsOnBranches_of_isometry c D.C.io B.Pe hL.2.1 hL.2.2.2.1 hL.2.2.2.2 hA
  have hDR : ∃ bred Qred, ChartPlacesAreDiscCharts D.C c bred Qred ∧ ReducedFormsExpandOnDiscs D B c bred := by
    obtain ⟨bred, Qred, hbq⟩ := hDisc
    exact ⟨bred, Qred, hbq, hRed K F D B c bred Qred hHb hbq hL⟩
  exact ⟨c, hx0, ht0, htt, hd, fun m => (hγ m).imp fun _ h => ⟨h.1, h.2.1⟩, hDisc, hL,
    ⟨hS, hZ, hAct, hPhi, hC K F D B c hH hDisc hL, hE K F D B c hHb hDR hL hS,
      hGB K F D B c hHb hDR hL hS hZ hPhi hph⟩, hb, hStar⟩

end Y
end PadicSections
