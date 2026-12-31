import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.KummerData
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator
import Gln.AnabelianGeometry.Foundations.WildCovers.Frame.Defs

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B PadicSections.O

variable {q : ℕ} [Fact q.Prime]

noncomputable def ExpansionIntegralSeries {Qb : Type} [Field Qb] (io : Qb →+* ℂ_[q]) {h : ℕ}
    (c : Fin h → ℕ → Qb) (r : ℂ_[q]) : Fin h → ℂ_[q] :=
  fun j => ∑' n : ℕ, (((n + 1 : ℕ) : ℂ_[q]))⁻¹ * io (c j n) * r ^ (n + 1)

noncomputable def PadicComplexExpSeries (x : ℂ_[q]) : ℂ_[q] := ∑' k : ℕ, ((k.factorial : ℂ_[q]))⁻¹ * x ^ k

structure CurveChartData (q : ℕ) [Fact q.Prime] (Qb F : Type) [Field Qb] [Field F] [Algebra Qb F]
    (h : ℕ) where
  d : ℕ
  gZ : ℕ
  M0 : ℕ
  geo : WildBranchData q h d
  chartPlaces₂ : Fin d → HPlace Qb F
  localParameter₂ : Fin d → F
  cexp : Fin d → Fin h → ℕ → Qb
  x0 : HPlace Qb F
  t0 : F
  cexp0 : Fin h → ℕ → Qb
  tt : ℂ_[q]
  Qpl : Fin gZ → HPlace Qb F
  tQ : Fin gZ → F
  cexpQ : Fin gZ → Fin h → ℕ → Qb
  Rpl : Fin d → Fin gZ → HPlace Qb F
  rR : Fin d → Fin gZ → Qb
  chartFunction : Fin d → F

variable {Qb F : Type} [Field Qb] [Field F] [Algebra Qb F] {h : ℕ}

def ChartFormExpansions (c : CurveChartData q Qb F h) (et : Fin h → KaehlerDifferential Qb F) : Prop :=
  (∀ i, (c.chartPlaces₂ i).deg = 1 ∧ IsUnif (c.chartPlaces₂ i) (c.localParameter₂ i) ∧
    ∀ j, IsFormSer (c.chartPlaces₂ i) (c.localParameter₂ i) (et j) (c.cexp i j)) ∧
  (c.x0.deg = 1 ∧ IsUnif c.x0 c.t0 ∧ ∀ j, IsFormSer c.x0 c.t0 (et j) (c.cexp0 j)) ∧
  ∀ a, (c.Qpl a).deg = 1 ∧ IsUnif (c.Qpl a) (c.tQ a) ∧
    ∀ j, IsFormSer (c.Qpl a) (c.tQ a) (et j) (c.cexpQ a j)

def BranchesAreTransposedExpansions (c : CurveChartData q Qb F h) (io : Qb →+* ℂ_[q]) (Pe : Matrix (Fin h) (Fin h) ℂ_[q]) : Prop :=
  c.geo.ρ ≤ ‖(q : ℂ_[q])‖ ∧ ∀ i n, c.geo.v i n = Peᵀ *ᵥ fun j => io (c.cexp i j n)

def ChartLocalDivisorCondition (c : CurveChartData q Qb F h) (io : Qb →+* ℂ_[q]) : Prop :=
  0 < c.M0 ∧ Function.Injective c.Qpl ∧
  (∀ i a, (c.Rpl i a).deg = 1 ∧
    (c.Rpl i a).1.valuation (c.tQ a - algebraMap Qb F (c.rR i a)) < 1 ∧
    ‖io (c.rR i a)‖ ≤ ‖(q : ℂ_[q])‖) ∧
  ∀ i, c.chartFunction i ≠ 0 ∧ IsDivOf Qb F (c.chartFunction i)
    ((c.M0 : ℤ) • (Finsupp.single (c.chartPlaces₂ i) 1 - Finsupp.single c.x0 1) -
      ∑ a, Finsupp.single (c.Rpl i a) (1 : ℤ) + ∑ a, Finsupp.single (c.Qpl a) (1 : ℤ))

def PrimitiveConstantsAreIntegrals (c : CurveChartData q Qb F h) (io : Qb →+* ℂ_[q]) (Pe : Matrix (Fin h) (Fin h) ℂ_[q]) : Prop :=
  ‖c.tt‖ ≤ ‖(q : ℂ_[q])‖ ∧ ∀ i, c.geo.u i 0 =
    Peᵀ *ᵥ (((c.M0 : ℂ_[q]))⁻¹ • ∑ a, ExpansionIntegralSeries io (c.cexpQ a) (io (c.rR i a)) -
      ExpansionIntegralSeries io c.cexp0 c.tt)

def AutFixesExpansionsMovesMatrix (c : CurveChartData q Qb F h) (io : Qb →+* ℂ_[q]) (Pe : Matrix (Fin h) (Fin h) ℂ_[q]) : Prop :=
  ∀ m : ℕ, (∀ i j n, c.geo.ps m (io (c.cexp i j n)) = io (c.cexp i j n)) ∧
    (∀ a j n, c.geo.ps m (io (c.cexpQ a j n)) = io (c.cexpQ a j n)) ∧
    (∀ j n, c.geo.ps m (io (c.cexp0 j n)) = io (c.cexp0 j n)) ∧
    (∀ i a, c.geo.ps m (io (c.rR i a)) = io (c.rR i a)) ∧ c.geo.ps m c.tt = c.tt ∧
    Pe.map (c.geo.ps m) = Pe * (c.geo.A m).map PadicIntToPadicComplex₇

def UnitsAreExpOfPrimitives (c : CurveChartData q Qb F h) (a : (Fin h → ℤ_[q]) → Fin c.d → ℂ_[q] → ℂ_[q]) : Prop :=
  ∀ e i t, a e i t = PadicComplexExpSeries ((c.M0 : ℂ_[q]) * (PadicIntVectorToPadicComplex e ⬝ᵥ L6_ev (c.geo.u i) t))

def ChartCurveCompatibility (c : CurveChartData q Qb F h) (io : Qb →+* ℂ_[q]) (et : Fin h → KaehlerDifferential Qb F)
    (Pe : Matrix (Fin h) (Fin h) ℂ_[q]) : Prop :=
  ChartFormExpansions c et ∧ BranchesAreTransposedExpansions c io Pe ∧ ChartLocalDivisorCondition c io ∧ PrimitiveConstantsAreIntegrals c io Pe ∧ AutFixesExpansionsMovesMatrix c io Pe

end Y
end PadicSections

namespace PadicSections
namespace Y

open Matrix PadicSections.B

variable {q : ℕ} [Fact q.Prime] {Qb F : Type} [Field Qb] [Field F] [Algebra Qb F] {h : ℕ}

theorem curveChartData_mapV_mulVec (s : RingAut ℂ_[q]) (M : Matrix (Fin h) (Fin h) ℂ_[q])
    (w : Fin h → ℂ_[q]) : RingAutOnVector s (M *ᵥ w) = M.map s *ᵥ RingAutOnVector s w := by
  funext j
  exact RingHom.map_mulVec (s : ℂ_[q] →+* ℂ_[q]) M w j

theorem map_branch_eq_transpose_mulVec (c : CurveChartData q Qb F h) (io : Qb →+* ℂ_[q]) (Pe : Matrix (Fin h) (Fin h) ℂ_[q])
    (hv : BranchesAreTransposedExpansions c io Pe) (hps : AutFixesExpansionsMovesMatrix c io Pe) (m : ℕ) (i : Fin c.d) (n : ℕ) :
    RingAutOnVector (c.geo.ps m) (c.geo.v i n) = ((c.geo.A m).map PadicIntToPadicComplex₇)ᵀ *ᵥ c.geo.v i n := by
  rw [hv.2 i n, curveChartData_mapV_mulVec]
  have hw : RingAutOnVector (c.geo.ps m) (fun j => io (c.cexp i j n)) = fun j => io (c.cexp i j n) := by
    funext j
    exact (hps m).1 i j n
  rw [hw]
  have hT : Peᵀ.map (c.geo.ps m) = (Pe.map (c.geo.ps m))ᵀ := by
    ext a b
    rfl
  rw [hT, (hps m).2.2.2.2.2, Matrix.transpose_mul, Matrix.mulVec_mulVec]

end Y
end PadicSections

namespace PadicSections
namespace Y

open Matrix PadicSections.B

def IsometryActsOnIntegrationConstants : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (Qb F : Type) [Field Qb] [Field F] [Algebra Qb F] (h : ℕ)
    (c : CurveChartData q Qb F h) (io : Qb →+* ℂ_[q]) (Pe : Matrix (Fin h) (Fin h) ℂ_[q]),
    PrimitiveConstantsAreIntegrals c io Pe → AutFixesExpansionsMovesMatrix c io Pe → ∀ m : ℕ, (∀ x, ‖c.geo.ps m x‖ = ‖x‖) →
      ∀ i, RingAutOnVector (c.geo.ps m) (c.geo.u i 0) = ((c.geo.A m).map PadicIntToPadicComplex₇)ᵀ *ᵥ c.geo.u i 0

def IntegralSeriesPrimitiveConverge : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (w : ℕ → ℂ_[q]) (ρ : ℝ), 0 ≤ ρ → ρ < 1 → (∀ n, ‖w n‖ ≤ 1) →
    Filter.Tendsto (fun n => ‖w n‖ * ρ ^ n) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n => ‖(((n + 1 : ℕ) : ℂ_[q]))⁻¹ * w n‖ * ρ ^ (n + 1)) Filter.atTop (nhds 0)

end Y
end PadicSections

namespace PadicSections
namespace Y

open Matrix PadicSections.B PadicSections.O

variable {q : ℕ} [Fact q.Prime] {h d : ℕ}

def WildBranchData.withKummerFieldsAndPairing (g : WildBranchData q h d) (K2 : (Fin h → ℤ_[q]) → Subfield ℂ_[q])
    (E : (Fin h → ℤ_[q]) → ℕ → Subfield ℂ_[q]) (M0 : ℕ)
    (a : (Fin h → ℤ_[q]) → Fin d → ℂ_[q] → ℂ_[q])
    (B : (Fin h → ℤ_[q]) → ℕ → RingAut ℂ_[q] → (Fin h → ℤ_[q]) → (Fin h → ℤ_[q]) → ℂ_[q]) :
    S5Geo2 q h d :=
  { g with K2 := K2, E := E, M0 := M0, a := a, B := B }

def ChartSubfieldsAndPairingExist (g : WildBranchData q h d) (M0 : ℕ) (a : (Fin h → ℤ_[q]) → Fin d → ℂ_[q] → ℂ_[q]) :
    Prop :=
  ∀ T : (Fin h → ℤ_[q]) → Finset ℂ_[q], (∀ e, ∀ x ∈ T e, IsAlgebraic ℚ_[q] x) →
    ∃ (K2 : (Fin h → ℤ_[q]) → Subfield ℂ_[q]) (E : (Fin h → ℤ_[q]) → ℕ → Subfield ℂ_[q])
      (B : (Fin h → ℤ_[q]) → ℕ → RingAut ℂ_[q] → (Fin h → ℤ_[q]) → (Fin h → ℤ_[q]) → ℂ_[q]),
      (∀ e, ∀ x ∈ T e, x ∈ K2 e) ∧ KummerFieldsStable (g.withKummerFieldsAndPairing K2 E M0 a B) ∧
      IsClosedDiscretelyValuedSubfieldFamily (g.withKummerFieldsAndPairing K2 E M0 a B) ∧ BranchZeroMemKummerBase (g.withKummerFieldsAndPairing K2 E M0 a B) ∧
      KummerPrincipalUnitLogarithmOnDisc (g.withKummerFieldsAndPairing K2 E M0 a B) ∧ HasKummerPairing (g.withKummerFieldsAndPairing K2 E M0 a B) ∧
      KummerExtensionGenerated (g.withKummerFieldsAndPairing K2 E M0 a B)

theorem exists_allBranchAndKummerConditions (g : WildBranchData q h d) (M0 : ℕ) (a : (Fin h → ℤ_[q]) → Fin d → ℂ_[q] → ℂ_[q])
    (hg : AllBranchConditions g) (h2 : ChartSubfieldsAndPairingExist g M0 a) (T : (Fin h → ℤ_[q]) → Finset ℂ_[q])
    (hT : ∀ e, ∀ x ∈ T e, IsAlgebraic ℚ_[q] x) :
    ∃ g2 : S5Geo2 q h d, g2.toWildBranchData = g ∧ g2.M0 = M0 ∧ g2.a = a ∧
      (∀ e, ∀ x ∈ T e, x ∈ g2.K2 e) ∧ AllBranchAndKummerConditions g2 := by
  obtain ⟨K2, E, B, hT2, h1, h2', h3, h4, h5, h6⟩ := h2 T hT
  exact ⟨g.withKummerFieldsAndPairing K2 E M0 a B, rfl, rfl, rfl, hT2, hg, h1, h2', h3, h4, h5, h6⟩


noncomputable def CurveChartData.aE {Qb F : Type} [Field Qb] [Field F] [Algebra Qb F] {h : ℕ}
    (c : CurveChartData q Qb F h) : (Fin h → ℤ_[q]) → Fin c.d → ℂ_[q] → ℂ_[q] :=
  fun e i t => PadicComplexExpSeries ((c.M0 : ℂ_[q]) * (PadicIntVectorToPadicComplex e ⬝ᵥ L6_ev (c.geo.u i) t))

def FormNonvanishingAtReducedPoint (C : WildCurveFrame q) (et : Fin C.h → KaehlerDifferential C.E C.FZ)
    (Pe : Matrix (Fin C.h) (Fin C.h) ℂ_[q]) (e0 : Fin C.h → ℤ_[q]) : Prop :=
  (∃ j, ∀ y : ℤ_[q], e0 j ≠ (q : ℤ_[q]) * y) ∧
  ∃ (W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt q).comap C.io)) C.Fb) (s : C.FZ)
    (cz : Fin C.h → ℕ → C.E), C.G.RedAt C.zst W ∧ s ∈ C.G.discRing2 W ∧ IsUnif W (C.G.red s) ∧
    IsUnif C.zst s ∧ (∀ j, IsFormSer C.zst s (et j) (cz j)) ∧
    ∀ e : Fin C.h → ℤ_[q], (∀ j, ∃ y : ℤ_[q], e j - e0 j = (q : ℤ_[q]) * y) →
      ‖∑ j, (Pe *ᵥ PadicIntVectorToPadicComplex e) j * C.io (cz j 0)‖ = 1

def ChartPlacesAreDiscCharts (C : WildCurveFrame q) (c : CurveChartData q C.E C.FZ C.h)
    (bred : Fin c.d → HPlace (IsLocalRing.ResidueField ((PadicComplexInt q).comap C.io)) C.Fb)
    (Qred : Fin c.gZ → HPlace (IsLocalRing.ResidueField ((PadicComplexInt q).comap C.io)) C.Fb) :
    Prop :=
  (∀ i i', i ≠ i' → bred i = bred i' →
    ∃ c' : C.E, c.localParameter₂ i' = c.localParameter₂ i - algebraMap C.E C.FZ c' ∧ c.geo.ρ < ‖C.io c'‖) ∧
  (∀ i, C.G.RedAt (c.chartPlaces₂ i) (bred i) ∧ c.localParameter₂ i ∈ C.G.discRing2 (bred i) ∧
    IsUnif (bred i) (C.G.red (c.localParameter₂ i))) ∧
  (∀ a, C.G.RedAt (c.Qpl a) (Qred a) ∧ c.tQ a ∈ C.G.discRing2 (Qred a) ∧
    IsUnif (Qred a) (C.G.red (c.tQ a))) ∧
  ∀ i a, C.G.RedAt (c.Rpl i a) (Qred a)

def ChartSubfieldsTiedToCurve (C : WildCurveFrame q) (c : CurveChartData q C.E C.FZ C.h)
    (Pe : Matrix (Fin C.h) (Fin C.h) ℂ_[q]) (tl : (Fin C.h → ℤ_[q]) → ℕ → HDiv C.E C.FZ) : Prop :=
  ∀ T : (Fin C.h → ℤ_[q]) → Finset ℂ_[q], (∀ e, ∀ x ∈ T e, IsAlgebraic ℚ_[q] x) →
    ∃ (K2 : (Fin C.h → ℤ_[q]) → Subfield ℂ_[q]) (E : (Fin C.h → ℤ_[q]) → ℕ → Subfield ℂ_[q])
      (B : (Fin C.h → ℤ_[q]) → ℕ → RingAut ℂ_[q] → (Fin C.h → ℤ_[q]) → (Fin C.h → ℤ_[q]) → ℂ_[q]),
      (∀ e, ∀ x ∈ T e, x ∈ K2 e) ∧ (∀ e a b, Pe a b ∈ K2 e) ∧
      KummerFieldsStable (c.geo.withKummerFieldsAndPairing K2 E c.M0 c.aE B) ∧ IsClosedDiscretelyValuedSubfieldFamily (c.geo.withKummerFieldsAndPairing K2 E c.M0 c.aE B) ∧
      BranchZeroMemKummerBase (c.geo.withKummerFieldsAndPairing K2 E c.M0 c.aE B) ∧ KummerPrincipalUnitLogarithmOnDisc (c.geo.withKummerFieldsAndPairing K2 E c.M0 c.aE B) ∧
      HasKummerPairing (c.geo.withKummerFieldsAndPairing K2 E c.M0 c.aE B) ∧ KummerExtensionGenerated (c.geo.withKummerFieldsAndPairing K2 E c.M0 c.aE B) ∧
      (∀ e (τ : RingAut ℂ_[q]), (∀ z, ‖τ z‖ = ‖z‖) → (∀ x ∈ K2 e, τ x = x) →
        (∀ i j n, τ (C.io (c.cexp i j n)) = C.io (c.cexp i j n)) ∧
        (∀ a j n, τ (C.io (c.cexpQ a j n)) = C.io (c.cexpQ a j n)) ∧
        (∀ j n, τ (C.io (c.cexp0 j n)) = C.io (c.cexp0 j n)) ∧
        (∀ i a, τ (C.io (c.rR i a)) = C.io (c.rR i a)) ∧ τ c.tt = c.tt) ∧
      ∀ e (m : ℕ) (τ : RingAut ℂ_[q]), (∀ z, ‖τ z‖ = ‖z‖) → (∀ x ∈ E e m, τ x = x) →
        ∃ γ : C.Γ, C.IsIsom γ ∧ (∀ x : C.E, τ (C.io x) = C.io (C.sE γ x)) ∧
          ∀ e', HDiv.push (C.act γ) (tl e' m) - tl e' m ∈ Prin C.E C.FZ

def ChartTiedToCurveExists (C : WildCurveFrame q) (et : Fin C.h → KaehlerDifferential C.E C.FZ)
    (Pe : Matrix (Fin C.h) (Fin C.h) ℂ_[q]) (tl : (Fin C.h → ℤ_[q]) → ℕ → HDiv C.E C.FZ) : Prop :=
  ∃ c : CurveChartData q C.E C.FZ C.h, c.x0 = C.xs 0 ∧ c.t0 = C.t0 - algebraMap C.E C.FZ (C.tx 0) ∧
    c.tt = C.tt - C.io (C.tx 0) ∧ (c.d : ℤ) = 2 * C.G.genus - 2 ∧
    (∀ m, ∃ γ : C.Γ, C.IsIsom γ ∧ ∀ x : C.E, c.geo.ps m (C.io x) = C.io (C.sE γ x)) ∧
    (∃ bred Qred, ChartPlacesAreDiscCharts C c bred Qred) ∧
    ChartCurveCompatibility c C.io et Pe ∧ AllBranchConditions c.geo ∧ ChartSubfieldsTiedToCurve C c Pe tl ∧
    FormNonvanishingAtReducedPoint C et Pe c.geo.e0

end Y
end PadicSections
