import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Frame.MiddleStatement
import Gln.AnabelianGeometry.Foundations.WildCovers.Frame.CurveData
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.AlgebraicEmbedding

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

def Lay_L2Facts {q : ℕ} [Fact q.Prime] (C : WildCurveFrame q)
    (et : Fin C.h → KaehlerDifferential C.E C.FZ) (Pe : Matrix (Fin C.h) (Fin C.h) ℂ_[q])
    (tl : (Fin C.h → ℤ_[q]) → ℕ → HDiv C.E C.FZ) (c : CurveChartData q C.E C.FZ C.h) : Prop :=
  c.x0 = C.xs 0 ∧ c.t0 = C.t0 - algebraMap C.E C.FZ (C.tx 0) ∧
    c.tt = C.tt - C.io (C.tx 0) ∧ (c.d : ℤ) = 2 * C.G.genus - 2 ∧
    (∀ m, ∃ γ : C.Γ, C.IsIsom γ ∧ ∀ x : C.E, c.geo.ps m (C.io x) = C.io (C.sE γ x)) ∧
    (∃ bred Qred, ChartPlacesAreDiscCharts C c bred Qred) ∧
    ChartCurveCompatibility c C.io et Pe ∧ AllBranchConditions c.geo ∧ ChartSubfieldsTiedToCurve C c Pe tl ∧
    FormNonvanishingAtReducedPoint C et Pe c.geo.e0

theorem Lay_L2Facts_iff {q : ℕ} [Fact q.Prime] (C : WildCurveFrame q)
    (et : Fin C.h → KaehlerDifferential C.E C.FZ) (Pe : Matrix (Fin C.h) (Fin C.h) ℂ_[q])
    (tl : (Fin C.h → ℤ_[q]) → ℕ → HDiv C.E C.FZ) :
    ChartTiedToCurveExists C et Pe tl ↔ ∃ c, Lay_L2Facts C et Pe tl c := Iff.rfl

def Lay_E0Facts (q h d : ℕ) [Fact q.Prime] (g0 : WildBranchData q h d) (zt : Fin d → ℂ_[q]) (ℓ : ℕ)
    (e : Fin h → ℤ_[q]) (x : Fin d → ℂ_[q]) : Prop :=
  4 ≤ d ∧ (∀ I : Finset (Fin d), I.card = 4 → LinearIndependent ℚ_[q] (fun i : I => x i)) ∧
    q ≠ 2 ∧ (∀ z, ‖g0.ps ℓ z‖ = ‖z‖) ∧ (∀ i, ‖zt i‖ ≤ g0.ρ) ∧
    (∀ i, PadicIntVectorToPadicComplex e ⬝ᵥ L6_ev (g0.v i) (zt i) = 0 ∧
      PadicIntVectorToPadicComplex e ⬝ᵥ L6_ev (VectorSeriesDerivative (g0.v i)) (zt i) ≠ 0 ∧
      ∀ t : ℂ_[q], ‖t‖ ≤ g0.ρ → PadicIntVectorToPadicComplex e ⬝ᵥ L6_ev (g0.v i) t = 0 → t = zt i) ∧
    (∀ i, x i = ∑ s ∈ Finset.range ((KroneckerSquareCharpoly (g0.A ℓ)).natDegree + 1),
      PadicIntToPadicComplex₇ ((KroneckerSquareCharpoly (g0.A ℓ)).coeff s) * (g0.ps ℓ ^ s) (PadicIntVectorToPadicComplex e ⬝ᵥ L6_ev (g0.u i) (zt i)))

def Lay_K2Facts (q h d : ℕ) [Fact q.Prime] (g : S5Geo2 q h d) (zt : Fin d → ℂ_[q]) (ℓ : ℕ)
    (e : Fin h → ℤ_[q]) : Prop :=
  0 < g.M0 ∧ (∀ z ∈ g.K2 e, g.ps ℓ z ∈ g.K2 e) ∧
    (∃ π ∈ g.K2 e, 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ∀ y ∈ g.K2 e, y ≠ 0 → ∃ k : ℤ, ‖y‖ = ‖π‖ ^ k) ∧
    KummerPrincipalUnitLogarithmOnDisc g ∧ ∀ i, zt i ∈ g.K2 e

def ChartYieldsIndependentVector : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (C : WildCurveFrame q) (et : Fin C.h → KaehlerDifferential C.E C.FZ)
    (Pe : Matrix (Fin C.h) (Fin C.h) ℂ_[q]) (tl : (Fin C.h → ℤ_[q]) → ℕ → HDiv C.E C.FZ)
    (c : CurveChartData q C.E C.FZ C.h), C.IsAdmissibleFrame₂ → C.HasDiscParameters → Lay_L2Facts C et Pe tl c →
    ∃ (zt : Fin c.d → ℂ_[q]) (ℓ : ℕ) (e : Fin C.h → ℤ_[q]) (x : Fin c.d → ℂ_[q]),
      Lay_E0Facts q C.h c.d c.geo zt ℓ e x ∧ ∀ j, ∃ y : ℤ_[q], e j - c.geo.e0 j = (q : ℤ_[q]) * y

abbrev Lay_P1Type : Type 1 :=
  ∀ (q : ℕ) [Fact q.Prime] (C : WildCurveFrame q), (Fin C.h → KaehlerDifferential C.E C.FZ) →
    Matrix (Fin C.h) (Fin C.h) ℂ_[q] → ((Fin C.h → ℤ_[q]) → ℕ → HDiv C.E C.FZ) → Prop

def FormsAndChartExist (P1 : Lay_P1Type) : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F),
    L0Good D → ∃ et Pe tl, P1 D.q D.C et Pe tl ∧ ChartTiedToCurveExists D.C et Pe tl

def ChartFieldsAndPairingExist (P1 : Lay_P1Type) : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F),
    L0Good D → ∀ et Pe tl, P1 D.q D.C et Pe tl → ∀ c, Lay_L2Facts D.C et Pe tl c →
    ∀ zt ℓ e x, Lay_E0Facts D.q D.C.h c.d c.geo zt ℓ e x →
    (∀ j, ∃ y : ℤ_[D.q], e j - c.geo.e0 j = (D.q : ℤ_[D.q]) * y) →
    ∃ K2 E B, Lay_K2Facts D.q D.C.h c.d (c.geo.withKummerFieldsAndPairing K2 E c.M0 c.aE B) zt ℓ e ∧
      WildCurveConditionsKummerPowers D.p D.q D.C.h c.d (c.geo.withKummerFieldsAndPairing K2 E c.M0 c.aE B) zt ℓ e

theorem Lay_mid_of (P1 : Lay_P1Type) (h0 : BaseCaseTheorem) (h12 : FormsAndChartExist P1) (hE : ChartYieldsIndependentVector)
    (h36 : ChartFieldsAndPairingExist P1) : ChartIndependenceCurveData := by
  intro K F _ _ _ _ hF hg hinf
  obtain ⟨D, hD⟩ := h0 K F hF hg hinf
  obtain ⟨et, Pe, tl, hP1, c, hc⟩ := h12 K F D hD
  obtain ⟨zt, ℓ, e, x, hE0, he⟩ := hE D.q D.C et Pe tl c hD.1 hD.2.1 hc
  obtain ⟨K2, E, B, hK, hCF⟩ := h36 K F D hD et Pe tl hP1 c hc zt ℓ e x hE0 he
  obtain ⟨hp5, hpq, hpm, -⟩ := hD.2.2.2.2.2
  obtain ⟨hd, hx, hq2, hψn, hzt, -, hxf⟩ := hE0
  obtain ⟨hM0, hψK, hK2, apply_eq_root_pow_mul, hztK⟩ := hK
  exact ⟨D.p, D.q, D.C.h, c.d, inferInstance, inferInstance, c.geo.withKummerFieldsAndPairing K2 E c.M0 c.aE B, zt, ℓ,
    e, x, hd, hx, Ne.symm hpq, by omega, hq2, hpm, hM0, hψn, hψK, hK2, apply_eq_root_pow_mul,
    fun i => ⟨hzt i, hztK i⟩, hxf, hCF⟩

theorem Lay_wild_of_layers (P1 : Lay_P1Type) (h0 : BaseCaseTheorem) (h12 : FormsAndChartExist P1)
    (hE : ChartYieldsIndependentVector) (h36 : ChartFieldsAndPairingExist P1) : WildCoverExists :=
  Lay_wild_of_mid (Lay_mid_of P1 h0 h12 hE h36)

end Y
end PadicSections
