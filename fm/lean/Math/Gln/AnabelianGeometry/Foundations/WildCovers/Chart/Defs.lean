import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.PadicAnalysis.CanonicalCurveBranches

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

structure S5Chart (q : ℕ) [Fact q.Prime] (h d : ℕ) where
  ρ : ℝ
  ε : ℝ
  v : Fin d → ℕ → (Fin h → ℂ_[q])
  u : Fin d → ℕ → (Fin h → ℂ_[q])
  e0 : Fin h → ℤ_[q]
  z : Fin d → (Fin h → ℂ_[q]) → ℂ_[q]
  A : Matrix (Fin h) (Fin h) ℤ_[q]
  N : Matrix (Fin h) (Fin h) ℚ_[q]
  ps : RingAut ℂ_[q]
  ph : RingAut ℂ_[q]

variable {q : ℕ} [Fact q.Prime] {h d : ℕ}

def ChartSeriesConverge (c : S5Chart q h d) : Prop :=
  0 < c.ρ ∧ 0 < c.ε ∧
  (∀ i, Filter.Tendsto (fun n => ‖c.v i n‖ * c.ρ ^ n) Filter.atTop (nhds 0)) ∧
  (∀ i n, c.u i (n + 1) = (((n + 1 : ℕ) : ℂ_[q]))⁻¹ • c.v i n)

def ChartZerosSimpleTateSeries (c : S5Chart q h d) : Prop :=
  (∀ i, L6_Tate (fun j => PadicIntToPadicComplex₇ (c.e0 j)) c.ε (c.z i)) ∧
  (∀ i om, InClosedPolydisc c.e0 c.ε om →
      ‖c.z i om‖ ≤ c.ρ ∧ om ⬝ᵥ L6_ev (c.v i) (c.z i om) = 0 ∧
      om ⬝ᵥ L6_ev (VectorSeriesDerivative (c.v i)) (c.z i om) ≠ 0 ∧
      ∀ t : ℂ_[q], ‖t‖ ≤ c.ρ → om ⬝ᵥ L6_ev (c.v i) t = 0 → t = c.z i om)

def ChartActionIsExponential (c : S5Chart q h d) : Prop :=
  c.A.map PadicIntToPadicComplex₇ = PadicComplexMatrixExp (c.N.map (algebraMap ℚ_[q] ℂ_[q])) ∧
  (∀ i j, ‖c.N i j‖ < (q : ℝ) ^ (-(1 : ℝ) / ((q : ℝ) - 1))) ∧
  (∃ M, c.A = 1 + (q : ℤ_[q]) • M) ∧
  (∀ s : ℂ_[q], ‖s‖ ≤ 1 → ∀ om, InClosedPolydisc c.e0 c.ε om →
      InClosedPolydisc c.e0 c.ε (PadicComplexMatrixExp (s • c.N.map (algebraMap ℚ_[q] ℂ_[q])) *ᵥ om))

def ChartIsometryEquivariant (c : S5Chart q h d) : Prop :=
  (∀ x, ‖c.ps x‖ = ‖x‖) ∧
  (∀ x : ℚ_[q], c.ps (algebraMap ℚ_[q] ℂ_[q] x) = algebraMap ℚ_[q] ℂ_[q] x) ∧
  (∀ (i : Fin d) (e : Fin h → ℤ_[q]), InClosedPolydisc c.e0 c.ε (fun j => PadicIntToPadicComplex₇ (e j)) →
      (∀ j, ∃ y, e j - c.e0 j = (q : ℤ_[q]) * y) →
      c.ps (FormSeriesDotProduct c.u c.z i (fun j => PadicIntToPadicComplex₇ (e j))) =
        FormSeriesDotProduct c.u c.z i (fun j => PadicIntToPadicComplex₇ ((c.A *ᵥ e) j)))

def ChartAutIsPadicIsometry (c : S5Chart q h d) : Prop :=
  (∀ x, ‖c.ph x‖ = ‖x‖) ∧
  (∀ x : ℚ_[q], c.ph (algebraMap ℚ_[q] ℂ_[q] x) = algebraMap ℚ_[q] ℂ_[q] x)

def ChartConjugateBranchesIndependent (c : S5Chart q h d) : Prop :=
  ∀ a a' : Fin d × Fin 4, a ≠ a' → ∃ om, InClosedPolydisc c.e0 c.ε om ∧
      LinearIndependent ℂ_[q] ![L6_ev (VectorSeriesConjugate c.ph a.2 (c.v a.1)) (FormFunctionConjugate c.ph a.2 (c.z a.1) om),
        L6_ev (VectorSeriesConjugate c.ph a'.2 (c.v a'.1)) (FormFunctionConjugate c.ph a'.2 (c.z a'.1) om)]

def ChartConjugateCoordinatesIndependent (c : S5Chart q h d) : Prop :=
  ∀ (k : Fin 4) (i : Fin d),
    LinearIndependent ℂ_[q] (fun j : Fin h => fun n => VectorSeriesConjugate c.ph k (c.v i) n j)

def ChartMatrixNeZero (c : S5Chart q h d) : Prop := c.N ≠ 0

def ChartScalarOfMemSpan (c : S5Chart q h d) : Prop :=
  ∀ (k : Fin 4) (i : Fin d), (∀ t : ℂ_[q], ‖t‖ ≤ c.ρ →
      (c.N.map (algebraMap ℚ_[q] ℂ_[q]))ᵀ *ᵥ L6_ev (VectorSeriesConjugate c.ph k (c.v i)) t ∈
        Submodule.span ℂ_[q] {L6_ev (VectorSeriesConjugate c.ph k (c.v i)) t,
          L6_ev (VectorSeriesDerivative (VectorSeriesConjugate c.ph k (c.v i))) t}) →
      ∃ ν : ℚ_[q], c.N = ν • 1

def ChartIndependenceHypotheses (c : S5Chart q h d) : Prop :=
  ChartSeriesConverge c ∧ ChartZerosSimpleTateSeries c ∧ ChartActionIsExponential c ∧ ChartIsometryEquivariant c ∧ ChartAutIsPadicIsometry c ∧
  ChartConjugateBranchesIndependent c ∧ ChartConjugateCoordinatesIndependent c ∧ ChartMatrixNeZero c ∧ ChartScalarOfMemSpan c

def ChartFourIndependence (c : S5Chart q h d) : Prop :=
  ∃ e : Fin h → ℤ_[q], (∀ j, ∃ y, e j - c.e0 j = (q : ℤ_[q]) * y) ∧
    InClosedPolydisc c.e0 c.ε (fun j => PadicIntToPadicComplex₇ (e j)) ∧
    ∀ I : Finset (Fin d), I.card = 4 →
      LinearIndependent ℚ_[q] (fun i : I => L6_la' c.u c.z c.A i e)

theorem chartFourIndependence_of_hypotheses (hI : PolydiscFourIndependentPoint) (hq : q ≠ 2) (hh : 35 ≤ h) (c : S5Chart q h d)
    (hc : ChartIndependenceHypotheses c) : ChartFourIndependence c := by
  obtain ⟨⟨hρ, hε, hv, hu⟩, ⟨hzT, hz⟩, ⟨hA, hN, hA1, hBB⟩, ⟨hps1, hps2, hps3⟩, ⟨hph1, hph2⟩,
    hb, hco, hN0, he⟩ := hc
  exact hI q hq h d hh c.ρ c.ε hρ hε c.v c.u hv hu c.e0 c.z hzT hz c.A c.N hA hN hA1 hBB
    c.ps hps1 hps2 hps3 c.ph hph1 hph2 hb hco hN0 he

end Y
end PadicSections
