import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.PadicAnalysis.LogarithmicDerivativeStatements

open Matrix

namespace PadicSections
namespace B

section L6I
variable {q : ℕ} [Fact q.Prime] {h : ℕ}

noncomputable def PadicIntToPadicComplex₇ : ℤ_[q] →+* ℂ_[q] :=
  (algebraMap ℚ_[q] ℂ_[q]).comp PadicInt.Coe.ringHom

noncomputable def L6_ev (a : ℕ → (Fin h → ℂ_[q])) (t : ℂ_[q]) : Fin h → ℂ_[q] :=
  ∑' n, t ^ n • a n

def L6_Tate (e0 : Fin h → ℂ_[q]) (ε : ℝ) (f : (Fin h → ℂ_[q]) → ℂ_[q]) : Prop :=
  ∃ c : (Fin h →₀ ℕ) → ℂ_[q],
    Filter.Tendsto (fun α => ‖c α‖ * ε ^ (α.sum fun _ n => n)) Filter.cofinite (nhds 0) ∧
    ∀ om : Fin h → ℂ_[q], (∀ k, ‖om k - e0 k‖ ≤ ε) →
      HasSum (fun α => c α * ∏ k, (om k - e0 k) ^ α k) (f om)

noncomputable def PadicComplexMatrixExp (M : Matrix (Fin h) (Fin h) ℂ_[q]) : Matrix (Fin h) (Fin h) ℂ_[q] :=
  ∑' k : ℕ, ((k.factorial : ℂ_[q]))⁻¹ • M ^ k

noncomputable def VectorSeriesConjugate (ph : RingAut ℂ_[q]) (k : ℕ) (a : ℕ → (Fin h → ℂ_[q])) : ℕ → (Fin h → ℂ_[q]) :=
  fun n j => (ph ^ k) (a n j)

noncomputable def FormFunctionConjugate (ph : RingAut ℂ_[q]) (k : ℕ) (f : (Fin h → ℂ_[q]) → ℂ_[q]) :
    (Fin h → ℂ_[q]) → ℂ_[q] :=
  fun om => (ph ^ k) (f fun j => (ph ^ k)⁻¹ (om j))

end L6I

def InClosedPolydisc {q : ℕ} [Fact q.Prime] {h : ℕ} (e0 : Fin h → ℤ_[q]) (ε : ℝ) (om : Fin h → ℂ_[q]) :
    Prop :=
  ∀ j, ‖om j - PadicIntToPadicComplex₇ (e0 j)‖ ≤ ε

noncomputable def VectorSeriesDerivative {q : ℕ} [Fact q.Prime] {h : ℕ} (a : ℕ → (Fin h → ℂ_[q])) : ℕ → (Fin h → ℂ_[q]) :=
  fun n => ((n + 1 : ℕ) : ℂ_[q]) • a (n + 1)

noncomputable def FormSeriesDotProduct {q : ℕ} [Fact q.Prime] {h d : ℕ} (u : Fin d → ℕ → (Fin h → ℂ_[q]))
    (z : Fin d → (Fin h → ℂ_[q]) → ℂ_[q]) (i : Fin d) (om : Fin h → ℂ_[q]) : ℂ_[q] :=
  om ⬝ᵥ L6_ev (u i) (z i om)

noncomputable def L6_la' {q : ℕ} [Fact q.Prime] {h d : ℕ} (u : Fin d → ℕ → (Fin h → ℂ_[q]))
    (z : Fin d → (Fin h → ℂ_[q]) → ℂ_[q]) (A : Matrix (Fin h) (Fin h) ℤ_[q]) (i : Fin d)
    (e : Fin h → ℤ_[q]) : ℂ_[q] :=
  ∑ s ∈ Finset.range ((Matrix.kroneckerMap (· * ·) A A).charpoly.natDegree + 1),
    PadicIntToPadicComplex₇ ((Matrix.kroneckerMap (· * ·) A A).charpoly.coeff s) *
      FormSeriesDotProduct u z i (fun j => PadicIntToPadicComplex₇ ((A ^ s *ᵥ e) j))

def PolydiscFourIndependentPoint : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → ∀ (h d : ℕ), 35 ≤ h →
  ∀ (ρ ε : ℝ), 0 < ρ → 0 < ε →
  ∀ (v u : Fin d → ℕ → (Fin h → ℂ_[q])),
    (∀ i, Filter.Tendsto (fun n => ‖v i n‖ * ρ ^ n) Filter.atTop (nhds 0)) →
    (∀ i n, u i (n + 1) = (((n + 1 : ℕ) : ℂ_[q]))⁻¹ • v i n) →
  ∀ (e0 : Fin h → ℤ_[q]) (z : Fin d → (Fin h → ℂ_[q]) → ℂ_[q]),
    (∀ i, L6_Tate (fun j => PadicIntToPadicComplex₇ (e0 j)) ε (z i)) →
    (∀ i om, InClosedPolydisc e0 ε om →
      ‖z i om‖ ≤ ρ ∧ om ⬝ᵥ L6_ev (v i) (z i om) = 0 ∧
      om ⬝ᵥ L6_ev (VectorSeriesDerivative (v i)) (z i om) ≠ 0 ∧
      ∀ t : ℂ_[q], ‖t‖ ≤ ρ → om ⬝ᵥ L6_ev (v i) t = 0 → t = z i om) →
  ∀ (A : Matrix (Fin h) (Fin h) ℤ_[q]) (N : Matrix (Fin h) (Fin h) ℚ_[q]),
    A.map PadicIntToPadicComplex₇ = PadicComplexMatrixExp (N.map (algebraMap ℚ_[q] ℂ_[q])) →
    (∀ i j, ‖N i j‖ < (q : ℝ) ^ (-(1 : ℝ) / ((q : ℝ) - 1))) →
    (∃ M, A = 1 + (q : ℤ_[q]) • M) →
    (∀ s : ℂ_[q], ‖s‖ ≤ 1 → ∀ om, InClosedPolydisc e0 ε om →
      InClosedPolydisc e0 ε (PadicComplexMatrixExp (s • N.map (algebraMap ℚ_[q] ℂ_[q])) *ᵥ om)) →
  ∀ ps : RingAut ℂ_[q], (∀ x, ‖ps x‖ = ‖x‖) →
    (∀ x : ℚ_[q], ps (algebraMap ℚ_[q] ℂ_[q] x) = algebraMap ℚ_[q] ℂ_[q] x) →
    (∀ (i : Fin d) (e : Fin h → ℤ_[q]), InClosedPolydisc e0 ε (fun j => PadicIntToPadicComplex₇ (e j)) →
      (∀ j, ∃ y, e j - e0 j = (q : ℤ_[q]) * y) →
      ps (FormSeriesDotProduct u z i (fun j => PadicIntToPadicComplex₇ (e j))) = FormSeriesDotProduct u z i (fun j => PadicIntToPadicComplex₇ ((A *ᵥ e) j))) →
  ∀ ph : RingAut ℂ_[q], (∀ x, ‖ph x‖ = ‖x‖) →
    (∀ x : ℚ_[q], ph (algebraMap ℚ_[q] ℂ_[q] x) = algebraMap ℚ_[q] ℂ_[q] x) →
    (∀ a a' : Fin d × Fin 4, a ≠ a' → ∃ om, InClosedPolydisc e0 ε om ∧
      LinearIndependent ℂ_[q] ![L6_ev (VectorSeriesConjugate ph a.2 (v a.1)) (FormFunctionConjugate ph a.2 (z a.1) om),
        L6_ev (VectorSeriesConjugate ph a'.2 (v a'.1)) (FormFunctionConjugate ph a'.2 (z a'.1) om)]) →
    (∀ (k : Fin 4) (i : Fin d),
      LinearIndependent ℂ_[q] (fun j : Fin h => fun n => VectorSeriesConjugate ph k (v i) n j)) →
    N ≠ 0 →
    (∀ (k : Fin 4) (i : Fin d), (∀ t : ℂ_[q], ‖t‖ ≤ ρ →
      (N.map (algebraMap ℚ_[q] ℂ_[q]))ᵀ *ᵥ L6_ev (VectorSeriesConjugate ph k (v i)) t ∈
        Submodule.span ℂ_[q] {L6_ev (VectorSeriesConjugate ph k (v i)) t,
          L6_ev (VectorSeriesDerivative (VectorSeriesConjugate ph k (v i))) t}) →
      ∃ ν : ℚ_[q], N = ν • 1) →
  ∃ e : Fin h → ℤ_[q], (∀ j, ∃ y, e j - e0 j = (q : ℤ_[q]) * y) ∧
    InClosedPolydisc e0 ε (fun j => PadicIntToPadicComplex₇ (e j)) ∧
    ∀ I : Finset (Fin d), I.card = 4 →
      LinearIndependent ℚ_[q] (fun i : I => L6_la' u z A i e)

end B
end PadicSections
