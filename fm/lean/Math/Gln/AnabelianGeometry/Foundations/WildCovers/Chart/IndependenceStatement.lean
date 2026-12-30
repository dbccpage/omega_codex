import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.PadicAnalysis.CanonicalCurveBranches

open Matrix

namespace PadicSections
namespace Y

def FourIndependenceLemma : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → ∀ (h d : ℕ), 35 ≤ h →
  ∀ (ρ ε : ℝ), 0 < ρ → 0 < ε →
  ∀ (v u : Fin d → ℕ → (Fin h → ℂ_[q])),
    (∀ i, Filter.Tendsto (fun n => ‖v i n‖ * ρ ^ n) Filter.atTop (nhds 0)) →
    (∀ i, Filter.Tendsto (fun n => ‖u i n‖ * ρ ^ n) Filter.atTop (nhds 0)) →
    (∀ i n, u i (n + 1) = (((n + 1 : ℕ) : ℂ_[q]))⁻¹ • v i n) →
  ∀ (e0 : Fin h → ℤ_[q]) (z : Fin d → (Fin h → ℂ_[q]) → ℂ_[q]),
    (∀ i, B.L6_Tate (fun j => B.PadicIntToPadicComplex₇ (e0 j)) ε (z i)) →
    (∀ i om, B.InClosedPolydisc e0 ε om →
      ‖z i om‖ ≤ ρ ∧ om ⬝ᵥ B.L6_ev (v i) (z i om) = 0 ∧
      om ⬝ᵥ B.L6_ev (B.VectorSeriesDerivative (v i)) (z i om) ≠ 0 ∧
      ∀ t : ℂ_[q], ‖t‖ ≤ ρ → om ⬝ᵥ B.L6_ev (v i) t = 0 → t = z i om) →
  ∀ (A : Matrix (Fin h) (Fin h) ℤ_[q]) (N : Matrix (Fin h) (Fin h) ℚ_[q]),
    A.map B.PadicIntToPadicComplex₇ = B.PadicComplexMatrixExp (N.map (algebraMap ℚ_[q] ℂ_[q])) →
    (∀ i j, ‖N i j‖ < (q : ℝ) ^ (-(1 : ℝ) / ((q : ℝ) - 1))) →
    (∃ M, A = 1 + (q : ℤ_[q]) • M) →
    (∀ s : ℂ_[q], ‖s‖ ≤ 1 → ∀ om, B.InClosedPolydisc e0 ε om →
      B.InClosedPolydisc e0 ε (B.PadicComplexMatrixExp (s • N.map (algebraMap ℚ_[q] ℂ_[q])) *ᵥ om)) →
  ∀ ps : RingAut ℂ_[q], (∀ x, ‖ps x‖ = ‖x‖) →
    (∀ x : ℚ_[q], ps (algebraMap ℚ_[q] ℂ_[q] x) = algebraMap ℚ_[q] ℂ_[q] x) →
    (∀ (i : Fin d) (e : Fin h → ℤ_[q]), B.InClosedPolydisc e0 ε (fun j => B.PadicIntToPadicComplex₇ (e j)) →
      (∀ j, ∃ y, e j - e0 j = (q : ℤ_[q]) * y) →
      ps (B.FormSeriesDotProduct u z i (fun j => B.PadicIntToPadicComplex₇ (e j))) = B.FormSeriesDotProduct u z i (fun j => B.PadicIntToPadicComplex₇ ((A *ᵥ e) j))) →
  ∀ ph : RingAut ℂ_[q], (∀ x, ‖ph x‖ = ‖x‖) →
    (∀ x : ℚ_[q], ph (algebraMap ℚ_[q] ℂ_[q] x) = algebraMap ℚ_[q] ℂ_[q] x) →
    (∀ a a' : Fin d × Fin 4, a ≠ a' → ∃ om, B.InClosedPolydisc e0 ε om ∧
      LinearIndependent ℂ_[q] ![B.L6_ev (B.VectorSeriesConjugate ph a.2 (v a.1)) (B.FormFunctionConjugate ph a.2 (z a.1) om),
        B.L6_ev (B.VectorSeriesConjugate ph a'.2 (v a'.1)) (B.FormFunctionConjugate ph a'.2 (z a'.1) om)]) →
    (∀ (k : Fin 4) (i : Fin d),
      LinearIndependent ℂ_[q] (fun j : Fin h => fun n => B.VectorSeriesConjugate ph k (v i) n j)) →
    N ≠ 0 →
    (∀ (k : Fin 4) (i : Fin d), (∀ t : ℂ_[q], ‖t‖ ≤ ρ →
      ¬ LinearIndependent ℂ_[q] ![(N.map (algebraMap ℚ_[q] ℂ_[q]))ᵀ *ᵥ B.L6_ev (B.VectorSeriesConjugate ph k (v i)) t,
        B.L6_ev (B.VectorSeriesConjugate ph k (v i)) t, B.L6_ev (B.VectorSeriesDerivative (B.VectorSeriesConjugate ph k (v i))) t]) →
      ∃ ν : ℚ_[q], N = ν • 1) →
  ∃ e : Fin h → ℤ_[q], (∀ j, ∃ y, e j - e0 j = (q : ℤ_[q]) * y) ∧
    B.InClosedPolydisc e0 ε (fun j => B.PadicIntToPadicComplex₇ (e j)) ∧
    ∀ I : Finset (Fin d), I.card = 4 →
      LinearIndependent ℚ_[q] (fun i : I => B.L6_la' u z A i e)

structure FourIndependenceData (q : ℕ) [Fact q.Prime] where
  h : ℕ
  d : ℕ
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
  hq : q ≠ 2
  hh : 35 ≤ h
  hρ : 0 < ρ
  hε : 0 < ε
  hv : ∀ i, Filter.Tendsto (fun n => ‖v i n‖ * ρ ^ n) Filter.atTop (nhds 0)
  hu : ∀ i, Filter.Tendsto (fun n => ‖u i n‖ * ρ ^ n) Filter.atTop (nhds 0)
  huv : ∀ i n, u i (n + 1) = (((n + 1 : ℕ) : ℂ_[q]))⁻¹ • v i n
  hz : ∀ i, B.L6_Tate (fun j => B.PadicIntToPadicComplex₇ (e0 j)) ε (z i)
  hzero : ∀ i om, B.InClosedPolydisc e0 ε om →
      ‖z i om‖ ≤ ρ ∧ om ⬝ᵥ B.L6_ev (v i) (z i om) = 0 ∧
      om ⬝ᵥ B.L6_ev (B.VectorSeriesDerivative (v i)) (z i om) ≠ 0 ∧
      ∀ t : ℂ_[q], ‖t‖ ≤ ρ → om ⬝ᵥ B.L6_ev (v i) t = 0 → t = z i om
  hAN : A.map B.PadicIntToPadicComplex₇ = B.PadicComplexMatrixExp (N.map (algebraMap ℚ_[q] ℂ_[q]))
  hN : ∀ i j, ‖N i j‖ < (q : ℝ) ^ (-(1 : ℝ) / ((q : ℝ) - 1))
  hA1 : ∃ M, A = 1 + (q : ℤ_[q]) • M
  hBB : ∀ s : ℂ_[q], ‖s‖ ≤ 1 → ∀ om, B.InClosedPolydisc e0 ε om →
      B.InClosedPolydisc e0 ε (B.PadicComplexMatrixExp (s • N.map (algebraMap ℚ_[q] ℂ_[q])) *ᵥ om)
  hps : ∀ x, ‖ps x‖ = ‖x‖
  ps_algebraMap_padic : ∀ x : ℚ_[q], ps (algebraMap ℚ_[q] ℂ_[q] x) = algebraMap ℚ_[q] ℂ_[q] x
  psi_lambda : ∀ (i : Fin d) (e : Fin h → ℤ_[q]), B.InClosedPolydisc e0 ε (fun j => B.PadicIntToPadicComplex₇ (e j)) →
      (∀ j, ∃ y, e j - e0 j = (q : ℤ_[q]) * y) →
      ps (B.FormSeriesDotProduct u z i (fun j => B.PadicIntToPadicComplex₇ (e j))) = B.FormSeriesDotProduct u z i (fun j => B.PadicIntToPadicComplex₇ ((A *ᵥ e) j))
  hph : ∀ x, ‖ph x‖ = ‖x‖
  ph_algebraMap_padic : ∀ x : ℚ_[q], ph (algebraMap ℚ_[q] ℂ_[q] x) = algebraMap ℚ_[q] ℂ_[q] x
  hb : ∀ a a' : Fin d × Fin 4, a ≠ a' → ∃ om, B.InClosedPolydisc e0 ε om ∧
      LinearIndependent ℂ_[q] ![B.L6_ev (B.VectorSeriesConjugate ph a.2 (v a.1)) (B.FormFunctionConjugate ph a.2 (z a.1) om),
        B.L6_ev (B.VectorSeriesConjugate ph a'.2 (v a'.1)) (B.FormFunctionConjugate ph a'.2 (z a'.1) om)]
  hG0 : ∀ (k : Fin 4) (i : Fin d),
      LinearIndependent ℂ_[q] (fun j : Fin h => fun n => B.VectorSeriesConjugate ph k (v i) n j)
  hN0 : N ≠ 0
  he : ∀ (k : Fin 4) (i : Fin d), (∀ t : ℂ_[q], ‖t‖ ≤ ρ →
      ¬ LinearIndependent ℂ_[q] ![(N.map (algebraMap ℚ_[q] ℂ_[q]))ᵀ *ᵥ B.L6_ev (B.VectorSeriesConjugate ph k (v i)) t,
        B.L6_ev (B.VectorSeriesConjugate ph k (v i)) t, B.L6_ev (B.VectorSeriesDerivative (B.VectorSeriesConjugate ph k (v i))) t]) →
      ∃ ν : ℚ_[q], N = ν • 1

namespace FourIndependenceData
variable {q : ℕ} [Fact q.Prime] (D : FourIndependenceData q)

noncomputable def MatrixOverPadicComplex : Matrix (Fin D.h) (Fin D.h) ℂ_[q] := D.N.map (algebraMap ℚ_[q] ℂ_[q])

def MemCongruencePolydisc (e : Fin D.h → ℤ_[q]) : Prop :=
  (∀ j, ∃ y, e j - D.e0 j = (q : ℤ_[q]) * y) ∧ B.InClosedPolydisc D.e0 D.ε (fun j => B.PadicIntToPadicComplex₇ (e j))

noncomputable def NN (f : (Fin D.h → ℂ_[q]) → ℂ_[q]) (om : Fin D.h → ℂ_[q]) : ℂ_[q] :=
  deriv (fun s : ℂ_[q] => f (B.PadicComplexMatrixExp (s • D.MatrixOverPadicComplex) *ᵥ om)) 0

noncomputable def KroneckerSumCharpoly : Polynomial ℚ_[q] :=
  (Matrix.kroneckerMap (· * ·) D.N (1 : Matrix (Fin D.h) (Fin D.h) ℚ_[q]) +
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin D.h) (Fin D.h) ℚ_[q]) D.N).charpoly

noncomputable def E0 (i : Fin D.d) (om : Fin D.h → ℂ_[q]) : ℂ_[q] :=
  ∑ k ∈ Finset.range (D.KroneckerSumCharpoly.natDegree + 1),
    algebraMap ℚ_[q] ℂ_[q] (D.KroneckerSumCharpoly.coeff k) * ((D.NN)^[k] (B.FormSeriesDotProduct D.u D.z i)) om

noncomputable def E (a : Fin D.d × ℕ) : (Fin D.h → ℂ_[q]) → ℂ_[q] :=
  B.FormFunctionConjugate D.ph a.2 (D.E0 a.1)

noncomputable def FourByFourMinor (I : Finset (Fin D.d)) (hI : I.card = 4) (om : Fin D.h → ℂ_[q]) : ℂ_[q] :=
  (Matrix.of fun k m : Fin 4 => D.E (I.orderEmbOfFin hI m, (k : ℕ)) om).det

noncomputable def conjugateFunctional (a : Fin D.d × ℕ) (om : Fin D.h → ℂ_[q]) : ℂ_[q] :=
  om ⬝ᵥ B.L6_ev (B.VectorSeriesConjugate D.ph a.2 (D.u a.1)) (B.FormFunctionConjugate D.ph a.2 (D.z a.1) om)

end FourIndependenceData
end Y
end PadicSections
