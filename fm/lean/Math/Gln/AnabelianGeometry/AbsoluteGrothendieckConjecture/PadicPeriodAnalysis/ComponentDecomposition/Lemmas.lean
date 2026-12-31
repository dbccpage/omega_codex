import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.BaseData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.TateAlgebra

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

open Finset

noncomputable section

section PartA

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def classComponentsUnique (S : W4Base p Cp G) : Prop :=
  W4Norm S → ∀ (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS),
    (∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b) →
    ∑ b ∈ s, S.mono b (f b) = 0 → ∀ b ∈ s, f b = 0

def quotientNormEqMaxComponent (S : W4Base p Cp G) : Prop :=
  W4Norm S → ∀ (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS),
    (∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b) →
    (∀ b ∈ s, f b ∈ S.PolydiscTateAlgebra ⊤) →
    ∀ b ∈ s, S.gauss (f b) ≤ S.qnorm (∑ c ∈ s, S.mono c (f c))

end PartA

def translationGaussIsometry : Prop :=
  ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] (g : ℕ)
    (ρ : Fin g → ℝ), (∀ i, 0 < ρ i) → ∀ (δ : Fin g → C), (∀ i, ‖δ i‖ ≤ ρ i) →
    ∀ P : MvPolynomial (Fin g) C,
      AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.polyradiusGaussNorm ρ
          ((MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (δ i)) P :
            MvPolynomial (Fin g) C) : MvPowerSeries (Fin g) C) =
        AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.polyradiusGaussNorm ρ (P : MvPowerSeries (Fin g) C)

def classProjectorBound : Prop :=
  ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
    (Φ : Type) [NormedField Φ] [IsUltrametricDist Φ] [NormedAlgebra C Φ],
    (∀ S : Finset C, ∃ x : C, ‖x‖ ≤ 1 ∧ ∀ s ∈ S, ‖s‖ ≤ 1 → 1 ≤ ‖x - s‖) →
    ∀ (p : ℕ), p.Prime → ‖(p : C)‖ = (p : ℝ)⁻¹ →
    ∀ (k g : ℕ) (c : C), c ≠ 0 → ‖c‖ < 1 → (p : ℝ)⁻¹ ≤ ‖c‖ ^ (p ^ k) →
    ∀ (S : Finset (Fin g → ℤ)) (φ : (Fin g → ℤ) → Φ) (M : ℝ),
      (∀ Y : Fin g → C, (∀ i, ‖Y i - 1‖ ≤ ‖c‖) →
        ‖∑ m ∈ S, φ m * algebraMap C Φ (∏ i, Y i ^ m i)‖ ≤ M) →
      ∀ a : Fin g → ℤ,
        ‖∑ m ∈ S with ∀ i, ((p ^ k : ℕ) : ℤ) ∣ m i - a i, φ m‖ ≤ (p : ℝ) ^ g * M

def componentBoundQuotientConj : Prop :=
  ∀ (Ψ : Type) [NormedField Ψ] (Γ : Type) [Group Γ] [Fintype Γ] [MulSemiringAction Γ Ψ],
    (∀ (γ : Γ) (x : Ψ), ‖γ • x‖ = ‖x‖) →
    ∀ (A : Type) [Fintype A] (br : A → Ψ) (R : Subring Ψ), (∀ (γ : Γ), ∀ x ∈ R, γ • x ∈ R) →
    ∀ K : ℝ, (∀ x : A → Ψ, (∀ a (γ : Γ), γ • x a = x a) → ∑ a, br a * x a ∈ R →
        ∀ a, ‖x a‖ ≤ K * ‖∑ b, br b * x b‖) →
    ∀ x : A → Ψ, (∀ a (γ : Γ), γ • x a = x a) →
      ∀ r ∈ R, ∀ r' ∈ R, r' ≠ 0 → ∑ a, br a * x a = r / r' →
        ∀ a, ‖x a‖ ≤ K * ‖∑ b, br b * x b‖

def componentBoundViaTrace : Prop :=
  ∀ (Ψ Ψ' : Type) [NormedField Ψ] [NormedField Ψ'] [IsUltrametricDist Ψ'] [NormedAlgebra Ψ Ψ']
    [FiniteDimensional Ψ Ψ'],
    (∀ y : Ψ', ‖Algebra.trace Ψ Ψ' y‖ ≤ ‖y‖) →
    ∀ (Ψ0' : Subfield Ψ'), (∀ y ∈ Ψ0', algebraMap Ψ Ψ' (Algebra.trace Ψ Ψ' y) ∈ Ψ0') →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : Module.Basis ι Ψ Ψ') (e' : ι → Ψ'),
    (∀ i j, Algebra.trace Ψ Ψ' (e i * e' j) = if i = j then 1 else 0) →
    (∀ i, e i ∈ Ψ0') → (∀ i, e' i ∈ Ψ0') →
    ∀ (A : Type) [Fintype A] (br : A → Ψ) (K : ℝ),
      (∀ x : A → Ψ, (∀ a, algebraMap Ψ Ψ' (x a) ∈ Ψ0') →
        ∀ a, ‖x a‖ ≤ K * ‖∑ b, br b * x b‖) →
      ∀ x : A → Ψ', (∀ a, x a ∈ Ψ0') →
        ∀ a, ‖x a‖ ≤ K * (⨆ i, ‖e i‖) * (⨆ i, ‖e' i‖) *
            ‖∑ b, algebraMap Ψ Ψ' (br b) * x b‖

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
