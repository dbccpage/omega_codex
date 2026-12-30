import Mathlib

namespace AbsoluteGrothendieck.WittFrames
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def IsIntegralWittMatrix {E : Type} [NormedField E] {h : ℕ} (M : Matrix (Fin h) (Fin h) (WittVector p E)) : Prop :=
  ∀ (i j : Fin h) (n : ℕ), ‖(M i j).coeff n‖ ≤ 1

def FrameExistence : Prop :=
  ∀ (E : Type) [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [IsAlgClosed E] [CharP E p] (h : ℕ) (μ : ℕ → WittVector p E) (ξ : WittVector p E)
    (g gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p E)),
    (∀ (j n : ℕ), ‖(μ j).coeff n‖ ≤ 1) →
    (∀ j : ℕ, (μ j).coeff 0 ≠ 0) →
    Filter.Tendsto (fun j : ℕ => ‖(μ j).coeff 0‖) Filter.atTop (nhds 1) →
    (∀ n : ℕ, ‖(ξ - (p : WittVector p E)).coeff n‖ < 1) →
    (∀ j : ℕ, WittVector.frobenius (μ (j + 1)) = μ j) →
    g 0 = 1 →
    (∀ j : ℕ, g j * gi j = 1) →
    (∀ i j : ℕ, i ≤ j → IsIntegralWittMatrix p (gi i * g j) ∧ IsIntegralWittMatrix p (μ i • (gi j * g i))) →
    (∀ j : ℕ, IsIntegralWittMatrix p (gi j * (g (j + 1)).map WittVector.frobenius) ∧
      IsIntegralWittMatrix p (ξ • ((gi (j + 1)).map WittVector.frobenius * g j))) →
    ∃ f fi : Matrix (Fin h) (Fin h) (WittVector p E), f * fi = 1 ∧
      (∀ j : ℕ, IsIntegralWittMatrix p (gi j * f) ∧ IsIntegralWittMatrix p (μ j • (fi * g j))) ∧
      IsIntegralWittMatrix p (fi * f.map WittVector.frobenius)

end
end AbsoluteGrothendieck.WittFrames
