import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.Statement

namespace AbsoluteGrothendieck.WittFrames
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ExistsCompleteCurveInstance : Prop :=
  ∃ (E : Type) (_ : NontriviallyNormedField E) (_ : IsUltrametricDist E) (_ : CompleteSpace E)
    (_ : IsAlgClosed E) (_ : CharP E p) (μ : ℕ → WittVector p E) (ξ : WittVector p E)
    (g gi : ℕ → Matrix (Fin 1) (Fin 1) (WittVector p E)),
    (∀ (j n : ℕ), ‖(μ j).coeff n‖ ≤ 1) ∧
    (∀ j : ℕ, (μ j).coeff 0 ≠ 0) ∧
    Filter.Tendsto (fun j : ℕ => ‖(μ j).coeff 0‖) Filter.atTop (nhds 1) ∧
    (∀ n : ℕ, ‖(ξ - (p : WittVector p E)).coeff n‖ < 1) ∧
    (∀ j : ℕ, WittVector.frobenius (μ (j + 1)) = μ j) ∧
    g 0 = 1 ∧
    (∀ j : ℕ, g j * gi j = 1) ∧
    (∀ i j : ℕ, i ≤ j → IsIntegralWittMatrix p (gi i * g j) ∧ IsIntegralWittMatrix p (μ i • (gi j * g i))) ∧
    (∀ j : ℕ, IsIntegralWittMatrix p (gi j * (g (j + 1)).map WittVector.frobenius) ∧
      IsIntegralWittMatrix p (ξ • ((gi (j + 1)).map WittVector.frobenius * g j))) ∧
    ¬ IsIntegralWittMatrix p (gi 1)

end
end AbsoluteGrothendieck.WittFrames
