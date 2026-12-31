import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.Defs

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

def eulerInverse {CC : Type} [Field CC] (f : PowerSeries CC) : PowerSeries CC :=
  PowerSeries.mk fun n => (n : CC)⁻¹ * PowerSeries.coeff n f

def memAllTateAlgebras {h : ℕ} (f : padicComplexPowerSeries p h) : Prop := ∀ r ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] h r

def isFrobeniusDifferenceDecomposition (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    {N : ℕ} (x : Fin N → Fin (d + 1 + e) → ℤ_[p]) (f μ : padicComplexPowerSeries p (d + 1 + e))
    (a : Fin N → MvPowerSeries (Fin 1) ℂ_[p]) (B : padicComplexPowerSeries p (d + 1 + e)) : Prop :=
  (∀ i, constantCoeff (a i) = 0) ∧ (∀ i l, up l (toV p (x i)) = 0) ∧
  (∀ I : Fin (d + 1 + e) →₀ ℕ, (∃ j : Fin (d + 1), I (Fin.castAdd e j) ≠ 0) → coeff I B = 0) ∧
  toFormalCoordinates c up f - C (p : ℂ_[p])⁻¹ * rescale (fun _ => (p : ℂ_[p])) (toFormalCoordinates c up f) =
    B + partialEulerOperator₂ (toFormalCoordinates c up μ) + ∑ i, oneVarSubst (a i) (linearFormInCoordinates c up (x i))

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
