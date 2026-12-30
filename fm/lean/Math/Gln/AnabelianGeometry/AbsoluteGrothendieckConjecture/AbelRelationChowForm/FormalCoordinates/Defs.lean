import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.LogBoundedDerivation

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.L0

noncomputable section

def mvPowerSeriesExp {σ K : Type} [Field K] [CharZero K] (φ : MvPowerSeries σ K) : MvPowerSeries σ K :=
  PowerSeries.subst φ (PowerSeries.exp K)

def mvPowerSeriesLog {σ K : Type} [Field K] [CharZero K] (u : MvPowerSeries σ K) : MvPowerSeries σ K :=
  PowerSeries.subst (u - 1) (PowerSeries.log K)

def oneVarSubst {σ K : Type} [Field K] (g : MvPowerSeries (Fin 1) K) (L : MvPowerSeries σ K) :
    MvPowerSeries σ K :=
  subst (fun _ : Fin 1 => L) g

variable {p : ℕ} [Fact p.Prime] {d e : ℕ}

def frobeniusSubstCp {h : ℕ} (f : padicComplexPowerSeries p h) : padicComplexPowerSeries p h := subst (fun i => (1 + X i : padicComplexPowerSeries p h) ^ p - 1) f

def partialEulerOperator₂ (G : padicComplexPowerSeries p (d + 1 + e)) : padicComplexPowerSeries p (d + 1 + e) :=
  ∑ j : Fin (d + 1), X (Fin.castAdd e j) * pderiv (R := ℂ_[p]) (Fin.castAdd e j) G

def coordinateGaloisTwist (σ : padicInertiaSubgroup p) (G : padicComplexPowerSeries p (d + 1 + e)) : padicComplexPowerSeries p (d + 1 + e) :=
  rescale (cyclotomicEigenvalue d e σ) (map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) G)

def oneVarGaloisTwist (σ : padicInertiaSubgroup p) (g : MvPowerSeries (Fin 1) ℂ_[p]) : MvPowerSeries (Fin 1) ℂ_[p] :=
  rescale (fun _ => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) (map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) g)

def substExpSubOne₂ (ν : padicIntMvPowerSeries p 1) : MvPowerSeries (Fin 1) ℂ_[p] :=
  subst (fun _ : Fin 1 => mvPowerSeriesExp (X 0 : MvPowerSeries (Fin 1) ℂ_[p]) - 1) (map (rankOneBaseCp p).ι ν)

def lineEval {CC : Type} [Field CC] {h : ℕ} (io : ℂ_[p] →+* CC) (t : Fin h → CC) (G : padicComplexPowerSeries p h) :
    PowerSeries CC :=
  subst (fun k : Fin h => PowerSeries.C (t k) * PowerSeries.X) (map io G)

section Coord
variable (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))

def formalCoordinate : Fin (d + 1 + e) → padicComplexPowerSeries p (d + 1 + e) := invMatrixLogCoordinate c up

def fromFormalCoordinates (G : padicComplexPowerSeries p (d + 1 + e)) : padicComplexPowerSeries p (d + 1 + e) := subst (formalCoordinate c up) G

def logInFormalCoordinates (i : Fin (d + 1 + e)) : padicComplexPowerSeries p (d + 1 + e) :=
  ∑ k, C (linearFormMatrix c up i k) * X k

def toFormalCoordinates (f : padicComplexPowerSeries p (d + 1 + e)) : padicComplexPowerSeries p (d + 1 + e) :=
  subst (fun i => mvPowerSeriesExp (logInFormalCoordinates c up i) - 1) f

def linearFormInCoordinates (x : Fin (d + 1 + e) → ℤ_[p]) : padicComplexPowerSeries p (d + 1 + e) :=
  ∑ k, C (appendedLinearForms c up k (toV p x)) * X k

def formalCoordinateDerivative (k : Fin (d + 1 + e)) (f : padicComplexPowerSeries p (d + 1 + e)) : padicComplexPowerSeries p (d + 1 + e) :=
  ∑ i, C (linearFormMatrix c up i k) * ((1 + X i) * pderiv (R := ℂ_[p]) i f)

def coordinatePointOfBeta {CC : Type} [Field CC] (io : ℂ_[p] →+* CC) (β : (Fin (d + 1 + e) → ℤ_[p]) → CC) :
    Fin (d + 1 + e) → CC :=
  fun k => ∑ i, io (linearFormMatrixInv c up k i) * β (Pi.single i 1)
end Coord

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
