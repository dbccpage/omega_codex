import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.GradedSenMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TorsionPointFibre
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.L0 (chi dZ)
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint ConvergesOnOpenPolydisc₂ evZ fib)
open AbsoluteGrothendieck.ClosedSurfaceClasses (IsFreeSenModuleWithJetCondition)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def vz {h R : ℕ} (ζ : Fin h → ℂ_[p]) (m : Fin R → padicIntMvPowerSeries p h) : Fin R → ℂ_[p] := fun r => evZ p ζ (iA p (m r))
def ValueSpanAtPoint {h R : ℕ} (S : Set (Fin R → padicIntMvPowerSeries p h)) (ζ : Fin h → ℂ_[p]) : Submodule ℂ_[p] (Fin R → ℂ_[p]) :=
  Submodule.span ℂ_[p] (vz p ζ '' S)
def dv {h R : ℕ} (δ : Fin R → Fin h → ℤ_[p]) (ζ : Fin h → ℂ_[p]) : Fin R → ℂ_[p] :=
  fun r => evZ p ζ (iA p (th p (δ r))) - 1

def IsFibreCoordinates {h R n : ℕ} (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (ζ : Fin h → ℂ_[p])
    (Tz : Matrix (Fin R) (Fin R) ℂ_[p]) (dd : Fin R → ℂ_[p]) (C : Submodule ℂ_[p] (Fin R → ℂ_[p]))
    (H : Subgroup (padicInertiaSubgroup p)) (π : (Fin R → ℂ_[p]) →ₗ[ℂ_[p]] (Fin n → ℂ_[p])) (w : Fin n → ℕ)
    (dl : Fin n → ℂ_[p]) (y : Fin R → ℂ_[p]) : Prop :=
  IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ act.G ∧
  (∀ σ ∈ H, ∀ f, ConvergesOnOpenPolydisc₂ p f → evZ p ζ (semilinearSeriesAction₂ p act σ f) = σ • evZ p ζ f) ∧
  Function.Surjective π ∧ (∀ x, π x = 0 ↔ x ∈ C) ∧ (∀ l, w l ≤ 1) ∧
  (∀ x, x ⬝ᵥ dd = π x ⬝ᵥ dl) ∧ (∀ l, w l ≠ 0 → dl l = 0) ∧ (∀ σ ∈ H, ∀ l, σ • dl l = dl l) ∧ y ⬝ᵥ dd = 0 ∧
  (∀ σ ∈ H, ∀ x, fib p U ζ σ x ⬝ᵥ dd = σ • (x ⬝ᵥ dd)) ∧
  (∀ σ ∈ H, ∀ x, π (fib p U ζ σ x) = (fun l => chi p (σ : padicAbsGaloisGroup p) ^ w l * σ • π x l) +
    (AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅.padicLogLimit p (chi p (σ : padicAbsGaloisGroup p)) * σ • (x ⬝ᵥ dd)) • π y) ∧
  ((∀ x ∈ C, Tz *ᵥ x ∈ C) → ∀ x, π (Tz *ᵥ x) = (fun l => (w l : ℂ_[p]) * π x l) + (x ⬝ᵥ dd) • π y)

def FibreCoordinatesModuloSpanExist : Prop := 3 ≤ p → ∀ (d e R : ℕ) act c up U T δ S lam, IsFreeSenModuleWithJetCondition p d e R act c up U T δ S lam →
    ∀ H0 : Subgroup (padicInertiaSubgroup p), IsOpen (H0 : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H0, ∀ m, dZ p δ (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p δ m)) → (∀ m ∈ S, dZ p δ m = 0) →
    (∀ σ ∈ H0, ∀ m ∈ S, auxiliaryActionDatum p act U σ m ∈ Submodule.span (padicIntMvPowerSeries p (d + 1 + e)) S) →
    ∀ ζ : Fin (d + 1 + e) → ℂ_[p], IsPrimePowerTorsionPoint p ζ →
    ∃ (H : Subgroup (padicInertiaSubgroup p)) (n : ℕ) (π : (Fin R → ℂ_[p]) →ₗ[ℂ_[p]] (Fin n → ℂ_[p])) (w : Fin n → ℕ)
      (dl : Fin n → ℂ_[p]) (y : Fin R → ℂ_[p]), H ≤ H0 ∧
      IsFibreCoordinates p act U ζ (T.map (evZ p ζ)) (dv p δ ζ) (ValueSpanAtPoint p S ζ) H π w dl y

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TorsionPointFibre
