import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SplittingStatement

namespace AbsoluteGrothendieck.W71
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def EulerEigenvalueOnFunctionJets : Prop := 3 ≤ p → ∀ (d e : ℕ) act c up, openActionHodgeTateData p d e act c up →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (f : padicComplexPowerSeries p (d + 1 + e)) (w : ℤ) (k : ℕ), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ I, multiIndexTotalDegree I ≤ k → MvPowerSeries.coeff I (semilinearSeriesAction₂ p act σ f) =
      chi p (σ : padicAbsGaloisGroup p) ^ w * MvPowerSeries.coeff I f) →
    ∀ t u, isLogHodgeTateDecomposition p d e c up t u → ∀ I, multiIndexTotalDegree I ≤ k →
      MvPowerSeries.coeff I (senDerivation₂ p d e c t f) = (w : ℂ_[p]) * MvPowerSeries.coeff I f

def EquivariantMapCommutesTheta : Prop := 3 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (φ : Fin R → padicIntMvPowerSeries p (d + 1 + e)), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ r, ∑ l, U σ l r * φ l = openActionSubst p act σ (φ r)) →
    ∀ t u, isLogHodgeTateDecomposition p d e c up t u → ∀ r, senDerivation₂ p d e c t (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (φ r)) =
      ∑ l, T l r * MvPowerSeries.map (GaussFieldAbelConverse.zc p) (φ l)

def ArithmeticFormsExistDense : Prop := ∀ (g : ℕ) (G : GaussField₂ p g) (U : Subgroup (padicInertiaSubgroup p)), IsOpen (U : Set (padicInertiaSubgroup p)) →
    ∀ (S : Finset G.CC) (ε : ℝ), 0 < ε → ∃ (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC)
      (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (G.ext hL)), A.io = G.io ∧ A.U = U ∧
      ∀ x ∈ S, ∃ y ∈ A.H, ‖x - y‖ < ε

def Act_Cut : Prop := ∀ (d e : ℕ) act c up, openActionHodgeTateData p d e act c up → ∀ (CC : Type) [NontriviallyNormedField CC]
    [CharZero CC] (io : ℂ_[p] →+* CC) (t : Fin (d + 1) → CC) (σ : CC →+* CC) (u : padicInertiaSubgroup p), u ∈ act.G →
    (∀ a, σ (io a) = io ((u : padicAbsGaloisGroup p) • a)) → (∀ j, σ (t j) = t j) → ∀ f : padicComplexPowerSeries p (d + 1 + e),
      PowerSeries.rescale (io (chi p u)) (PowerSeries.map σ (onS io (beta p io t c) f)) =
        onS io (beta p io t c) (semilinearSeriesAction₂ p act u f)

end
end AbsoluteGrothendieck.W71
