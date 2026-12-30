import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PureWeightStatement

namespace AbsoluteGrothendieck.W71
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ThetaEigenvaluePureWeightOnSigmaAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T →
    ∀ (G : GaussField₂ p (d + 1)) (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
      (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (G.ext hL)) (res : isometricAutFixing A.H →* A.U), A.io = G.io → GaussFieldAbelConverse.IsRes A res →
    ∀ (V : Subgroup (padicInertiaSubgroup p)) (n : Fin R → PowerSeries G.CC) (w : ℤ), IsOpen (V : Set (padicInertiaSubgroup p)) →
    (∀ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) ∈ V → ∀ r,
      ∑ l, onZ G.io (beta p G.io G.θ c) (U (res σ) r l) *
        PowerSeries.rescale (G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)))
          (PowerSeries.map (σ.1 : G.CC →+* G.CC) (n l)) =
        PowerSeries.C (G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ w) * n r) →
    ∀ r, ThetaConnection (T.map (onS G.io (beta p G.io G.θ c))) n r = (w : PowerSeries G.CC) * n r

end

end AbsoluteGrothendieck.W71
