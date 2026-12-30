import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.Statement

namespace AbsoluteGrothendieck.UnramifiedTowerOpen
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : CurveHodgeTateWeights.R.CtxAtEveryPrime p} {A : CurveHodgeTateWeights.R.ArithAtEveryPrime X}

def WeightOneHomsAtEveryPrime (A : CurveHodgeTateWeights.R.ArithAtEveryPrime X) (V : Subgroup X.F) : Set (X.F → ℂ_[p]) :=
  {w | ContinuousOn w V ∧ (∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') ∧
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ V,
      A.ρ1 u v ∈ V ∧ w (A.ρ1 u v) = chi p u * (u : padicAbsGaloisGroup p) • w v}

def HasDifferentialFormAtEveryPrime (T : CurveHodgeTateWeights.R.Pre0AtEveryPrime A) (V : Subgroup X.F) (w : X.F → ℂ_[p]) (g : T.KK) : Prop :=
  ∃ (h : ℕ) (c : Fin h → ℂ_[p]) (P : X.F → Fin h → ℤ_[p]), (∀ i : Fin h, IsHom p V fun v : X.F => P v i) ∧
    (∀ v ∈ V, w v = form c (P v)) ∧ CrossedProductTowers.LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g]

def FrmAtEveryPrime (T : CurveHodgeTateWeights.R.Pre0AtEveryPrime A) (V : Subgroup X.F) : Set T.KK := {g | ∃ w ∈ WeightOneHomsAtEveryPrime A V, HasDifferentialFormAtEveryPrime T V w g}

def FormRatioFieldAtEveryPrime (T : CurveHodgeTateWeights.R.Pre0AtEveryPrime A) (V : Subgroup X.F) : IntermediateField (Qb p) T.KK :=
  IntermediateField.adjoin (Qb p) {z | ∃ g ∈ FrmAtEveryPrime T V, ∃ g' ∈ FrmAtEveryPrime T V, z = g / g'}

def TowerAtEveryPrime (T : CurveHodgeTateWeights.R.Pre0AtEveryPrime A) : Prop := ∀ z : T.KK, ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ z ∈ FormRatioFieldAtEveryPrime T V

def UnrAtEveryPrime (T : CurveHodgeTateWeights.R.Pre0AtEveryPrime A) : Prop := ∀ (O : Place (Qb p) T.KK) (d : X.F), T.MapsPlaceTo₄ d O O → d = 1

end
variable (p)

def UnramifiedTowerNotFreeAtEveryPrime : Prop := ∀ (X : CurveHodgeTateWeights.R.CtxAtEveryPrime p) (A : CurveHodgeTateWeights.R.ArithAtEveryPrime X) (T : CurveHodgeTateWeights.R.Pre0AtEveryPrime A), UnrAtEveryPrime T → TowerAtEveryPrime T →
    ¬ IsFreeProP p (⊤ : Subgroup T.D)

def OpenGroupStatementAtEveryPrime : Prop := ∀ (X : CurveHodgeTateWeights.R.CtxAtEveryPrime p) (A : CurveHodgeTateWeights.R.ArithAtEveryPrime X) (g : ℕ) (a b : Fin g → (⊤ : Subgroup X.F))
    (T : CurveHodgeTateWeights.R.Pre0AtEveryPrime A), SurfSys p ⊤ g a b → UnrAtEveryPrime T → TowerAtEveryPrime T → IsOpen (T.D : Set X.F)

end

end AbsoluteGrothendieck.UnramifiedTowerOpen
