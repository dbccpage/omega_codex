import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.Statement

namespace AbsoluteGrothendieck.UnramifiedTowerOpen
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : CurveHodgeTateWeights.R.Ctx p} {A : CurveHodgeTateWeights.R.Arith X}
def WeightOneHoms (A : CurveHodgeTateWeights.R.Arith X) (V : Subgroup X.F) : Set (X.F → ℂ_[p]) :=
  {w | ContinuousOn w V ∧ (∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') ∧
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ V,
      A.ρ1 u v ∈ V ∧ w (A.ρ1 u v) = chi p u * (u : padicAbsGaloisGroup p) • w v}
def HasDifferentialForm (T : CurveHodgeTateWeights.R.Pre0 A) (V : Subgroup X.F) (w : X.F → ℂ_[p]) (g : T.KK) : Prop :=
  ∃ (h : ℕ) (c : Fin h → ℂ_[p]) (P : X.F → Fin h → ℤ_[p]), (∀ i : Fin h, IsHom p V fun v : X.F => P v i) ∧
    (∀ v ∈ V, w v = form c (P v)) ∧ CrossedProductTowers.LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g]
def Frm (T : CurveHodgeTateWeights.R.Pre0 A) (V : Subgroup X.F) : Set T.KK := {g | ∃ w ∈ WeightOneHoms A V, HasDifferentialForm T V w g}
def FormRatioField (T : CurveHodgeTateWeights.R.Pre0 A) (V : Subgroup X.F) : IntermediateField (Qb p) T.KK :=
  IntermediateField.adjoin (Qb p) {z | ∃ g ∈ Frm T V, ∃ g' ∈ Frm T V, z = g / g'}
def Tower (T : CurveHodgeTateWeights.R.Pre0 A) : Prop := ∀ z : T.KK, ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ z ∈ FormRatioField T V
def Unr (T : CurveHodgeTateWeights.R.Pre0 A) : Prop := ∀ (O : Place (Qb p) T.KK) (d : X.F), T.MapsPlaceTo₄ d O O → d = 1
end
variable (p)

def UnramifiedTowerNotFree : Prop := ∀ (X : CurveHodgeTateWeights.R.Ctx p) (A : CurveHodgeTateWeights.R.Arith X) (T : CurveHodgeTateWeights.R.Pre0 A), Unr T → Tower T →
    ¬ IsFreeProP p (⊤ : Subgroup T.D)

def OpenGroupStatement : Prop := ∀ (X : CurveHodgeTateWeights.R.Ctx p) (A : CurveHodgeTateWeights.R.Arith X) (g : ℕ) (a b : Fin g → (⊤ : Subgroup X.F))
    (T : CurveHodgeTateWeights.R.Pre0 A), SurfSys p ⊤ g a b → Unr T → Tower T → IsOpen (T.D : Set X.F)

end
end AbsoluteGrothendieck.UnramifiedTowerOpen
