import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part16

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
def S1 : Prop := T1.ForallSurfaceTower fun p _ X => ∀ w L, L = fx (Qb p) X.T.af ⊤ → NormalizedValueCondition p w → (∀ a ∈ L, w a = X.v a) ∨ ∃ W, IsSpecialFibrePoint₂ p X.v W ∧ ∀ a ∈ ModelLocalRing L X.x W, w a ≤ 1 ∧ (W.valuation a < 1 → w a < 1)
def S2 : Prop := T1.ForallSurfaceTower fun p _ X => ∀ w y, LiesOverDiscBoundary p w y → ∃ s, IsSmoothWithCoordinate w X.D (fx _ X.T.af ⊤) s
def UnramifiedLayerBySimpleRoot : Prop := T1.ForallSurfaceTower fun p _ X => ∀ w (U O : OpenSubgroup X.P), NormalizedValueCondition p w → O ≤ U → X.TowerInertiaSet w ∩ U ⊆ O → ∃ (η : X.T.KK) (f : Polynomial (fx (Qb p) X.T.af U)), f.Monic ∧ (∀ i, w (f.coeff i) ≤ 1) ∧ f.aeval η = 0 ∧ w (f.derivative.aeval η) = 1 ∧
  adjoin (Qb p) (insert η (fx (Qb p) X.T.af U)) = fx (Qb p) X.T.af O
def S3 : Prop := T1.ForallSurfaceTower fun p _ X => ∀ w (U : OpenSubgroup X.P) (O : Subgroup X.P) s, NormalizedValueCondition p w → IsClosed (O : Set X.P) → O ≤ U → X.TowerInertiaSet w ∩ U ⊆ O → IsSmoothWithCoordinate w X.D (fx _ X.T.af U) s → IsSmoothWithCoordinate w X.D (fx _ X.T.af O) s
def SU : Prop := T1.ForallSurfaceTower fun p _ X => ∀ w y (U O : OpenSubgroup X.P), LiesOverDiscBoundary p w y → U.toSubgroup.Normal → B.ProPQuotientKernel p U.toSubgroup ≤ O → O ≤ U → ∃ s, IsSmoothWithCoordinate w X.D (fx _ X.T.af O) s
def OfW : Prop := S1 ∧ (H4 → UnramifiedLayerBySimpleRoot ∧ (CurvesPositiveChar.D0 → Z.TowerLayersStatement → S1 → S2)) ∧ (UnramifiedLayerBySimpleRoot → D.SL → S3) ∧ (S2 → S3 → inertiaFieldSmoothClause ∧ (InertiaFieldSmooth → B.ST → SU))
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
