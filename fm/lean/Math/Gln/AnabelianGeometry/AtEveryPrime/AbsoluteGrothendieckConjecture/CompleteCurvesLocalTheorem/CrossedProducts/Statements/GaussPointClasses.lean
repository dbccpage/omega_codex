import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Statements.GaussPointClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Notation.Part02

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.W77
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def cjAtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (e : CrossedProductAtEveryPrime A) (v : X.F) : X.F := e.left * A.ρ1 e.right v * e.left⁻¹

abbrev glAtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (e : CrossedProductAtEveryPrime A) : padicAbsGaloisGroup p := ((e.right : A.G1) : padicAbsGaloisGroup p)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.W77

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime}

def IsCrossedEmbeddingOverAlgClosureAtEveryPrime (T : Pre0AtEveryPrime A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) : Prop :=
  ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)

def IsPtAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F) : Prop :=
  IsCrossedEmbeddingOverAlgClosureAtEveryPrime T G io ∧ io T.x ∉ G.C' ∧ isAlgebraicOverSubfield G.FF (io T.x) ∧
    G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ T.D ⊓ V ∧ ∀ a, σ.1 (io a) = io (T.a (q σ) a)

end

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.TowerFormsPoints

end
