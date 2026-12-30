import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.TowerDefs

namespace AbsoluteGrothendieck.TowerFormsPoints
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def IsEmbeddingOverAlgClosure₃AtEveryPrime (T : Pre0AtEveryPrime A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) : Prop :=
  ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)

def IsPtAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F) : Prop :=
  IsEmbeddingOverAlgClosure₃AtEveryPrime T G io ∧ io T.x ∉ G.C' ∧ isAlgebraicOverSubfield G.FF (io T.x) ∧
    G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ T.D ⊓ V ∧ ∀ a, σ.1 (io a) = io (T.a (q σ) a)

def IsTowerFormAtPointAtEveryPrime (A : ArithAtEveryPrime X) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) : Prop :=
  ∃ T : PreAtEveryPrime A, T.Tower ∧ ∃ (io : T.KK →+* z.G.CC) (q : z.G.De → X.F), IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io q ∧
    z.eta x = - z.G.hy fun δ => M.ab (q δ)

end
variable (p)

def VisibleFormCombinationOfTowerFormsAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), X.g = 0 → 3 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x →
    ∃ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull ∧ z.Level ∧ z.Alg A ∧ ∀ XX, z.Reps XX → ∀ y, z.IsVisible₂ y →
      ∃ (N : ℕ) (w : z.G.CC → ℕ), N ≠ 0 ∧ (∀ x ∈ XX, w x ≠ 0 → z.HasBlockPointAt x y ∧ IsTowerFormAtPointAtEveryPrime A z x) ∧
        ∀ i k, (N : z.G.CC) * z.etaAt XX y i k = ∑ x ∈ XX, (w x : z.G.CC) * z.eta x i k

def PerfectnessStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (_ : ArithAtEveryPrime X) (M : ModAtEveryPrime X), 2 ≤ X.n → M.IsFull → M.Perfect

def RankFormulaAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X), M.R + 2 * M.V.index = M.V.index * (2 * X.g + X.n) + 1

end

end AbsoluteGrothendieck.TowerFormsPoints
