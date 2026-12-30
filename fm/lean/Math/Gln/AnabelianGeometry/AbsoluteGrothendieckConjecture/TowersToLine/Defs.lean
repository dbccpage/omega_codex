import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.TowerDefs

namespace AbsoluteGrothendieck.TowerFormsPoints
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
section
variable {X : Ctx p} {A : Arith X}
def IsEmbeddingOverAlgClosure₃ (T : Pre0 A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) : Prop :=
  ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)
def IsPt (T : Pre0 A) (V : Subgroup X.F) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F) : Prop :=
  IsEmbeddingOverAlgClosure₃ T G io ∧ io T.x ∉ G.C' ∧ isAlgebraicOverSubfield G.FF (io T.x) ∧
    G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ T.D ⊓ V ∧ ∀ a, σ.1 (io a) = io (T.a (q σ) a)
def IsTowerFormAtPoint (A : Arith X) {M : Mod X} (z : Pt M) (x : z.G.CC) : Prop :=
  ∃ T : Pre A, T.Tower ∧ ∃ (io : T.KK →+* z.G.CC) (q : z.G.De → X.F), IsPt T.toPre0 M.V z.G io q ∧
    z.eta x = - z.G.hy fun δ => M.ab (q δ)
end
variable (p)

def VisibleFormCombinationOfTowerForms : Prop := ∀ (X : Ctx p) (A : Arith X), X.g = 0 → 3 ≤ X.n → NoStableNoncuspidalClass p X.ρ X.x →
    ∃ (M : Mod X) (z : Pt M), M.IsFull ∧ z.Level ∧ z.Alg A ∧ ∀ XX, z.Reps XX → ∀ y, z.IsVisible₂ y →
      ∃ (N : ℕ) (w : z.G.CC → ℕ), N ≠ 0 ∧ (∀ x ∈ XX, w x ≠ 0 → z.HasBlockPointAt x y ∧ IsTowerFormAtPoint A z x) ∧
        ∀ i k, (N : z.G.CC) * z.etaAt XX y i k = ∑ x ∈ XX, (w x : z.G.CC) * z.eta x i k
def PerfectnessStatement : Prop := ∀ (X : Ctx p) (_ : Arith X) (M : Mod X), 2 ≤ X.n → M.IsFull → M.Perfect
def RankFormula : Prop := ∀ (X : Ctx p) (M : Mod X), M.R + 2 * M.V.index = M.V.index * (2 * X.g + X.n) + 1

end
end AbsoluteGrothendieck.TowerFormsPoints
