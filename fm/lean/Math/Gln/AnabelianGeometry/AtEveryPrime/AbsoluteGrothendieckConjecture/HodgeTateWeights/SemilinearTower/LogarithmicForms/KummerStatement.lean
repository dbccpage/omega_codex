import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.KummerStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.Statement

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def kummerFunctionsExistAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : Pre0AtEveryPrime A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)], IsOpen (V : Set X.F) → ∀ (l : X.F → ℤ_[p]), IsHom p V l →
    ∀ j : ℕ, ∃ (F : T.M V) (s : T.KK), F ≠ 0 ∧ s ^ (p ^ j) = (F : T.KK) ∧
      ∀ d ∈ T.D ⊓ V, T.a d s = algebraMap (Qb p) T.KK (algClosureRootOfUnity p j) ^ (PadicInt.toZModPow j (l d)).val * s

def kummerFunctionOrderAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : Pre0AtEveryPrime A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)], IsOpen (V : Set X.F) → ∀ (l : X.F → ℤ_[p]), IsHom p V l →
    ∀ (j : ℕ) (F : T.M V) (s : T.KK), F ≠ 0 → s ^ (p ^ j) = (F : T.KK) →
      (∀ d ∈ T.D ⊓ V, T.a d s = algebraMap (Qb p) T.KK (algClosureRootOfUnity p j) ^ (PadicInt.toZModPow j (l d)).val * s) →
      ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        PadicInt.toZModPow j ((FunctionFieldAdelesRiemannRoch.ord b F : ℤ) : ℤ_[p]) = PadicInt.toZModPow j (l ν)

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
