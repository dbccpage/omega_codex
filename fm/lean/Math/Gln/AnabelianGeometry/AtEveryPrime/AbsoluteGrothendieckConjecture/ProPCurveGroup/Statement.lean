import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def WeightsZeroOrOneAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (g n : ℕ)
    (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    (∀ U : Subgroup F, IsOpen (U : Set F) → HasHodgeTateWeightsLeOne p ρ U) → OnlyWeightsZeroOne p ρ

def CurveGroupMarkedTypeAtEveryPrime : Prop := 2 ≤ p → ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (π : (Ω ≃ₐ[M] Ω) →* F) (S : Finset (Place (Qb p) M)) (ε : ℕ → (Qb p)) (n : ℕ) (b : Fin n → Place (Qb p) M) (x : Fin n → F),
    Grp p S π → Eps p ε → IsCuspGeneratorFamily p ε S π b x → ProP p F ∧
    ∃ (α β : Fin (gen (Qb p) M) → F) (x' : Fin n → F), (∀ c : Fin n, IsConj (x c) (x' c)) ∧ Pre p α β x' ∧
      (1 ≤ n → 3 ≤ 2 * gen (Qb p) M + n → MarkSys p α β x')

def HomologyHodgeTateWeightsLeOneAtEveryPrime : Prop := 2 ≤ p → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g n : ℕ) (x : Fin n → F),
    Act p ρ1 ρ → IsCurve1 p ρ1 x g → ∀ U : Subgroup F, IsOpen (U : Set F) → HasHodgeTateWeightsLeOne p ρ U

def CurveGroupLocalTheoremConverseAtEveryPrime : Prop := 2 ≤ p → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g n : ℕ) (x : Fin n → F)
    (c0 : Fin n), 3 ≤ 2 * g + n → Act p ρ1 ρ → IsCurve1 p ρ1 x g →
    ∃ (α β : Fin g → F) (x' : Fin n → F), (∀ c : Fin n, IsConj (x c) (x' c)) ∧ x' c0 = x c0 ∧
      MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x' ∧ Ext p ρ1 ρ x' ∧ HasHodgeTateHomology ρ1 ∧ OnlyWeightsZeroOne p ρ ∧ IsCurve1 p ρ1 x' g

end

end AbsoluteGrothendieck.CurveSurfaceGroup
