import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Defs

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def EigensectionCountBoundAtEveryPrime : Prop := 2 ≤ p → ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M]
    [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F)
    (s : G1 →* RingAut Ω) (π : (Ω ≃ₐ[M] Ω) →* F) (D : Finset (Qb p)) (S : Finset (Place (Qb p) M)) (ε : ℕ → Qb p)
    (n R : ℕ) (b : Fin n → Place (Qb p) M) (x : Fin n → F) (e : Fin R → (⊤ : Subgroup F)),
    IsBranchLocusOverLine D S → Grp p S π → Eps p ε → IsCuspGeneratorFamily p ε S π b x → ProP p F → FreeSys p ⊤ R e → CuspValuesSumZeroPadicInt p x →
    Act p ρ1 ρ → Sec p M s → (∀ V ∈ S, Fx p s V) → IsConjugationAction₂ p s π ρ1 →
    (∀ σ : G1, s σ (algebraMap M Ω (algebraMap (RatFunc (Qb p)) M RatFunc.X)) =
      algebraMap M Ω (algebraMap (RatFunc (Qb p)) M RatFunc.X)) →
    Module.finrank (RatFunc (Qb p)) M * (D.card - 1) + 1 ≤ R ∧
      (Module.finrank (RatFunc (Qb p)) M * (D.card - 1) + 1 = R → HasHodgeTateWeightsLeOne p ρ ⊤)

end

end AbsoluteGrothendieck.CurveSurfaceGroup
