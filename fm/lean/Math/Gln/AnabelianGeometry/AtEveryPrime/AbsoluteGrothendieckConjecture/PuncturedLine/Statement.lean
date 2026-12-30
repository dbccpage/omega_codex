import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement

namespace AbsoluteGrothendieck.PuncturedLineGroup
open NumberField IsDedekindDomain AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights Polynomial
open AbsoluteGrothendieck.DegreeOnePrimeRigidity (Hat Val)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ IsPlaceOverPoint AtI Ine Geo ClosedCyclicSubgroup₂ Eps Pre0 IsCyclotomicMarking Dcl Full Imm Gam)
open AbsoluteGrothendieck.GenusZeroProLGluing (Can CanI Out IsEmbeddingOverBase IsMarkedMapWithInfinity)

noncomputable section

def LocalTheoremConverseAtEveryPrime (p : ℕ) [Fact p.Prime] : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (KK : Type) [Field KK] [Algebra (Qb p) KK] (ac : E →* RingAut KK),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → 1 ≤ n → 3 ≤ 2 * g + n →
    ProfiniteSurfaceGroupLocal.PreAll α β x → ProfiniteSurfaceGroupLocal.MkAll p π x → ProfiniteSurfaceGroupLocal.IsSemilinearTowerAction₂ p π ⊥ x g ac →
    (∀ U : Subgroup π.ker, ProfiniteSurfaceGroupLocal.IsOpenNormalInExtension p π U → ProfiniteSurfaceGroupLocal.QuotientIsMarkedExtension p π x U) ∧
    ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → ∃ U ≤ N, ProfiniteSurfaceGroupLocal.IsOpenNormalInExtension p π U ∧ ProfiniteSurfaceGroupLocal.HypW p π x U
variable (p : ℕ) [Fact p.Prime]

def ProPTowerIsCurveTowerAtEveryPrime : Prop := 2 ≤ p → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (KK : Type) [Field KK] [Algebra (Qb p) KK] (ac : E →* RingAut KK),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → ProP p π.ker → MarkSys p α β x →
    (∀ e : E, ProfiniteSurfaceGroupLocal.PreservesCuspClasses₂ x (MulAut.conjNormal e)) → ProfiniteSurfaceGroupLocal.IsSemilinearTowerAction₂ p π ⊥ x g ac → CrossedProductExtension.IsCurveE p π.ker.subtype π x g

end

end AbsoluteGrothendieck.PuncturedLineGroup
