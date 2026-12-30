import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.PairedFlagStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement


namespace AbsoluteGrothendieck.ProPTreeDecomposition
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def GraphOfGroupsPairedFlagsAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    ∃ (k r : ℕ) (z : Fin k → F) (D : Fin r → Subgroup F) (o t : Fin k → Fin r) (a a' : Fin k → F)
      (gv nv : Fin r → ℕ) (α' β' : ∀ v, Fin (gv v) → D v) (y : ∀ v, Fin (nv v) → D v),
      GraphOf p x z D o t a a' gv nv α' β' y ∧ Paired z D o t a a' nv y ∧ GaloisEigenclassElements p ρ ⊆ Cusp z ∧
      (∀ s, MaxCyc (z s) ∧ WtC p ρ (z s) 1 ∧ OpenActsByCyclotomicOnClass p ρ (z s)) ∧
      ∀ v, ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (f : H1 → F) (ρ1 : H1 →* MulAut (D v)),
        TwistOn p ρ (D v) H1 h f ρ1 ∧ MarkedGaloisHypothesesAtEveryPrime p H1 (D v) ρ1 (α' v) (β' v) (y v) ∧
        GaloisEigenclassElements p ρ1 ⊆ Cusp (y v) ∧ (OnlyWeightsZeroOne p ρ → OnlyWeightsZeroOne p ρ1)

def ActsOnReducedProPTreeAtEveryPrime : Prop := 2 ≤ p →
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    orthogonalProcyclicHypotheses p g a b c → 0 < k →
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : CompactSpace V) (_ : T2Space V)
      (_ : TotallyDisconnectedSpace V) (_ : MulAction F V) (_ : ContinuousSMul F V) (o t : procyclicCosetSpace c → V),
      isProfiniteTreeModP p c V o t ∧ isReducedTree c V o t ∧
      ∃ (R : ℕ) (r : Fin R → V) (ωs : Fin k × Bool → Fin R) (xs : Fin k × Bool → F),
        Reps c o t r ωs xs ∧ ∃ (gv nv : Fin R → ℕ) (α β : ∀ ω, Fin (gv ω) → stabilizer F (r ω))
          (y : ∀ ω, Fin (nv ω) → stabilizer F (r ω)), (∀ ω, CuspsAreEdgeGroupsAtVertex p c r ωs xs ω (α ω) (β ω) (y ω)) ∧
          (∑ ω, gv ω) + k + 1 = g + R

end

end AbsoluteGrothendieck.ProPTreeDecomposition
