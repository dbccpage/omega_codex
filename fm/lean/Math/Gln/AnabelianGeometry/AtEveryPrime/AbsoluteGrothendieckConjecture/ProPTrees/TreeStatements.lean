import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.TreeStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement


namespace AbsoluteGrothendieck.ProPTreeDecomposition
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX MulAction

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def VertexEdgeRelationWithUnitsAtEveryPrime : Prop := 2 ≤ p → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F) (V : Type)
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V]
    [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), ProP p F → SurfSys p ⊤ g a b → isProfiniteTreeModP p c V o t →
    (∀ s, MaxCyc (c s)) → isReducedTree c V o t → NoPartIsCoboundary p c o t →
    ∀ (R : ℕ) (r : Fin R → V) ωs xs, Reps c o t r ωs xs → ∃ ε : Fin k × Bool → ℤ_[p]ˣ,
      ∀ ω l, IsHom p (stabilizer F (r ω)) l →
        ∑ f ∈ Finset.univ.filter (fun f => ωs f = ω), (ε f : ℤ_[p]) * l ((xs f)⁻¹ * c f.1 * xs f) = 0

def StabilityStepAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    ∀ (c : F) (H : Subgroup (padicInertiaSubgroup p)), IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 →
      (∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ConjCyc c (ρ σ c)) → c ∈ GaloisEigenclassElements p ρ

end

end AbsoluteGrothendieck.ProPTreeDecomposition
