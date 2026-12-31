import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Statement


namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def MarkedGaloisHypothesesAtEveryPrime (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] (ρ : H0 →* MulAut F) {g n : ℕ} (α β : Fin g → F) (x : Fin n → F) : Prop :=
  FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ ∧ MarkSys p α β x ∧ Marked p ρ x

def SupportFinitelyManyProcyclicAtEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    ∃ (k : ℕ) (c : Fin k → F), k + 6 ≤ 6 * (2 * g + n - 1) ∧ (∀ i, MaxCyc (c i) ∧
      ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
        ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ConjCyc (c i) (ρ σ (c i))) ∧ GaloisEigenclassElements p ρ ⊆ Cusp c ∪ {1}

def CuspSupportOfNoStableClassAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    NoStableNoncuspidalClass p ρ x → GaloisEigenclassElements p ρ ⊆ Cusp x

def CuspSupportTripodAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    g = 0 → n = 3 → GaloisEigenclassElements p ρ ⊆ Cusp x

def UniformWeightsOfCuspSupportAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    GaloisEigenclassElements p ρ ⊆ Cusp x → OneDistributionPerCusp p H0 F ρ x ∧ UniformWeightsOpenGroups p H0 F ρ x ∧ (g = 0 → OnlyWeightsZeroOne p ρ)

def UniformWeightsOfNoStableClassAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    NoStableNoncuspidalClass p ρ x → OneDistributionPerCusp p H0 F ρ x ∧ UniformWeightsOpenGroups p H0 F ρ x ∧ (g = 0 → OnlyWeightsZeroOne p ρ)

end

end AbsoluteGrothendieck.CuspedSurfaceGroupWeights
