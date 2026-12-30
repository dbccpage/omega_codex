import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement


namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def GenusZeroStatementAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    g = 0 → OnlyWeightsZeroOne p ρ

def GenusZeroSupportStructureAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    g = 0 → ∀ b0 : Fin n, ∃ (k : ℕ) (c : Fin k → F) (I : Fin k → Finset (Fin n)) (u : Fin k → ℤ_[p]ˣ),
      k + 3 ≤ n ∧ GaloisEigenclassElements p ρ ⊆ Cusp x ∪ Cusp c ∧ (∀ j, MaxCyc (c j) ∧ c j ∉ Cusp x ∧ WtC p ρ (c j) 1 ∧
        b0 ∉ I j ∧ 2 ≤ (I j).card ∧ (I j).card + 2 ≤ n ∧
        ∀ l, IsHom p ⊤ l → l (c j) = (u j : ℤ_[p]) * ∑ b ∈ I j, l (x b)) ∧
      Function.Injective I ∧ ∀ j j', I j ⊆ I j' ∨ I j' ⊆ I j ∨ Disjoint (I j) (I j')

def LinkStatementAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    GaloisEigenclassElements p ρ ⊆ Cusp x → OnlyWeightsZeroOne p ρ → AbsoluteGrothendieck.SenOperatorDepthTwo.homSpannedByWeightsZeroOne p H0 F ρ ∧ TwistN p H0 F ρ x (g + n - 1)

def RestrictionStatementAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    ∀ (V : Subgroup F) (g' n' : ℕ) (α' β' : Fin g' → V) (y : Fin n' → V), IsOpen (V : Set F) →
      MarkSys p α' β' y → CuspsOf x V y →
      ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (ρ1 : H1 →* MulAut V),
        (∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h σ.2⟩ v) ∧ MarkedGaloisHypothesesAtEveryPrime p H1 V ρ1 α' β' y ∧
        (GaloisEigenclassElements p ρ ⊆ Cusp x → GaloisEigenclassElements p ρ1 ⊆ Cusp y) ∧ (OnlyWeightsZeroOne p ρ → OnlyWeightsZeroOne p ρ1)

end

end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
