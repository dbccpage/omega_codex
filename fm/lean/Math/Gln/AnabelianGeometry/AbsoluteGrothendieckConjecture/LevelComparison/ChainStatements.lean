import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Statement

namespace AbsoluteGrothendieck.LevelTreeComparison
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def TreeComparison : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N N' : Subgroup π.ker, IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' →
      (∀ V' ∈ LevelVertices π x N', Im p N V' ∈ LevelVertices π x N ∨ Im p N V' ∈ LevelFlags π x N ∨ Im p N V' = Op p N) ∧
      (∀ C' ∈ LevelEdges π x N', Im p N C' ∈ LevelFlags π x N ∨ Im p N C' = Op p N) ∧ (∀ C' ∈ LevelCusps π x N', Im p N C' ∈ LevelCusps π x N) ∧
      (∀ C' ∈ LevelCusps π x N', ∀ C'' ∈ LevelCusps π x N', Im p N C' = Im p N C'' → ∃ o ∈ Op p N, C'' = cj o C') ∧
      ∀ V ∈ LevelVertices π x N, (∃ V' ∈ LevelVertices π x N', Im p N V' = V) ∧
        (∀ V' ∈ LevelVertices π x N', Im p N V' = V → (∀ V'' ∈ LevelVertices π x N', Im p N V'' = V → ∃ o ∈ Op p N, V'' = cj o V') ∧
          (∀ s ∈ nz N, CentralisesModProPResidual p N' V' s → CentralisesModProPResidual p N V s) ∧
          ∀ s ∈ nz N', CentralisesModProPResidual p N V s → ∃ o ∈ Op p N, CentralisesModProPResidual p N' V' (o * s)) ∧
        ∀ X ∈ LevelFlags π x N, X ≤ V → ∃ (m : ℕ) (A : Fin (m + 1) → Subgroup π.ker) (B : Fin m → Subgroup π.ker)
          (X' : Subgroup π.ker), Chain π x N N' V X m A B X' ∧
          ∀ (m2 : ℕ) (A2 : Fin (m2 + 1) → Subgroup π.ker) (B2 : Fin m2 → Subgroup π.ker) (X2 : Subgroup π.ker),
            Chain π x N N' V X m2 A2 B2 X2 → ∃ h : m = m2,
              (∀ i : Fin (m + 1), ∃ o ∈ Op p N, A2 (i.cast (congrArg (· + 1) h)) = cj o (A i)) ∧
              (∀ i : Fin m, ∃ o ∈ Op p N, B2 (i.cast h) = cj o (B i) ∧
                A2 (i.cast h).castSucc = cj o (A i.castSucc) ∧ A2 (i.cast h).succ = cj o (A i.succ)) ∧
              ∃ o ∈ Op p N, X2 = cj o X' ∧ A2 (Fin.last m2) = cj o (A (Fin.last m))
def ChainsModProPResidual : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N N' : Subgroup π.ker, IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' →
      (∀ C' ∈ LevelCusps π x N', ∀ C'' ∈ LevelCusps π x N', Im p N C' = Im p N C'' → ∃ o ∈ Op p N, C'' = cj o C') ∧
      ∀ V ∈ LevelVertices π x N, ∀ X ∈ LevelFlags π x N, X ≤ V → ∃ (m : ℕ) (A : Fin (m + 1) → Subgroup π.ker) (B : Fin m → Subgroup π.ker)
          (X' : Subgroup π.ker), Chain π x N N' V X m A B X' ∧
          ∀ (m2 : ℕ) (A2 : Fin (m2 + 1) → Subgroup π.ker) (B2 : Fin m2 → Subgroup π.ker) (X2 : Subgroup π.ker),
            Chain π x N N' V X m2 A2 B2 X2 → ∃ h : m = m2,
              (∀ i : Fin (m + 1), ∃ o ∈ Op p N, A2 (i.cast (congrArg (· + 1) h)) = cj o (A i)) ∧
              (∀ i : Fin m, ∃ o ∈ Op p N, B2 (i.cast h) = cj o (B i) ∧
                A2 (i.cast h).castSucc = cj o (A i.castSucc) ∧ A2 (i.cast h).succ = cj o (A i.succ)) ∧
              ∃ o ∈ Op p N, X2 = cj o X' ∧ A2 (Fin.last m2) = cj o (A (Fin.last m))

end
end AbsoluteGrothendieck.LevelTreeComparison
