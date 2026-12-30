import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.GroupStatements

namespace AbsoluteGrothendieck.LevelTreeComparison
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Eq_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N N' : Subgroup π.ker, IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' →
      (∀ V' ∈ LevelVertices π x N', ¬ HasNonvanishingFlag π x N N' V' → Im p N V' = Op p N) ∧
      (∀ (U : Subgroup π.ker) (f : Subgroup π.ker → Prop), IsOpen (U : Set π.ker) → Op p N ≤ U → U ≤ N →
        (∀ W ∈ LevelVertices π x N', ∀ u ∈ U, f (cj u W) ↔ f W) →
        (∀ X V1 V2 : Subgroup π.ker, Ends π x N' X V1 V2 → Im p N X ≠ Op p N → (f V1 ↔ f V2)) →
        ∀ V1 V2 : Subgroup π.ker, HasNonvanishingFlag π x N N' V1 → HasNonvanishingFlag π x N N' V2 → (f V1 ↔ f V2)) ∧
      (∀ (V' O : Subgroup π.ker) (γ m ρ al : ℕ) (z : Fin m → (N ⊓ nz V' : Subgroup π.ker))
        (X : Fin m → Subgroup π.ker) (a : Fin al → Fin m), V' ∈ LevelVertices π x N' → LsF π x N' V' (N ⊓ nz V') O z X →
        Function.Injective a → (∀ j : Fin m, Im p N (X j) ≠ Op p N ↔ ∃ i : Fin al, a i = j) → 1 ≤ al →
        HasCharacterRank p (Op p N') (N ⊓ nz V') (2 * γ + m - 1) → HasCharacterRank p (Op p N) (Im p N V') ρ → ρ + 1 ≤ 2 * γ + al →
        ρ + 1 = 2 * γ + al) ∧
      (∃ (r : ℕ) (A : Fin (r + 1) → Subgroup π.ker), IsConjugacyRepresentatives {V' : Subgroup π.ker | HasNonvanishingFlag π x N N' V'} N A) ∧
      ∀ (a : ℕ) (A : Fin a → Subgroup π.ker) (ρ : Fin a → ℕ), IsConjugacyRepresentatives {V' : Subgroup π.ker | HasNonvanishingFlag π x N N' V'} N A →
        (∀ v : Fin a, HasCharacterRank p (Op p N) (Im p N (A v)) (ρ v)) → ∑ v : Fin a, ρ v = N.index * (2 * g + n - 2) + a
def Bld_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N N' : Subgroup π.ker, IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' → ∀ L : Lv x N, L.IsProPLevelWithTree π →
      ∃ (k : ℕ) (G : CuspidalGraphOfGroups L.F1 k L.n1) (A : Fin (G.r + 1) → Subgroup π.ker) (X : GraphFlag k L.n1 → Subgroup π.ker),
        IsStructureWithBivalentVertices p G L.y ∧ G.Conn p ∧
        ∑ v : Fin (G.r + 1), (2 * G.gv v + G.nv v) + 2 = 2 * L.g1 + L.n1 + 2 * (G.r + 1) ∧
        IsConjugacyRepresentatives {V' : Subgroup π.ker | HasNonvanishingFlag π x N N' V'} N A ∧
        (∀ v : Fin (G.r + 1), G.D v = ((N ⊓ nz (A v)).subgroupOf N).map L.q ∧ L.pre (G.D v) = Im p N (A v)) ∧
        (∀ b : GraphFlag k L.n1, X b ∈ LevelFlags π x N' ∧ X b ≤ A (G.vx b) ∧ G.y b ≠ 1 ∧ L.pre (Cyc (G.y b)) = Im p N (X b)) ∧
        ∀ (v : Fin (G.r + 1)), ∀ Y ∈ LevelFlags π x N', Y ≤ A v → Im p N Y ≠ Op p N →
          ∃! b : GraphFlag k L.n1, G.vx b = v ∧ ∃ s ∈ N ⊓ nz (A v), Y = cj s (X b)
def VertexImageHasNoNode : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N N' : Subgroup π.ker, IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' → ∀ L : Lv x N, L.IsProPLevelWithTree π → ∀ V' : Subgroup π.ker, HasNonvanishingFlag π x N N' V' →
      ∀ D : Subgroup L.F1, D = ((N ⊓ nz V').subgroupOf N).map L.q → ∀ c : D, MaxCyc c →
        (∀ Y ∈ LevelFlags π x N', Y ≤ V' → ¬ L.pre (Cyc (c : L.F1)) ≤ Im p N Y) →
        ¬ ∃ S : Finset D, ∀ e ∈ ExtensionNormaliser π N ⊓ Sv π N' V', ∀ u u' : N, L.q u = c →
          (u' : π.ker) = MulAut.conjNormal e (u : π.ker) → ∃ s ∈ S, ∃ d : D, Cyc (L.q u') = Cyc ((d * s * d⁻¹ : D) : L.F1)
def Id_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N N' : Subgroup π.ker, IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' →
      (∀ V' ∈ LevelVertices π x N', Im p N V' ∈ LevelVertices π x N ∨ Im p N V' ∈ LevelFlags π x N ∨ Im p N V' = Op p N) ∧
      (∀ X' ∈ LevelFlags π x N', Im p N X' ∈ LevelFlags π x N ∨ Im p N X' = Op p N) ∧
      (∀ V ∈ LevelVertices π x N, ∃ V' ∈ LevelVertices π x N', Im p N V' = V) ∧
      (∀ V' ∈ LevelVertices π x N', Im p N V' ∈ LevelVertices π x N →
        (∀ V'' ∈ LevelVertices π x N', Im p N V'' = Im p N V' → ∃ o ∈ Op p N, V'' = cj o V') ∧
        ∀ X ∈ LevelFlags π x N, X ≤ Im p N V' → ∃ X' ∈ LevelFlags π x N', X' ≤ V' ∧ Im p N X' = X ∧
          ∀ X'' ∈ LevelFlags π x N', X'' ≤ V' → Im p N X'' = X → ∃ o ∈ Op p N ⊓ nz V', X'' = cj o X') ∧
      ∀ V' ∈ LevelVertices π x N', Im p N V' ∈ LevelFlags π x N → ∃ X1 ∈ LevelFlags π x N', ∃ X2 ∈ LevelFlags π x N', X1 ≤ V' ∧ X2 ≤ V' ∧
        Im p N X1 = Im p N V' ∧ Im p N X2 = Im p N V' ∧ (∀ s ∈ N ⊓ nz V', X2 ≠ cj s X1) ∧
        ∀ Y ∈ LevelFlags π x N', Y ≤ V' → Im p N Y ≠ Op p N → ∃ o ∈ Op p N ⊓ nz V', Y = cj o X1 ∨ Y = cj o X2
def VertexOverVertexKernelGroups : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N N' : Subgroup π.ker, IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' → ∀ V' ∈ LevelVertices π x N', Im p N V' ∈ LevelVertices π x N →
      (∀ s ∈ nz N, CentralisesModProPResidual p N' V' s → CentralisesModProPResidual p N (Im p N V') s) ∧
      ∀ s ∈ nz N', CentralisesModProPResidual p N (Im p N V') s → ∃ o ∈ Op p N, CentralisesModProPResidual p N' V' (o * s)
def LevelChainsProperty : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N N' : Subgroup π.ker, IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' →
      (∀ C' ∈ LevelCusps π x N', ∀ C'' ∈ LevelCusps π x N', Im p N C' = Im p N C'' → ∃ o ∈ Op p N, C'' = cj o C') ∧
      ∀ V ∈ LevelVertices π x N, ∀ X ∈ LevelFlags π x N, X ≤ V → ∃ (m : ℕ) (A : Fin (m + 1) → Subgroup π.ker) (B : Fin m → Subgroup π.ker)
          (X' : Subgroup π.ker), Chain π x N N' V X m A B X' ∧
          ∀ (m2 : ℕ) (A2 : Fin (m2 + 1) → Subgroup π.ker) (B2 : Fin m2 → Subgroup π.ker) (X2 : Subgroup π.ker),
            Chain π x N N' V X m2 A2 B2 X2 → ∃ (h : m = m2) (o : π.ker), o ∈ Op p N ∧ X2 = cj o X' ∧
              (∀ i : Fin (m + 1), A2 (i.cast (congrArg (· + 1) h)) = cj o (A i)) ∧
              ∀ i : Fin m, B2 (i.cast h) = cj o (B i)

end
end AbsoluteGrothendieck.LevelTreeComparison
