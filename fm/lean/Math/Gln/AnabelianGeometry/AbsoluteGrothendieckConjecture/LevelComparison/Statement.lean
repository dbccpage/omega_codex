import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Defs

namespace AbsoluteGrothendieck.LevelTreeComparison
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def LevelTrees : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → IsOpen (MarkedGraphOfGroups.ExtensionNormaliser π N : Set E) ∧ (∃ L : Lv x N, L.IsProPLevelWithTree π) ∧
      (∀ L : Lv x N, L.IsProPLevelWithTree π → ProfiniteSurfaceGroupLocal.QuotientKernel L.q = Op p N ∧ L.vt = LevelVertices π x N ∧ L.ed = LevelEdges π x N ∧ L.cu = LevelCusps π x N) ∧
      ∀ (e : E) (X : Subgroup π.ker), (X ∈ LevelVertices π x N → cE π e X ∈ LevelVertices π x (cE π e N)) ∧
        (X ∈ LevelEdges π x N → cE π e X ∈ LevelEdges π x (cE π e N)) ∧ (X ∈ LevelCusps π x N → cE π e X ∈ LevelCusps π x (cE π e N))
def OneCaseStatement : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) →
      (∀ X ∈ LevelVertices π x N ∪ LevelFlags π x N, IsClosed (X : Set π.ker) ∧ Op p N < X ∧ X ≤ N ∧ N ⊓ nz X = X) ∧
      (∀ V ∈ LevelVertices π x N, V ∉ LevelFlags π x N ∧ ∀ W ∈ LevelVertices π x N, V ≤ W → V = W) ∧ Disjoint (LevelEdges π x N) (LevelCusps π x N) ∧
      (∀ X ∈ LevelFlags π x N, ∀ Y ∈ LevelFlags π x N, X ≠ Y → X ⊓ Y = Op p N) ∧
      (∀ C ∈ LevelEdges π x N, ∃ V1 ∈ LevelVertices π x N, ∃ V2 ∈ LevelVertices π x N, V1 ≠ V2 ∧ C ≤ V1 ∧ C ≤ V2 ∧
        ∀ W ∈ LevelVertices π x N, C ⊓ W ≠ Op p N → W = V1 ∨ W = V2) ∧
      (∀ C ∈ LevelCusps π x N, ∃ V ∈ LevelVertices π x N, C ≤ V ∧ ∀ W ∈ LevelVertices π x N, C ⊓ W ≠ Op p N → W = V) ∧
      (∀ (c : Fin n) (f : π.ker), (Cyc (f * x c * f⁻¹) ⊓ N) ⊔ Op p N ∈ LevelCusps π x N ∧
        nz N ⊓ nz ((Cyc (f * x c * f⁻¹) ⊓ N) ⊔ Op p N) = (Cyc (f * x c * f⁻¹) ⊓ nz N) ⊔ Op p N) ∧
      (∀ C ∈ LevelCusps π x N, ∃ (c : Fin n) (f : π.ker), C = (Cyc (f * x c * f⁻¹) ⊓ N) ⊔ Op p N) ∧
      (∀ X ∈ LevelFlags π x N, ∃ z : π.ker, X = Cyc z ⊔ Op p N) ∧
      (∃ (k : ℕ) (C : Fin k → Subgroup π.ker), IsConjugacyRepresentatives (LevelEdges π x N) N C) ∧
      (∀ (U : Subgroup π.ker) (b : Subgroup π.ker → Prop), IsOpen (U : Set π.ker) → U ≤ N →
        (∀ V ∈ LevelVertices π x N, ∀ u ∈ U, b (cj u V) ↔ b V) →
        (∀ C ∈ LevelEdges π x N, ∀ V1 ∈ LevelVertices π x N, ∀ V2 ∈ LevelVertices π x N, C ≤ V1 → C ≤ V2 → (b V1 ↔ b V2)) →
        ∀ V1 ∈ LevelVertices π x N, ∀ V2 ∈ LevelVertices π x N, b V1 ↔ b V2) ∧
      (∀ (s : π.ker) (C V1 V2 : Subgroup π.ker), s ∈ nz N → C ∈ LevelEdges π x N → V1 ∈ LevelVertices π x N → V2 ∈ LevelVertices π x N →
        V1 ≠ V2 → C ≤ V1 → C ≤ V2 → cj s V1 = V2 → cj s V2 = V1 → ∀ c ∈ C, s * c * s⁻¹ * c ∈ Op p N) ∧
      (∀ (s : π.ker) (X V : Subgroup π.ker), s ∈ nz N → X ∈ LevelFlags π x N → V ∈ LevelVertices π x N → X ≤ V → s ∈ nz X → s ∈ nz V →
        ∀ c ∈ X, s * c * s⁻¹ * c⁻¹ ∈ Op p N) ∧
      ∃ (r : ℕ) (V : Fin (r + 1) → Subgroup π.ker) (de : Fin (r + 1) → ℕ),
        (∀ i : Fin (r + 1), V i ∈ LevelVertices π x N ∧ 1 ≤ de i ∧ HasCharacterRank p (Op p N) (V i) (de i + 1)) ∧
        (∀ W ∈ LevelVertices π x N, ∃! i : Fin (r + 1), ∃ u ∈ N, W = cj u (V i)) ∧
        ∑ i : Fin (r + 1), de i = N.index * (2 * g + n - 2)
def LevelKernelGroupsProperty : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) →
      (∀ (s : π.ker) (m : ℕ), s ∈ nz N → s ^ p ^ m ∈ Op p N → s ∈ Op p N) ∧
      ∀ V ∈ LevelVertices π x N, (∀ s ∈ N, CentralisesModProPResidual p N V s → s ∈ Op p N) ∧ (∀ s : π.ker, s ∈ CentraliserModProPResidual₂ p N V ↔ CentralisesModProPResidual p N V s) ∧
        (∀ s : π.ker, CentralisesModProPResidual p N V s → ∃ m : ℕ, Nat.Coprime p m ∧ s ^ m ∈ Op p N) ∧ (Op p N).relIndex (CentraliserModProPResidual₂ p N V) ≠ 0 ∧
        ∀ X ∈ LevelFlags π x N, X ≤ V → ∀ A : Subgroup π.ker, IsOpen (A : Set π.ker) → A ≤ nz N →
          ∃ ν ∈ A ⊓ nz X ⊓ nz V, ∀ s ∈ A ⊓ nz X ⊓ nz V, ∃ c ∈ Cyc ν, CentralisesModProPResidual p N V (s * c⁻¹)
def TwistedConjugationAction : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → ∀ V ∈ LevelVertices π x N,
      (∃ (KK : Type) (_ : Field KK) (_ : Algebra (Qb p) KK) (ac : Sv π N V →* RingAut KK), Tw π x N V ac) ∧
      ∀ (KK : Type) [Field KK] [Algebra (Qb p) KK] (ac : Sv π N V →* RingAut KK), Tw π x N V ac →
        (∀ (s : π.ker) (e : Sv π N V), (e : E) = s → (ac e = 1 ↔ CentralisesModProPResidual p N V s)) ∧
        ∀ (e : E) (N2 V2 : Subgroup π.ker) (KK2 : Type) [Field KK2] [Algebra (Qb p) KK2]
          (ac2 : Sv π N2 V2 →* RingAut KK2), N2 = cE π e N → V2 = cE π e V → Tw π x N2 V2 ac2 →
          ∃ θ : KK ≃+* KK2, ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) θ ∧
            (∀ (γ : Sv π N V) (γ2 : Sv π N2 V2), (γ2 : E) = e * γ * e⁻¹ → ∀ w : KK, θ (ac γ w) = ac2 γ2 (θ w)) ∧
            ∀ θ1 : KK ≃+* KK2, ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) θ1 → (∀ (γ : Sv π N V) (γ2 : Sv π N2 V2) (d : V),
              (γ : E) = (d : π.ker) → (γ2 : E) = e * γ * e⁻¹ → ∀ w : KK, θ1 (ac γ w) = ac2 γ2 (θ1 w)) → θ1 = θ
def ComparisonStatement : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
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
            Chain π x N N' V X m2 A2 B2 X2 → ∃ (h : m = m2) (o : π.ker), o ∈ Op p N ∧ X2 = cj o X' ∧
              (∀ i : Fin (m + 1), A2 (i.cast (congrArg (· + 1) h)) = cj o (A i)) ∧
              ∀ i : Fin m, B2 (i.cast h) = cj o (B i)
def TowerComparison : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N N' V V' : Subgroup π.ker, IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' → V ∈ LevelVertices π x N → V' ∈ LevelVertices π x N' →
      Im p N V' = V → ∀ (KK : Type) [Field KK] [Algebra (Qb p) KK] (ac : Sv π N V →* RingAut KK)
        (KK' : Type) [Field KK'] [Algebra (Qb p) KK'] (ac' : Sv π N' V' →* RingAut KK'),
        Tw π x N V ac → Tw π x N' V' ac' → ∃ i : KK →ₐ[Qb p] KK',
          (∀ (γ : Sv π N V) (γ' : Sv π N' V'), (γ : E) = γ' → ∀ w : KK, i (ac γ w) = ac' γ' (i w)) ∧
          ∀ w' : KK', (∃ w : KK, i w = w') ↔
            ∀ (o : π.ker) (γ' : Sv π N' V'), o ∈ Op p N → (γ' : E) = o → ac' γ' w' = w'
def RiemannHurwitzFormula : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N N' V' : Subgroup π.ker, IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' → V' ∈ LevelVertices π x N' →
      Im p N V' ∈ LevelVertices π x N → ∀ de de' : ℕ, HasCharacterRank p (Op p N) (Im p N V') (de + 1) → HasCharacterRank p (Op p N') V' (de' + 1) →
      V'.relIndex (N ⊓ nz V') * de ≤ (Op p N').relIndex (CentraliserModProPResidual₂ p N' V' ⊓ N) * de' ∧
      (V'.relIndex (N ⊓ nz V') * de = (Op p N').relIndex (CentraliserModProPResidual₂ p N' V' ⊓ N) * de' →
        (∀ X' ∈ LevelFlags π x N', X' ≤ V' → Im p N X' ≠ Op p N) ∧ GenBy (N ⊓ nz V') (CentraliserModProPResidual₂ p N' V' ⊓ N) (de + 1) ∧
        ∀ (KK' : Type) [Field KK'] [Algebra (Qb p) KK'] (ac' : Sv π N' V' →* RingAut KK'), Tw π x N' V' ac' →
          ∃ (h : ∀ a : (N ⊓ nz V' : Subgroup π.ker), ((a : π.ker) : E) ∈ Sv π N' V') (γ m : ℕ)
            (z : Fin m → (N ⊓ nz V' : Subgroup π.ker)) (X : Fin m → Subgroup π.ker),
            LsF π x N' V' (N ⊓ nz V') (CentraliserModProPResidual₂ p N' V' ⊓ N) z X ∧
            ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps (Qb p) (rs π ac' (N ⊓ nz V') h) ((CentraliserModProPResidual₂ p N' V' ⊓ N).subgroupOf (N ⊓ nz V')) z γ ∧
            2 * γ + m = de + 2)
def LevelExtensionStatement : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N N' : Subgroup π.ker, IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' →
      (∀ V' ∈ LevelVertices π x N', Im p N V' ∈ LevelVertices π x N → ∀ s ∈ N, CentralisesModProPResidual p N' V' s → s ∈ Op p N') →
      (∀ C' V1 V2 : Subgroup π.ker, Ends π x N' C' V1 V2 → Ends π x N (Im p N C') (Im p N V1) (Im p N V2)) ∧
      ∀ V' ∈ LevelVertices π x N', Im p N V' ∈ LevelVertices π x N ∧ ∀ de de' : ℕ, HasCharacterRank p (Op p N) (Im p N V') (de + 1) →
        HasCharacterRank p (Op p N') V' (de' + 1) → V'.relIndex (N ⊓ nz V') * de = de'
def LevelVertexKernelProperty : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → NoK π x ⊤ N

end
end AbsoluteGrothendieck.LevelTreeComparison
