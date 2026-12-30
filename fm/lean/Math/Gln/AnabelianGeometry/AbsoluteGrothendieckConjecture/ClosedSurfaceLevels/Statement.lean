import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Defs

namespace AbsoluteGrothendieck.ClosedGroupLevels
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def LevelTrees : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsClosedSurfaceWeightExtension p π α β x →
    ∀ (N : Subgroup π.ker) [Fact (HasFiniteProcyclicOrbit π N)], IsOpen (N : Set π.ker) → IsOpen (MarkedGraphOfGroups.ExtensionNormaliser π N : Set E) ∧ (∃ L : Lv x N, LIs π L) ∧
      (∀ L : Lv x N, LIs π L → ProfiniteSurfaceGroupLocal.QuotientKernel L.q = Op p N ∧ L.vt = LevelVertices₂ π x N ∧ L.ed = LevelEdges₂ π x N ∧ L.cu = LevelCusps₂ π x N) ∧
      ∀ (e : E) (X : Subgroup π.ker), (X ∈ LevelVertices₂ π x N → cE π e X ∈ LevelVertices₂ π x (cE π e N)) ∧
        (X ∈ LevelEdges₂ π x N → cE π e X ∈ LevelEdges₂ π x (cE π e N)) ∧ (X ∈ LevelCusps₂ π x N → cE π e X ∈ LevelCusps₂ π x (cE π e N))
def OneCaseStatement : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsClosedSurfaceWeightExtension p π α β x →
    ∀ (N : Subgroup π.ker) [Fact (HasFiniteProcyclicOrbit π N)], IsOpen (N : Set π.ker) →
      (∀ X ∈ LevelVertices₂ π x N ∪ LevelFlags₂ π x N, IsClosed (X : Set π.ker) ∧ Op p N < X ∧ X ≤ N ∧ N ⊓ nz X = X) ∧
      (∀ V ∈ LevelVertices₂ π x N, V ∉ LevelFlags₂ π x N ∧ ∀ W ∈ LevelVertices₂ π x N, V ≤ W → V = W) ∧ Disjoint (LevelEdges₂ π x N) (LevelCusps₂ π x N) ∧
      (∀ X ∈ LevelFlags₂ π x N, ∀ Y ∈ LevelFlags₂ π x N, X ≠ Y → X ⊓ Y = Op p N) ∧
      (∀ C ∈ LevelEdges₂ π x N, ∃ V1 ∈ LevelVertices₂ π x N, ∃ V2 ∈ LevelVertices₂ π x N, V1 ≠ V2 ∧ C ≤ V1 ∧ C ≤ V2 ∧
        ∀ W ∈ LevelVertices₂ π x N, C ⊓ W ≠ Op p N → W = V1 ∨ W = V2) ∧
      (∀ C ∈ LevelCusps₂ π x N, ∃ V ∈ LevelVertices₂ π x N, C ≤ V ∧ ∀ W ∈ LevelVertices₂ π x N, C ⊓ W ≠ Op p N → W = V) ∧
      (∀ (c : Fin n) (f : π.ker), (Cyc (f * x c * f⁻¹) ⊓ N) ⊔ Op p N ∈ LevelCusps₂ π x N ∧
        nz N ⊓ nz ((Cyc (f * x c * f⁻¹) ⊓ N) ⊔ Op p N) = (Cyc (f * x c * f⁻¹) ⊓ nz N) ⊔ Op p N) ∧
      (∀ C ∈ LevelCusps₂ π x N, ∃ (c : Fin n) (f : π.ker), C = (Cyc (f * x c * f⁻¹) ⊓ N) ⊔ Op p N) ∧
      (∀ X ∈ LevelFlags₂ π x N, ∃ z : π.ker, X = Cyc z ⊔ Op p N) ∧
      (∃ (k : ℕ) (C : Fin k → Subgroup π.ker), IsConjugacyRepresentatives (LevelEdges₂ π x N) N C) ∧
      (∀ (U : Subgroup π.ker) (b : Subgroup π.ker → Prop), IsOpen (U : Set π.ker) → U ≤ N →
        (∀ V ∈ LevelVertices₂ π x N, ∀ u ∈ U, b (cj u V) ↔ b V) →
        (∀ C ∈ LevelEdges₂ π x N, ∀ V1 ∈ LevelVertices₂ π x N, ∀ V2 ∈ LevelVertices₂ π x N, C ≤ V1 → C ≤ V2 → (b V1 ↔ b V2)) →
        ∀ V1 ∈ LevelVertices₂ π x N, ∀ V2 ∈ LevelVertices₂ π x N, b V1 ↔ b V2) ∧
      (∀ (s : π.ker) (C V1 V2 : Subgroup π.ker), s ∈ nz N → C ∈ LevelEdges₂ π x N → V1 ∈ LevelVertices₂ π x N → V2 ∈ LevelVertices₂ π x N →
        V1 ≠ V2 → C ≤ V1 → C ≤ V2 → cj s V1 = V2 → cj s V2 = V1 → ∀ c ∈ C, s * c * s⁻¹ * c ∈ Op p N) ∧
      (∀ (s : π.ker) (X V : Subgroup π.ker), s ∈ nz N → X ∈ LevelFlags₂ π x N → V ∈ LevelVertices₂ π x N → X ≤ V → s ∈ nz X → s ∈ nz V →
        ∀ c ∈ X, s * c * s⁻¹ * c⁻¹ ∈ Op p N) ∧
      ∃ (r : ℕ) (V : Fin (r + 1) → Subgroup π.ker) (de : Fin (r + 1) → ℕ),
        (∀ i : Fin (r + 1), V i ∈ LevelVertices₂ π x N ∧ 1 ≤ de i ∧ HasCharacterRank p (Op p N) (V i) (de i + 1)) ∧
        (∀ W ∈ LevelVertices₂ π x N, ∃! i : Fin (r + 1), ∃ u ∈ N, W = cj u (V i)) ∧
        ∑ i : Fin (r + 1), de i = N.index * (2 * g + n - 2)
def LevelKernelGroupsStatement : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsClosedSurfaceWeightExtension p π α β x →
    ∀ (N : Subgroup π.ker) [Fact (HasFiniteProcyclicOrbit π N)], IsOpen (N : Set π.ker) →
      (∀ (s : π.ker) (m : ℕ), s ∈ nz N → s ^ p ^ m ∈ Op p N → s ∈ Op p N) ∧
      ∀ V ∈ LevelVertices₂ π x N, (∀ s ∈ N, CentralisesModProPResidual p N V s → s ∈ Op p N) ∧ (∀ s : π.ker, s ∈ CentraliserModProPResidual₂ p N V ↔ CentralisesModProPResidual p N V s) ∧
        (∀ s : π.ker, CentralisesModProPResidual p N V s → ∃ m : ℕ, Nat.Coprime p m ∧ s ^ m ∈ Op p N) ∧ (Op p N).relIndex (CentraliserModProPResidual₂ p N V) ≠ 0 ∧
        ∀ X ∈ LevelFlags₂ π x N, X ≤ V → ∀ A : Subgroup π.ker, IsOpen (A : Set π.ker) → A ≤ nz N →
          ∃ ν ∈ A ⊓ nz X ⊓ nz V, ∀ s ∈ A ⊓ nz X ⊓ nz V, ∃ c ∈ Cyc ν, CentralisesModProPResidual p N V (s * c⁻¹)
def TwistedConjugationAction : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsClosedSurfaceWeightExtension p π α β x →
    ∀ (N : Subgroup π.ker) [Fact (HasFiniteProcyclicOrbit π N)], IsOpen (N : Set π.ker) → ∀ V ∈ LevelVertices₂ π x N,
      (∃ (KK : Type) (_ : Field KK) (_ : Algebra (Qb p) KK) (ac : Sv π N V →* RingAut KK), Tw π x N V ac) ∧
      ∀ (KK : Type) [Field KK] [Algebra (Qb p) KK] (ac : Sv π N V →* RingAut KK), Tw π x N V ac →
        (∀ (s : π.ker) (e : Sv π N V), (e : E) = s → (ac e = 1 ↔ CentralisesModProPResidual p N V s)) ∧
        ∀ (e : E) (N2 V2 : Subgroup π.ker) (KK2 : Type) [Field KK2] [Algebra (Qb p) KK2]
          (ac2 : Sv π N2 V2 →* RingAut KK2), N2 = cE π e N → V2 = cE π e V → Tw π x N2 V2 ac2 →
          ∃ θ : KK ≃+* KK2, ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) θ ∧
            (∀ (γ : Sv π N V) (γ2 : Sv π N2 V2), (γ2 : E) = e * γ * e⁻¹ → ∀ w : KK, θ (ac γ w) = ac2 γ2 (θ w)) ∧
            ∀ θ1 : KK ≃+* KK2, ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) θ1 → (∀ (γ : Sv π N V) (γ2 : Sv π N2 V2) (d : V),
              (γ : E) = (d : π.ker) → (γ2 : E) = e * γ * e⁻¹ → ∀ w : KK, θ1 (ac γ w) = ac2 γ2 (θ1 w)) → θ1 = θ
def TreeComparison : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsClosedSurfaceWeightExtension p π α β x →
    ∀ (N N' : Subgroup π.ker) [Fact (HasFiniteProcyclicOrbit π N)] [Fact (HasFiniteProcyclicOrbit π N')], IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' →
      (∀ V' ∈ LevelVertices₂ π x N', Im p N V' ∈ LevelVertices₂ π x N ∨ Im p N V' ∈ LevelFlags₂ π x N ∨ Im p N V' = Op p N) ∧
      (∀ C' ∈ LevelEdges₂ π x N', Im p N C' ∈ LevelFlags₂ π x N ∨ Im p N C' = Op p N) ∧ (∀ C' ∈ LevelCusps₂ π x N', Im p N C' ∈ LevelCusps₂ π x N) ∧
      (∀ C' ∈ LevelCusps₂ π x N', ∀ C'' ∈ LevelCusps₂ π x N', Im p N C' = Im p N C'' → ∃ o ∈ Op p N, C'' = cj o C') ∧
      ∀ V ∈ LevelVertices₂ π x N, (∃ V' ∈ LevelVertices₂ π x N', Im p N V' = V) ∧
        (∀ V' ∈ LevelVertices₂ π x N', Im p N V' = V → (∀ V'' ∈ LevelVertices₂ π x N', Im p N V'' = V → ∃ o ∈ Op p N, V'' = cj o V') ∧
          (∀ s ∈ nz N, CentralisesModProPResidual p N' V' s → CentralisesModProPResidual p N V s) ∧
          ∀ s ∈ nz N', CentralisesModProPResidual p N V s → ∃ o ∈ Op p N, CentralisesModProPResidual p N' V' (o * s)) ∧
        ∀ X ∈ LevelFlags₂ π x N, X ≤ V → ∃ (m : ℕ) (A : Fin (m + 1) → Subgroup π.ker) (B : Fin m → Subgroup π.ker)
          (X' : Subgroup π.ker), Chain π x N N' V X m A B X' ∧
          ∀ (m2 : ℕ) (A2 : Fin (m2 + 1) → Subgroup π.ker) (B2 : Fin m2 → Subgroup π.ker) (X2 : Subgroup π.ker),
            Chain π x N N' V X m2 A2 B2 X2 → ∃ h : m = m2,
              (∀ i : Fin (m + 1), ∃ o ∈ Op p N, A2 (i.cast (congrArg (· + 1) h)) = cj o (A i)) ∧
              (∀ i : Fin m, ∃ o ∈ Op p N, B2 (i.cast h) = cj o (B i) ∧
                A2 (i.cast h).castSucc = cj o (A i.castSucc) ∧ A2 (i.cast h).succ = cj o (A i.succ)) ∧
              ∃ o ∈ Op p N, X2 = cj o X' ∧ A2 (Fin.last m2) = cj o (A (Fin.last m))
def TowerComparison : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsClosedSurfaceWeightExtension p π α β x →
    ∀ (N N' V V' : Subgroup π.ker) [Fact (HasFiniteProcyclicOrbit π N)] [Fact (HasFiniteProcyclicOrbit π N')], IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' → V ∈ LevelVertices₂ π x N → V' ∈ LevelVertices₂ π x N' →
      Im p N V' = V → ∀ (KK : Type) [Field KK] [Algebra (Qb p) KK] (ac : Sv π N V →* RingAut KK)
        (KK' : Type) [Field KK'] [Algebra (Qb p) KK'] (ac' : Sv π N' V' →* RingAut KK'),
        Tw π x N V ac → Tw π x N' V' ac' → ∃ i : KK →ₐ[Qb p] KK',
          (∀ (γ : Sv π N V) (γ' : Sv π N' V'), (γ : E) = γ' → ∀ w : KK, i (ac γ w) = ac' γ' (i w)) ∧
          ∀ w' : KK', (∃ w : KK, i w = w') ↔
            ∀ (o : π.ker) (γ' : Sv π N' V'), o ∈ Op p N → (γ' : E) = o → ac' γ' w' = w'
def RiemannHurwitzFormula : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsClosedSurfaceWeightExtension p π α β x →
    ∀ (N N' V' : Subgroup π.ker) [Fact (HasFiniteProcyclicOrbit π N)] [Fact (HasFiniteProcyclicOrbit π N')], IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' → V' ∈ LevelVertices₂ π x N' →
      Im p N V' ∈ LevelVertices₂ π x N → ∀ de de' : ℕ, HasCharacterRank p (Op p N) (Im p N V') (de + 1) → HasCharacterRank p (Op p N') V' (de' + 1) →
      V'.relIndex (N ⊓ nz V') * de ≤ (Op p N').relIndex (CentraliserModProPResidual₂ p N' V' ⊓ N) * de' ∧
      (V'.relIndex (N ⊓ nz V') * de = (Op p N').relIndex (CentraliserModProPResidual₂ p N' V' ⊓ N) * de' →
        (∀ X' ∈ LevelFlags₂ π x N', X' ≤ V' → Im p N X' ≠ Op p N) ∧ GenBy (N ⊓ nz V') (CentraliserModProPResidual₂ p N' V' ⊓ N) (de + 1) ∧
        ∀ (KK' : Type) [Field KK'] [Algebra (Qb p) KK'] (ac' : Sv π N' V' →* RingAut KK'), Tw π x N' V' ac' →
          ∃ (h : ∀ a : (N ⊓ nz V' : Subgroup π.ker), ((a : π.ker) : E) ∈ Sv π N' V') (γ m : ℕ)
            (z : Fin m → (N ⊓ nz V' : Subgroup π.ker)) (X : Fin m → Subgroup π.ker),
            LsF π x N' V' (N ⊓ nz V') (CentraliserModProPResidual₂ p N' V' ⊓ N) z X ∧
            ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps (Qb p) (rs π ac' (N ⊓ nz V') h) ((CentraliserModProPResidual₂ p N' V' ⊓ N).subgroupOf (N ⊓ nz V')) z γ ∧
            2 * γ + m = de + 2)
def LevelExtensionStatement : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsClosedSurfaceWeightExtension p π α β x →
    ∀ (N N' : Subgroup π.ker) [Fact (HasFiniteProcyclicOrbit π N)] [Fact (HasFiniteProcyclicOrbit π N')], IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' →
      (∀ V' ∈ LevelVertices₂ π x N', Im p N V' ∈ LevelVertices₂ π x N → ∀ s ∈ N, CentralisesModProPResidual p N' V' s → s ∈ Op p N') →
      (∀ C' V1 V2 : Subgroup π.ker, Ends π x N' C' V1 V2 → Ends π x N (Im p N C') (Im p N V1) (Im p N V2)) ∧
      ∀ V' ∈ LevelVertices₂ π x N', Im p N V' ∈ LevelVertices₂ π x N ∧ ∀ de de' : ℕ, HasCharacterRank p (Op p N) (Im p N V') (de + 1) →
        HasCharacterRank p (Op p N') V' (de' + 1) → V'.relIndex (N ⊓ nz V') * de = de'
def AuxiliaryLevelStatement : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsClosedSurfaceWeightExtension p π α β x →
    HoldsOnCofinalNormalSubgroups π → ∀ (N : Subgroup π.ker) [Fact (HasFiniteProcyclicOrbit π N)], IsOpen (N : Set π.ker) → NoK π x ⊤ N
def NormalizerModResidualNoPTorsion : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsClosedSurfaceWeightExtension p π α β x →
    ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) →
      ∀ (s : π.ker) (m : ℕ), s ∈ nz N → s ^ p ^ m ∈ Op p N → s ∈ Op p N
def LevelNodeIffTree : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsClosedSurfaceWeightExtension p π α β x →
    ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → (HasFiniteProcyclicOrbit π N ↔ (LevelVertices₂ π x N).Nonempty) ∧ (HasFiniteProcyclicOrbit π N ↔ (LevelEdges₂ π x N).Nonempty) ∧
      LevelCusps₂ π x N = ∅ ∧ (∀ V ∈ LevelVertices₂ π x N, ∃ C ∈ LevelEdges₂ π x N, C ≤ V) ∧ ∀ e : E, HasFiniteProcyclicOrbit π N → HasFiniteProcyclicOrbit π (cE π e N)
def NodeBelowLevel : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsClosedSurfaceWeightExtension p π α β x →
    HoldsOnCofinalNormalSubgroups π → ∀ N0 N : Subgroup π.ker, IsOpen (N : Set π.ker) → N ≤ N0 → HasFiniteProcyclicOrbit π N0 → HasFiniteProcyclicOrbit π N
def NodeAboveLevel : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsClosedSurfaceWeightExtension p π α β x →
    ∀ (N N' : Subgroup π.ker) [Fact (HasFiniteProcyclicOrbit π N')], IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' →
      NoK π x N N' → HasFiniteProcyclicOrbit π N
open Classical in
def GenusFormulaStatement : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsClosedSurfaceWeightExtension p π α β x →
    ∀ (N N' : Subgroup π.ker) [Fact (HasFiniteProcyclicOrbit π N)] [Fact (HasFiniteProcyclicOrbit π N')], IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' →
      ∀ (a b : ℕ) (V : Fin a → Subgroup π.ker) (C : Fin b → Subgroup π.ker) (γ m : Fin a → ℕ) (O : Fin a → Subgroup π.ker)
        (z : ∀ i : Fin a, Fin (m i) → (N ⊓ nz (V i) : Subgroup π.ker)) (X : ∀ i : Fin a, Fin (m i) → Subgroup π.ker),
        IsConjugacyRepresentatives (LevelVertices₂ π x N') N V → IsConjugacyRepresentatives (LevelEdges₂ π x N') N C → (∀ i : Fin a, LsF π x N' (V i) (N ⊓ nz (V i)) (O i) (z i) (X i)) →
        (∀ i : Fin a, HasCharacterRank p (Op p N') (N ⊓ nz (V i)) (2 * γ i + m i - 1)) →
        ∑ i : Fin a, m i + (Finset.univ.filter fun j : Fin b => Inv π x N N' (C j)).card = 2 * b ∧
        ∑ i : Fin a, (2 * γ i + m i) =
          N.index * (2 * g + n - 2) + 2 * a + (Finset.univ.filter fun j : Fin b => Inv π x N N' (C j)).card ∧
        ∀ i : Fin a, Im p N (V i) ∉ LevelVertices₂ π x N → γ i = 0
def InertiaActionStatement₂ : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker) (x : Fin 0 → π.ker),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → 2 ≤ g → ProfiniteSurfaceGroupLocal.PreAll α β x → CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π →
    (∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : E, (π e : padicAbsGaloisGroup p) ∈ U →
      (π e : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → NodalSurfaceGroup.ActsOnSecondHomologyBy p (ProfiniteSurfaceLocalTheorem.tp α) (ProfiniteSurfaceLocalTheorem.tp β) (MulAut.conjNormal e) (MarkedGraphOfGroups.chE π e)) →
    ProfiniteSurfaceLocalTheorem.Cof p (fun _ _ _ _ _ π1 => NodalSurfaceGroup.Circ π1) π → IsClosedSurfaceWeightExtension p π α β x ∧ HoldsOnCofinalNormalSubgroups π
open Classical in
def CompatibleCharacterCountEq : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsClosedSurfaceWeightExtension p π α β x →
    ∀ (N N' : Subgroup π.ker) [Fact (HasFiniteProcyclicOrbit π N)] [Fact (HasFiniteProcyclicOrbit π N')], IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' →
      ∀ (a b : ℕ) (V : Fin a → Subgroup π.ker) (C : Fin b → Subgroup π.ker) (h : Fin a → ℕ), IsConjugacyRepresentatives (LevelVertices₂ π x N') N V →
        IsConjugacyRepresentatives (LevelEdges₂ π x N') N C → (∀ i : Fin a, HasCharacterRank p (Op p N') (N ⊓ nz (V i)) (h i)) →
        ∑ i : Fin a, h i = N.index * (2 * g + n - 2) + a + (Finset.univ.filter fun j : Fin b => Inv π x N N' (C j)).card
open Classical in
def OrbitCountBound : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsClosedSurfaceWeightExtension p π α β x →
    ∀ (N N' : Subgroup π.ker) [Fact (HasFiniteProcyclicOrbit π N)] [Fact (HasFiniteProcyclicOrbit π N')], IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' →
      ∀ (a b : ℕ) (V : Fin a → Subgroup π.ker) (C : Fin b → Subgroup π.ker), IsConjugacyRepresentatives (LevelVertices₂ π x N') N V → IsConjugacyRepresentatives (LevelEdges₂ π x N') N C →
        (Finset.univ.filter fun j : Fin b => ¬ Inv π x N N' (C j) ∧ Im p N (C j) = Op p N).card =
          (Finset.univ.filter fun i : Fin a => ¬ HasNontrivialFlagStabiliser π x N N' (V i)).card
def FirstAuxiliaryStatement : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsClosedSurfaceWeightExtension p π α β x →
    ∀ (e : E) (u : ℤ_[p]), NodalSurfaceGroup.ActsOnSecondHomologyBy p (ProfiniteSurfaceLocalTheorem.tp α) (ProfiniteSurfaceLocalTheorem.tp β) (MulAut.conjNormal e) u →
      ∀ (N : Subgroup π.ker) [Fact (HasFiniteProcyclicOrbit π N)], IsOpen (N : Set π.ker) → ∀ C ∈ LevelEdges₂ π x N, ∀ V ∈ LevelVertices₂ π x N, C ≤ V →
        e ∈ MarkedGraphOfGroups.ExtensionNormaliser π N ⊓ MarkedGraphOfGroups.ExtensionNormaliser π C ⊓ MarkedGraphOfGroups.ExtensionNormaliser π V → ∀ (k : ℕ) (ψ : N →* Multiplicative (ZMod (p ^ k))), IsLocallyConstant ψ →
        ∀ c c' : N, (c : π.ker) ∈ C → (c' : π.ker) = MulAut.conjNormal e (c : π.ker) →
          ψ c' = ψ c ^ (PadicInt.toZModPow k u).val
def CyclotomicCharacterLaws : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsClosedSurfaceWeightExtension p π α β x →
    ∃ (S : Subgroup E) (s0 : E), IsOpen (S : Set E) ∧ π.ker ≤ S ∧ s0 ∈ S ∧ (∀ j : ℕ, 0 < j → MarkedGraphOfGroups.chE π s0 ^ j ≠ 1) ∧
      ∀ e ∈ S, ∀ (N : Subgroup π.ker) [Fact (HasFiniteProcyclicOrbit π N)], IsOpen (N : Set π.ker) → ∀ C ∈ LevelEdges₂ π x N, ∀ V ∈ LevelVertices₂ π x N, C ≤ V →
        e ∈ MarkedGraphOfGroups.ExtensionNormaliser π N ⊓ MarkedGraphOfGroups.ExtensionNormaliser π C ⊓ MarkedGraphOfGroups.ExtensionNormaliser π V → ∀ (k : ℕ) (ψ : N →* Multiplicative (ZMod (p ^ k))), IsLocallyConstant ψ →
        ∀ c c' : N, (c : π.ker) ∈ C → (c' : π.ker) = MulAut.conjNormal e (c : π.ker) →
          ψ c' = ψ c ^ (PadicInt.toZModPow k (MarkedGraphOfGroups.chE π e)).val

end
end AbsoluteGrothendieck.ClosedGroupLevels
