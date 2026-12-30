import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.ChainStatements

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsOpenNormalInExtension PreAll)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
open AbsoluteGrothendieck.LevelTreeComparison (Op nz cj Im CentralisesModProPResidual HasCharacterRank CentraliserModProPResidual₂ IsConjugacyRepresentatives GenBy Lv cE Sv rs)
open AbsoluteGrothendieck.ClosedGroupLevels (LIs LevelVertices₂ LevelEdges₂ LevelCusps₂ LevelFlags₂ Tw Chain LsF NoK Ends)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (Sk Lev Gens Sys IsTreeConnected Onto HasCompatibleGeneratingSystems EdgeRelation zb Uni SatisfiesGraphRelations PresAll)
open AbsoluteGrothendieck.NodalCurveGraphOfGroups (ProfiniteInt₂ PwA)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def HasCofinalNodeLevels {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* Γ)
    {g n : ℕ} (α β : Fin g → π.ker) (x : Fin n → π.ker) : Prop :=
  IsOpen (Γ : Set (padicAbsGaloisGroup p)) ∧ Continuous π ∧ Function.Surjective π ∧ n = 0 ∧ 3 ≤ 2 * g + n ∧
    PreAll α β x ∧ (ClosedGroupLevels.H2O p π α β ∧ ClosedGroupLevels.HoldsOnCofinalNormalSubgroups π) ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π

def Lvl_All : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), HasCofinalNodeLevels p π α β x →
    ∀ (N : Subgroup π.ker), IsOpen (N : Set π.ker) → IsOpen (MarkedGraphOfGroups.ExtensionNormaliser π N : Set E) ∧ (∃ L : Lv x N, LIs π L) ∧
      (∀ L : Lv x N, LIs π L → ProfiniteSurfaceGroupLocal.QuotientKernel L.q = Op p N ∧ L.vt = LevelVertices₂ π x N ∧ L.ed = LevelEdges₂ π x N ∧ L.cu = LevelCusps₂ π x N) ∧
      ∀ (e : E) (X : Subgroup π.ker), (X ∈ LevelVertices₂ π x N → cE π e X ∈ LevelVertices₂ π x (cE π e N)) ∧
        (X ∈ LevelEdges₂ π x N → cE π e X ∈ LevelEdges₂ π x (cE π e N)) ∧ (X ∈ LevelCusps₂ π x N → cE π e X ∈ LevelCusps₂ π x (cE π e N))
def One_All : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), HasCofinalNodeLevels p π α β x →
    ∀ (N : Subgroup π.ker), IsOpen (N : Set π.ker) →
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
def Tw_All : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), HasCofinalNodeLevels p π α β x →
    ∀ (N : Subgroup π.ker), IsOpen (N : Set π.ker) → ∀ V ∈ LevelVertices₂ π x N,
      (∃ (KK : Type) (_ : Field KK) (_ : Algebra (Qb p) KK) (ac : Sv π N V →* RingAut KK), Tw π x N V ac) ∧
      ∀ (KK : Type) [Field KK] [Algebra (Qb p) KK] (ac : Sv π N V →* RingAut KK), Tw π x N V ac →
        (∀ (s : π.ker) (e : Sv π N V), (e : E) = s → (ac e = 1 ↔ CentralisesModProPResidual p N V s)) ∧
        ∀ (e : E) (N2 V2 : Subgroup π.ker) (KK2 : Type) [Field KK2] [Algebra (Qb p) KK2]
          (ac2 : Sv π N2 V2 →* RingAut KK2), N2 = cE π e N → V2 = cE π e V → Tw π x N2 V2 ac2 →
          ∃ θ : KK ≃+* KK2, ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) θ ∧
            (∀ (γ : Sv π N V) (γ2 : Sv π N2 V2), (γ2 : E) = e * γ * e⁻¹ → ∀ w : KK, θ (ac γ w) = ac2 γ2 (θ w)) ∧
            ∀ θ1 : KK ≃+* KK2, ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) θ1 → (∀ (γ : Sv π N V) (γ2 : Sv π N2 V2) (d : V),
              (γ : E) = (d : π.ker) → (γ2 : E) = e * γ * e⁻¹ → ∀ w : KK, θ1 (ac γ w) = ac2 γ2 (θ1 w)) → θ1 = θ
def LevelTreesComparisonStatement : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), HasCofinalNodeLevels p π α β x →
    ∀ (N N' : Subgroup π.ker), IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' →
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
def LevelTowerInclusion : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), HasCofinalNodeLevels p π α β x →
    ∀ (N N' V V' : Subgroup π.ker), IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' → V ∈ LevelVertices₂ π x N → V' ∈ LevelVertices₂ π x N' →
      Im p N V' = V → ∀ (KK : Type) [Field KK] [Algebra (Qb p) KK] (ac : Sv π N V →* RingAut KK)
        (KK' : Type) [Field KK'] [Algebra (Qb p) KK'] (ac' : Sv π N' V' →* RingAut KK'),
        Tw π x N V ac → Tw π x N' V' ac' → ∃ i : KK →ₐ[Qb p] KK',
          (∀ (γ : Sv π N V) (γ' : Sv π N' V'), (γ : E) = γ' → ∀ w : KK, i (ac γ w) = ac' γ' (i w)) ∧
          ∀ w' : KK', (∃ w : KK, i w = w') ↔
            ∀ (o : π.ker) (γ' : Sv π N' V'), o ∈ Op p N → (γ' : E) = o → ac' γ' w' = w'
def VertexRiemannHurwitz : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), HasCofinalNodeLevels p π α β x →
    ∀ (N N' V' : Subgroup π.ker), IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' → V' ∈ LevelVertices₂ π x N' →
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
def NoContractionInversionRamification : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), HasCofinalNodeLevels p π α β x →
    ∀ (N N' : Subgroup π.ker), IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' →
      (∀ V' ∈ LevelVertices₂ π x N', Im p N V' ∈ LevelVertices₂ π x N → ∀ s ∈ N, CentralisesModProPResidual p N' V' s → s ∈ Op p N') →
      (∀ C' V1 V2 : Subgroup π.ker, Ends π x N' C' V1 V2 → Ends π x N (Im p N C') (Im p N V1) (Im p N V2)) ∧
      ∀ V' ∈ LevelVertices₂ π x N', Im p N V' ∈ LevelVertices₂ π x N ∧ ∀ de de' : ℕ, HasCharacterRank p (Op p N) (Im p N V') (de + 1) →
        HasCharacterRank p (Op p N') V' (de' + 1) → V'.relIndex (N ⊓ nz V') * de = de'
def F_All : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), HasCofinalNodeLevels p π α β x →
    ∀ (N : Subgroup π.ker), IsOpen (N : Set π.ker) → NoK π x ⊤ N
def Edg_All : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), HasCofinalNodeLevels p π α β x →
    ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → (LevelEdges₂ π x N).Nonempty
structure In : Prop where
  lvl : Lvl_All p
  one : One_All p
  tw : Tw_All p
  cmp : LevelTreesComparisonStatement p
  levelTowerInclusion₂ : LevelTowerInclusion p
  rh : VertexRiemannHurwitz p
  un : NoContractionInversionRamification p
  f : F_All p
  edge₄ : Edg_All p

section
variable {p} {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (π : E →* Γ) {k n : ℕ} (x : Fin n → π.ker)
structure Fam (N : Subgroup π.ker) {r : ℕ} (vx : GraphFlag k n → Fin (r + 1)) (V : Fin (r + 1) → Subgroup π.ker)
    (X : GraphFlag k n → Subgroup π.ker) (t : Fin k → π.ker) : Prop where
  vt : ∀ v : Fin (r + 1), V v ∈ LevelVertices₂ π x N
  ed : ∀ (e : Fin k) (s : Bool), X (Sum.inl (e, s)) ∈ LevelEdges₂ π x N
  cu : ∀ j : Fin n, ∃ f : π.ker, X (Sum.inr j) = (Cyc (f * x j * f⁻¹) ⊓ N) ⊔ Op p N
  le : ∀ b : GraphFlag k n, X b ≤ V (vx b)
  te : ∀ e : Fin k, X (Sum.inl (e, true)) = cj (t e) (X (Sum.inl (e, false)))
  ne : ∀ e : Fin k, V (vx (Sum.inl (e, true))) ≠ cj (t e) (V (vx (Sum.inl (e, false))))
  allV : ∀ W ∈ LevelVertices₂ π x N, ∃! v : Fin (r + 1), ∃ f : π.ker, W = cj f (V v)
  allF : ∀ W ∈ LevelVertices₂ π x N, ∀ Y ∈ LevelFlags₂ π x N, Y ≤ W → ∃! b : GraphFlag k n, ∃ f : π.ker, W = cj f (V (vx b)) ∧ Y = cj f (X b)
  normaliser_le : ∀ b : GraphFlag k n, nz (X b) ≤ nz (V (vx b))
def Rks (S : Sk k n) (V : Fin (S.r + 1) → Subgroup π.ker) : Prop := ∀ v : Fin (S.r + 1),
  HasCharacterRank p (Op p ⊤) (Im p ⊤ (V v)) (2 * S.gv v + S.nv v - 2 + 1)
def NodalDataLiesOver (N : Subgroup π.ker) {r : ℕ} (V V' : Fin (r + 1) → Subgroup π.ker) (X X' : GraphFlag k n → Subgroup π.ker)
    (t t' : Fin k → π.ker) : Prop :=
  (∀ v : Fin (r + 1), Im p N (V' v) = V v ∧ nz (V' v) ⊔ Op p N = nz (V v)) ∧
  (∀ b : GraphFlag k n, Im p N (X' b) = X b ∧ nz (X' b) ⊔ Op p N = nz (X b)) ∧ ∀ e : Fin k, t' e * (t e)⁻¹ ∈ Op p N
def IsLevelOfNodalData {S : Sk k n} (L : Lev π S) (N : Subgroup π.ker) (V : Fin (S.r + 1) → Subgroup π.ker)
    (X : GraphFlag k n → Subgroup π.ker) (t : Fin k → π.ker) : Prop :=
  L.R = Op p N ∧ (∀ b : GraphFlag k n, L.J b = nz (X b)) ∧ L.t = t ∧ ∀ v : Fin (S.r + 1), L.D v = nz (V v) ∧
    ExtensionNormaliser π (L.D v) = Sv π N (V v) ∧ ∃ ac : Sv π N (V v) →* RingAut (L.KK v), Tw π x N (V v) ac ∧
      ∀ (e : ExtensionNormaliser π (L.D v)) (e' : Sv π N (V v)), (e : E) = e' → L.ac v e = ac e'
end

def Base_Cut : Prop := In p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), HasCofinalNodeLevels p π α β x →
    ∃ (k : ℕ) (S : Sk k n) (V : Fin (S.r + 1) → Subgroup π.ker) (X : GraphFlag k n → Subgroup π.ker) (t : Fin k → π.ker),
      S.IsHyperbolicOfGenus g ∧ Fam π x ⊤ S.vx V X t ∧ Rks π S V
def Up_Cut : Prop := In p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k r : ℕ) (vx : GraphFlag k n → Fin (r + 1)) (N N' : Subgroup π.ker)
    (V : Fin (r + 1) → Subgroup π.ker) (X : GraphFlag k n → Subgroup π.ker) (t : Fin k → π.ker), HasCofinalNodeLevels p π α β x →
    IsOpenNormalInExtension p π N → IsOpenNormalInExtension p π N' → N' ≤ N → Fam π x N vx V X t →
    ∃ (V' : Fin (r + 1) → Subgroup π.ker) (X' : GraphFlag k n → Subgroup π.ker) (t' : Fin k → π.ker),
      Fam π x N' vx V' X' t' ∧ NodalDataLiesOver π N V V' X X' t t'
def LevelFieldsStatement₂ : Prop := In p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (S : Sk k n) (N : Subgroup π.ker)
    (V : Fin (S.r + 1) → Subgroup π.ker) (X : GraphFlag k n → Subgroup π.ker) (t : Fin k → π.ker), HasCofinalNodeLevels p π α β x →
    IsOpenNormalInExtension p π N → (∀ v : Fin (S.r + 1), 3 ≤ 2 * S.gv v + S.nv v) → Fam π x N S.vx V X t → Rks π S V →
    ∃ L : Lev π S, IsLevelOfNodalData π x L N V X t ∧ L.IsFieldData
def LevelGroupsStatement₂ : Prop := In p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (S : Sk k n) (N : Subgroup π.ker)
    (V : Fin (S.r + 1) → Subgroup π.ker) (X : GraphFlag k n → Subgroup π.ker) (t : Fin k → π.ker) (L : Lev π S),
    HasCofinalNodeLevels p π α β x → IsOpenNormalInExtension p π N → Fam π x N S.vx V X t → IsLevelOfNodalData π x L N V X t → L.IsGroupData x


def Rem_Cut : Prop := ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (g m : ℕ) (α β : Fin g → D) (z : Fin m → D) (u : ProfiniteInt₂ˣ), Gens α β z →
    ∃ (α' β' : Fin g → D) (z' : Fin m → D), Gens α' β' z' ∧ ∀ j : Fin m, ∃ d : D, PwA (z j) u (d⁻¹ * z' j * d)
def Mat_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g k : ℕ) (α β : Fin g → F) (S : Sk k 0)
    (D : Fin (S.r + 1) → Subgroup F) (y : GraphFlag k 0 → F) (hy : ∀ b : GraphFlag k 0, y b ∈ D (S.vx b)) (t : Fin k → F),
    PreAll α β (nl F) → S.IsHyperbolicOfGenus g → (∀ v : Fin (S.r + 1), IsClosed (D v : Set F) ∧ Sys (S.gv v) (S.yv D y hy v)) →
    (∀ e : Fin k, Onto 1 (t e) (Cyc (y (Sum.inl (e, true)))) (Cyc (y (Sum.inl (e, false))))) → IsTreeConnected p S.vx D t →
    ∃ (y' : GraphFlag k 0 → F) (hy' : ∀ b : GraphFlag k 0, y' b ∈ D (S.vx b)) (t' : Fin k → F)
      (a a' : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v) (z : ∀ v : Fin (S.r + 1), Fin (S.nv v) → D v),
      HasCompatibleGeneratingSystems (S.gr D y' hy' t' a a' z) (nl F) ∧ (S.gr D y' hy' t' a a' z).Conn p ∧
      (∀ e : Fin k, EdgeRelation (S.gr D y' hy' t' a a' z) e) ∧ ∀ b : GraphFlag k 0, ∃ d ∈ D (S.vx b), Onto 1 d (Cyc (y' b)) (Cyc (y b))
def Mrk_Cut : Prop := Rem_Cut → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (k : ℕ) (S : Sk k 0)
    (D : Fin (S.r + 1) → Subgroup F) (y : GraphFlag k 0 → F) (hy : ∀ b : GraphFlag k 0, y b ∈ D (S.vx b)) (t : Fin k → F)
    (a a' : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v) (z : ∀ v : Fin (S.r + 1), Fin (S.nv v) → D v),
    HasCompatibleGeneratingSystems (S.gr D y hy t a a' z) (nl F) → (S.gr D y hy t a a' z).Conn p → (∀ e : Fin k, EdgeRelation (S.gr D y hy t a a' z) e) →
    ∃ (y' : GraphFlag k 0 → F) (hy' : ∀ b : GraphFlag k 0, y' b ∈ D (S.vx b)) (t' : Fin k → F)
      (c c' : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v) (w : ∀ v : Fin (S.r + 1), Fin (S.nv v) → D v),
      HasCompatibleGeneratingSystems (S.gr D y' hy' t' c c' w) (nl F) ∧ (S.gr D y' hy' t' c c' w).Conn p ∧
      (∀ e : Fin k, EdgeRelation (S.gr D y' hy' t' c c' w) e) ∧ (∀ b : GraphFlag k 0, y' b = zb (S.gr D y' hy' t' c c' w) b) ∧
      ∀ b : GraphFlag k 0, ∃ d ∈ D (S.vx b), y' b = d * y b * d⁻¹
def Uni_Cut : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g k : ℕ) (α β : Fin g → F) (G : CuspidalGraphOfGroups F k 0),
    PreAll α β (nl F) → HasCompatibleGeneratingSystems G (nl F) → G.Conn p → G.Cnt g → (∀ e : Fin k, EdgeRelation G e) → (∀ b : GraphFlag k 0, G.y b = zb G b) →
    ∀ (P : Type) [Group P] [Finite P], Uni G P fun _ : Fin k => 1
def Pre_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (k n : ℕ) (G : CuspidalGraphOfGroups F k n) (x : Fin n → F), HasCompatibleGeneratingSystems G x →
    (∀ v : Fin (G.r + 1), 1 ≤ G.nv v) → (∀ e : Fin k, EdgeRelation G e) → (∀ b : GraphFlag k n, G.y b = zb G b) →
    (∀ (P : Type) [Group P] [Finite P], Uni G P fun _ : Fin k => 1) →
    (∀ v : Fin (G.r + 1), PreAll (G.α v) (G.β v) (G.z v)) ∧ PresAll G

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
