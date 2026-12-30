import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Statement

namespace AbsoluteGrothendieck.LevelTreeComparison
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Quo_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → IsOpen (ExtensionNormaliser π N : Set E) ∧
      ∃ (EU : Subgroup E) (Γ1 : Subgroup (padicAbsGaloisGroup p)) (E1 : Type) (_ : Group E1) (_ : TopologicalSpace E1)
        (_ : IsTopologicalGroup E1) (_ : CompactSpace E1) (_ : T2Space E1) (_ : TotallyDisconnectedSpace E1)
        (π1 : E1 →* Γ1) (Q : EU →* E1) (q : N →* π1.ker) (g1 n1 : ℕ) (α1 β1 : Fin g1 → π1.ker) (y : Fin n1 → π1.ker)
        (cb : Fin n1 → Fin n) (tb : Fin n1 → π.ker), EU ≤ ExtensionNormaliser π N ∧ ProfiniteSurfaceGroupLocal.Quo p π N EU π1 Q q ∧ ProfiniteSurfaceGroupLocal.ListsCuspDoubleCosets x N cb tb ∧
        ProfiniteSurfaceGroupLocal.Img x q cb tb y ∧ Hyp p π1 α1 β1 y ∧ ∀ z : π1.ker, HasFiniteNormaliserOrbit π q z ↔ HasFiniteConjClassOrbit π1 z
def Exa_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ (N U : Subgroup π.ker) (η : Subgroup π.ker → Subgroup π.ker → ZMod p), IsOpen (U : Set π.ker) → U ≤ N →
      (∀ C V1 V2 : Subgroup π.ker, Ends π x N C V1 V2 → η C V1 + η C V2 = 0 ∧ ∀ u ∈ U, η (cj u C) (cj u V1) = η C V1) →
      ∃ (f : Subgroup π.ker → ZMod p) (U2 : Subgroup π.ker), IsOpen (U2 : Set π.ker) ∧ U2 ≤ U ∧
        (∀ V ∈ LevelVertices π x N, ∀ u ∈ U2, f (cj u V) = f V) ∧
        ∀ C V1 V2 : Subgroup π.ker, Ends π x N C V1 V2 → f V2 - f V1 = η C V2
def InvertedEdgeVanishes : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N N' : Subgroup π.ker, IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' →
      (∀ C : Subgroup π.ker, Inv π x N N' C → Im p N C = Op p N) ∧
      (∀ X ∈ LevelFlags π x N', ∀ V ∈ LevelVertices π x N', X ≤ V → ¬ Inv π x N N' X → N ⊓ nz X ≤ nz V) ∧
      ∀ C ∈ LevelCusps π x N', Im p N C ∈ LevelCusps π x N
open Classical in
def A_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N N' : Subgroup π.ker, IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' →
      ∀ (a b : ℕ) (V : Fin a → Subgroup π.ker) (C : Fin b → Subgroup π.ker) (h : Fin a → ℕ), IsConjugacyRepresentatives (LevelVertices π x N') N V →
        IsConjugacyRepresentatives (LevelEdges π x N') N C → (∀ i : Fin a, HasCharacterRank p (Op p N') (N ⊓ nz (V i)) (h i)) →
        ∑ i : Fin a, h i ≤ N.index * (2 * g + n - 2) + a + (Finset.univ.filter fun j : Fin b => Inv π x N N' (C j)).card
open Classical in
def B_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N N' : Subgroup π.ker, IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' →
      ∀ (a b : ℕ) (V : Fin a → Subgroup π.ker) (C : Fin b → Subgroup π.ker) (ρ : Fin a → ℕ), IsConjugacyRepresentatives (LevelVertices π x N') N V →
        IsConjugacyRepresentatives (LevelEdges π x N') N C → (∀ i : Fin a, HasCharacterRank p (Op p N) (Im p N (V i)) (ρ i)) →
        N.index * (2 * g + n - 2) + a ≤ ∑ i : Fin a, ρ i +
          (Finset.univ.filter fun j : Fin b => ¬ Inv π x N N' (C j) ∧ Im p N (C j) = Op p N).card
open Classical in
def G_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N N' : Subgroup π.ker, IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' →
      ∀ (a b : ℕ) (V : Fin a → Subgroup π.ker) (C : Fin b → Subgroup π.ker), IsConjugacyRepresentatives (LevelVertices π x N') N V → IsConjugacyRepresentatives (LevelEdges π x N') N C →
        (Finset.univ.filter fun i : Fin a => ¬ HasNonvanishingFlag π x N N' (V i)).card ≤
          (Finset.univ.filter fun j : Fin b => ¬ Inv π x N N' (C j) ∧ Im p N (C j) = Op p N).card ∧
        ((Finset.univ.filter fun j : Fin b => ¬ Inv π x N N' (C j) ∧ Im p N (C j) = Op p N).card ≤
          (Finset.univ.filter fun i : Fin a => ¬ HasNonvanishingFlag π x N N' (V i) ∧ Im p N (V i) = Op p N).card →
          ∀ (U : Subgroup π.ker) (f : Subgroup π.ker → Prop), IsOpen (U : Set π.ker) → Op p N ≤ U → U ≤ N →
            (∀ W ∈ LevelVertices π x N', ∀ u ∈ U, f (cj u W) ↔ f W) →
            (∀ X V1 V2 : Subgroup π.ker, Ends π x N' X V1 V2 → Im p N X ≠ Op p N → (f V1 ↔ f V2)) →
            ∀ V1 V2 : Subgroup π.ker, HasNonvanishingFlag π x N N' V1 → HasNonvanishingFlag π x N N' V2 → (f V1 ↔ f V2)) ∧
        ∀ (m : Fin a → ℕ) (O : Fin a → Subgroup π.ker) (z : ∀ i : Fin a, Fin (m i) → (N ⊓ nz (V i) : Subgroup π.ker))
          (X : ∀ i : Fin a, Fin (m i) → Subgroup π.ker), (∀ i : Fin a, LsF π x N' (V i) (N ⊓ nz (V i)) (O i) (z i) (X i)) →
          ∑ i : Fin a, (Finset.univ.filter fun j : Fin (m i) => Im p N (X i j) = Op p N).card =
            2 * (Finset.univ.filter fun j : Fin b => ¬ Inv π x N N' (C j) ∧ Im p N (C j) = Op p N).card +
              (Finset.univ.filter fun j : Fin b => Inv π x N N' (C j)).card

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k n : ℕ} (G : CuspidalGraphOfGroups F k n)
def Big (v : Fin (G.r + 1)) : Prop := MarkSys p (G.α v) (G.β v) (G.z v) ∧
  ∀ j : Fin (G.nv v), ∃ d ∈ G.D v, Cyc (G.z v j : F) = Cyc (d * G.y (G.ev v j).1 * d⁻¹)
def Mid (v : Fin (G.r + 1)) : Prop := G.gv v = 0 ∧ G.nv v = 2 ∧ ∀ b : GraphFlag k n, G.vx b = v → G.D v = Cyc (G.y b)
def IsStructureWithBivalentVertices (x : Fin n → F) : Prop := (∀ v : Fin (G.r + 1), IsClosed (G.D v : Set F) ∧ (Big p G v ∨ Mid G v)) ∧
  (∀ e : Fin k, G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹ * G.y (Sum.inl (e, true)) = 1) ∧
  ∀ j : Fin n, ConjCyc (x j) (G.y (Sum.inr j))
end
def Good_Cut : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (k : ℕ) (G : CuspidalGraphOfGroups F k n),
    ProP p F → MarkSys p α β x → IsStructureWithBivalentVertices p G x → G.Conn p →
    ∑ v : Fin (G.r + 1), (2 * G.gv v + G.nv v) + 2 = 2 * g + n + 2 * (G.r + 1) →
    ∃ (k' : ℕ) (G' : CuspidalGraphOfGroups F k' n) (φ : Fin (G'.r + 1) → Fin (G.r + 1)), G'.Good p x g ∧ G'.Rig ∧ Function.Injective φ ∧
      (∀ v : Fin (G'.r + 1), G'.D v = G.D (φ v)) ∧ (∀ w : Fin (G.r + 1), Big p G w ↔ ∃ v : Fin (G'.r + 1), φ v = w) ∧
      (∀ b' : GraphFlag k' n, ∃ b : GraphFlag k n, G.vx b = φ (G'.vx b') ∧ ∃ d ∈ G'.D (G'.vx b'), Cyc (G'.y b') = Cyc (d * G.y b * d⁻¹)) ∧
      (∀ b : GraphFlag k n, ∃ b' : GraphFlag k' n, ConjCyc (G'.y b') (G.y b))
def Fix_Cut : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (k : ℕ) (G : CuspidalGraphOfGroups F k n),
    ProP p F → MarkSys p α β x → G.Good p x g → ∀ (H : Subgroup F) (v w : Fin (G.r + 1)) (f : F), IsClosed (H : Set F) →
    H ≤ G.D v → H ≤ cj f (G.D w) → (v = w ∧ f ∈ G.D v) ∨ ∃ (e : Fin k) (s : F), H ≤ Cyc (s * G.c e * s⁻¹)
def FewerEdgesLargerVertexGroups : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (k k' : ℕ) (G : CuspidalGraphOfGroups F k n)
    (G' : CuspidalGraphOfGroups F k' n), ProP p F → MarkSys p α β x → G.Good p x g → G'.Good p x g →
    (∀ e' : Fin k', ∃ e : Fin k, ConjCyc (G.c e) (G'.c e')) →
    ∀ v : Fin (G.r + 1), ∃ (w : Fin (G'.r + 1)) (f : F), G.D v ≤ cj f (G'.D w)
def TowerGroupHasNoNode₂ : Prop := p ≠ 2 → ∀ (F1 : Type) [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1] (g1 n1 : ℕ) (α1 β1 : Fin g1 → F1) (y : Fin n1 → F1)
    (KK : Type) [Field KK] [Algebra (Qb p) KK] (af : F1 →* RingAut KK)
    (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] (pr : D →* padicAbsGaloisGroup p)
    (Φ : D →* RingAut KK) (κ : D →* MulAut F1), ProP p F1 → MarkSys p α1 β1 y → ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ y g1 →
    ProfiniteSurfaceGroupLocal.IsArithmeticSemilinearAction p af pr Φ → (∀ (d : D) (f : F1), Φ d * af f * (Φ d)⁻¹ = af (κ d f)) →
    ∀ c : F1, MaxCyc c → c ∉ Cusp y → ¬ ∃ S : Finset F1, ∀ d : D, ∃ z ∈ S, ConjCyc z (κ d c)
open Classical in
def Fld_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsMarkedProfiniteSurfaceExtension p π α β x →
    ∀ N N' : Subgroup π.ker, IsOpen (N' : Set π.ker) → N' ≤ N → N ≤ nz N' → ∀ V' ∈ LevelVertices π x N',
      ∀ (KK' : Type) [Field KK'] [Algebra (Qb p) KK'] (ac' : Sv π N' V' →* RingAut KK'), Tw π x N' V' ac' →
      ∀ (F1 : Type) [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1] (q : N →* F1), ProfiniteSurfaceGroupLocal.Up p N q →
      ∃ (h : ∀ a : (N ⊓ nz V' : Subgroup π.ker), ((a : π.ker) : E) ∈ Sv π N' V') (γ m ρ al : ℕ)
        (z : Fin m → (N ⊓ nz V' : Subgroup π.ker)) (X : Fin m → Subgroup π.ker) (a : Fin al → Fin m),
        LsF π x N' V' (N ⊓ nz V') (CentraliserModProPResidual₂ p N' V' ⊓ N) z X ∧ 1 ≤ m ∧ Function.Injective a ∧
        (∀ j : Fin m, Im p N (X j) ≠ Op p N ↔ ∃ i : Fin al, a i = j) ∧
        HasCharacterRank p (Op p N') (N ⊓ nz V') (2 * γ + m - 1) ∧ HasCharacterRank p (Op p N) (Im p N V') ρ ∧
        (∀ de' : ℕ, HasCharacterRank p (Op p N') V' (de' + 1) →
          (V'.relIndex (N ⊓ nz V') : ℤ) * (2 * γ - 2 + m) ≤ (Op p N').relIndex (CentraliserModProPResidual₂ p N' V' ⊓ N) * de' ∧
          ((V'.relIndex (N ⊓ nz V') : ℤ) * (2 * γ - 2 + m) = (Op p N').relIndex (CentraliserModProPResidual₂ p N' V' ⊓ N) * de' →
            GenBy (N ⊓ nz V') (CentraliserModProPResidual₂ p N' V' ⊓ N) (2 * γ + m - 1) ∧
            ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps (Qb p) (rs π ac' (N ⊓ nz V') h) ((CentraliserModProPResidual₂ p N' V' ⊓ N).subgroupOf (N ⊓ nz V')) z γ)) ∧
        (al = 0 → ρ + 1 ≤ 2 * γ ∨ (γ = 0 ∧ ρ = 0 ∧ Im p N V' = Op p N)) ∧
        (1 ≤ al → ρ + 1 ≤ 2 * γ + al ∧ 2 ≤ 2 * γ + al ∧ (ρ + 1 = 2 * γ + al →
          ∀ D : Subgroup F1, D = ((N ⊓ nz V').subgroupOf N).map q → ∃ w : Fin al → D,
            (∀ (i : Fin al) (u : N), (u : π.ker) = z (a i) → (w i : F1) = q u) ∧
            (2 * γ + al = 2 → γ = 0 ∧ ∀ i : Fin al, D = Cyc (w i : F1)) ∧
            (3 ≤ 2 * γ + al → ∃ (α1 β1 : Fin γ → D) (w' : Fin al → D), MarkSys p α1 β1 w' ∧
              ∀ i : Fin al, ConjCyc (w i) (w' i)) ∧
            ∃ (L : Type) (_ : Field L) (_ : Algebra (Qb p) L) (i : L →ₐ[Qb p] KK') (af : D →* RingAut L),
              ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ w γ ∧
              (∀ w' : KK', (∃ l : L, i l = w') ↔
                ∀ (o : π.ker) (γ' : Sv π N' V'), o ∈ Op p N → (γ' : E) = o → ac' γ' w' = w') ∧
              ∀ (u : N) (d : D) (γ' : Sv π N' V'), (d : F1) = q u → (γ' : E) = (u : π.ker) →
                ∀ l : L, i (af d l) = ac' γ' (i l)))

end
end AbsoluteGrothendieck.LevelTreeComparison
