import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.EdgeCount.HomomorphismRank
namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def NoncuspidalNotConjIntoMirror : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), ProP p F → MarkSys p α β x →
    ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D)) (i i' : F →* D) (r : D →* F)
    (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 →
    ∀ (c c' : F) (s : D), s * i c * s⁻¹ = i' c' → c ∈ Cusp x
def MirrorSide : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D)) (i i' : F →* D) (r : D →* F)
    (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 →
    2 ≤ n → (∀ c : F, MaxCyc c → MaxCyc (i' c)) ∧ (∀ c c' : F, ConjCyc (i' c) (i' c') → ConjCyc c c') ∧
      (∀ b (y : F), OrthAll p (i' y) (i (x b)) ∧ OrthAll p (i (x b)) (i' y)) ∧
      ∀ c c' w w', WtC p ρ c w → WtC p ρ c' w' → w + w' ≠ 1 →
        OrthAll p (i c) (i' c') ∧ OrthAll p (i' c) (i c') ∧ OrthAll p (i' c) (i' c')

section graph
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ} (o t : Fin k → Ω)
def Flow (z : Fin k → ZMod p) : Prop :=
  ∀ ω, ∑ s ∈ Finset.univ.filter (fun s => t s = ω), z s = ∑ s ∈ Finset.univ.filter (fun s => o s = ω), z s
def val (ω : Ω) : ℕ :=
  (Finset.univ.filter fun s => t s = ω).card + (Finset.univ.filter fun s => o s = ω).card
end graph

def FlowsByCuspEdges : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (k n : ℕ) (o t : Fin k → Ω) (ι : Fin n ↪ Fin k)
    (w : Fin n → ZMod p), (∀ b, w b ≠ 0) →
    (∀ z, Flow p o t z → (∀ b, z (ι b) = 0) → z = 0) → (∀ z, Flow p o t z → ∑ b, w b * z (ι b) = 0) →
    (∀ a : Fin n → ZMod p, ∑ b, a b = 0 → ∃ z, Flow p o t z ∧ ∀ b, w b * z (ι b) = a b) →
    (∀ ω, 2 ≤ val o t ω) → (∀ s, (∃ z, Flow p o t z ∧ z s ≠ 0) → 3 ≤ val o t (o s) ∧ 3 ≤ val o t (t s)) →
    (∀ s, ∃ z, Flow p o t z ∧ z s ≠ 0) ∧
    (∀ s b μ, s ∉ Set.range ι → ¬ ∀ z, Flow p o t z → z s = μ * z (ι b)) ∧
    ∀ s s' s'' μ μ', s ≠ s' → s ≠ s'' → s' ≠ s'' → s ∉ Set.range ι → s' ∉ Set.range ι →
      s'' ∉ Set.range ι → (∀ z, Flow p o t z → z s' = μ * z s ∧ z s'' = μ' * z s) →
      ∃ b : Fin 3 → Fin n, Function.Injective b ∧ ∀ j j', j ≠ j' → ∀ z, Flow p o t z →
        w (b j) * z (ι (b j)) = 1 → (∀ a, a ≠ b j → a ≠ b j' → z (ι a) = 0) → z s ≠ 0

def TreeCrossingHom : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    orthogonalProcyclicHypotheses p g a b c →
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : CompactSpace V) (_ : T2Space V)
      (_ : TotallyDisconnectedSpace V) (_ : MulAction F V) (_ : ContinuousSMul F V)
      (o t : procyclicCosetSpace c → V), isProfiniteTreeModP p c V o t ∧ isReducedTree c V o t ∧
        ∀ s, (∃ l ∈ locallyConstantHomsZMod p F, l (c s) ≠ 0) → ∀ f : locallyConstantModP p V,
          (∀ e, f (t e) - f (o e) = edgeOrbitIndicator p c s e) → ∃ (z : F) (v : V), f (z • v) ≠ f v
def GenusZeroTreeStatement : Prop := FlowsByCuspEdges p → TreeCrossingHom p → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), ProP p F → MarkSys p α β x →
    ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D)) (i i' : F →* D) (r : D →* F)
    (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 →
    g = 0 → G + 1 = n → ∀ (k : ℕ) (c : Fin k → D) (ι : Fin n ↪ Fin k), orthogonalProcyclicHypotheses p G A B c →
    (∀ b, c (ι b) = i (x b)) →
    (∀ s, ∃ l ∈ locallyConstantHomsZMod p D, l (c s) ≠ 0) ∧
    (∀ s b μ, s ∉ Set.range ι → ¬ ∀ l ∈ locallyConstantHomsZMod p D, l (c s) = μ * l (i (x b))) ∧
    ∀ s s' s'' μ μ', s ≠ s' → s ≠ s'' → s' ≠ s'' → s ∉ Set.range ι → s' ∉ Set.range ι →
      s'' ∉ Set.range ι → (∀ l ∈ locallyConstantHomsZMod p D, l (c s') = μ * l (c s) ∧ l (c s'') = μ' * l (c s)) →
      ∃ b : Fin 3 → Fin n, Function.Injective b ∧ ∀ j j', j ≠ j' → ∀ l ∈ locallyConstantHomsZMod p D,
        l (i (x (b j))) = 1 → (∀ a, a ≠ b j → a ≠ b j' → l (i (x a)) = 0) → l (c s) ≠ 0
def G1Q_Cut : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (ρ' : H0 →* MulAut E) (π : F →* E), Continuous π →
    Function.Surjective π → (∀ σ z, π (ρ σ z) = ρ' σ (π z)) → GalHyp p H0 F ρ →
    openSubgroupHomologyHodgeTate p H0 E ρ' ∧ (∀ d ∈ GaloisEigenclassElements p ρ, π d ∈ GaloisEigenclassElements p ρ') ∧ (OnlyWeightsZeroOne p ρ → OnlyWeightsZeroOne p ρ')
def CuspFilling : Prop := G1Q_Cut p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    ∀ (m : ℕ) (J : Fin m → Fin n), StrictMono J → 1 ≤ m → 3 ≤ 2 * g + m →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (ρ' : H0 →* MulAut E) (α' β' : Fin g → E)
      (x' : Fin m → E) (π : F →* E), MarkedGaloisHypotheses p H0 E ρ' α' β' x' ∧ Continuous π ∧ Function.Surjective π ∧
      (∀ σ z, π (ρ σ z) = ρ' σ (π z)) ∧ (∀ j, π (α j) = α' j ∧ π (β j) = β' j) ∧
      (∀ a, π (x (J a)) = x' a) ∧ ∀ b, b ∉ Set.range J → π (x b) = 1
def LaminarFamilySingletons : Prop :=
  ∀ (X K : Type) [Fintype X] [DecidableEq X] [Fintype K] (I : K → Finset X) (a : K → ℂ_[p]),
    Function.Injective I → (∀ j, (I j).Nonempty) → (∀ b, ∃ j, I j = {b}) →
    (∀ j j', I j ⊆ I j' ∨ I j' ⊆ I j ∨ Disjoint (I j) (I j')) →
    (∀ b b', ∑ j ∈ Finset.univ.filter (fun j => b ∈ I j ∧ b' ∈ I j), a j = 0) → a = 0
def FiniteStructureReduction : Prop := GenusZeroSupportStructure p → LaminarFamilySingletons p → GenusZeroStatement p

def CuspData {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n m : ℕ}
    (x : Fin n → F) (V : Subgroup F) (cu : Fin (m + 1) → Fin n) (τ : Fin (m + 1) → F)
    (μ : Fin (m + 1) → ℕ) (y : Fin (m + 1) → V) : Prop :=
  (∀ e, (y e : F) = τ e * x (cu e) ^ μ e * (τ e)⁻¹ ∧ 0 < μ e ∧
    ∀ a : ℕ, τ e * x (cu e) ^ a * (τ e)⁻¹ ∈ V ↔ μ e ∣ a) ∧ τ (Fin.last m) = 1 ∧
  ∀ c (t : F), ∃! e, cu e = c ∧ ∃ v ∈ V, ∃ a : ℕ, t = v * τ e * x c ^ a
def CuspProperty : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), ProP p F → MarkSys p α β x →
    ∀ V : Subgroup F, IsOpen (V : Set F) → (∀ c1 : Fin n, ∃ m cu τ μ, ∃ y : Fin (m + 1) → V,
      CuspData x V cu τ μ y ∧ cu (Fin.last m) = c1) ∧
      ∀ m cu τ μ (y : Fin (m + 1) → V), CuspData x V cu τ μ y → CuspsOf x V y ∧
        Cyc (y (Fin.last m) : F) = Cyc (x (cu (Fin.last m))) ⊓ V ∧
        ∀ l, IsHom p V l → ∑ e, l (y e) = 0
def SingleRelationModP : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), ProP p F → MarkSys p α β x →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ m cu τ μ (y : Fin (m + 1) → V), CuspData x V cu τ μ y →
      ∀ ξ : Fin (m + 1) → ZMod p, ∑ e, ξ e = 0 → ∃ l ∈ locallyConstantHomsZMod p V, ∀ e, l (y e) = ξ e
def AdaptedBasisExists : Prop := ∀ (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
    [TotallyDisconnectedSpace V], ProP p V → ∀ (R : ℕ) (v : Fin R → (⊤ : Subgroup V)),
    FreeSys p ⊤ R v → (∀ v' : Fin R → (⊤ : Subgroup V),
      (∀ l ∈ locallyConstantHomsZMod p V, (∀ j, l (v' j) = 0) → l = 0) → FreeSys p ⊤ R v') ∧
    ∀ (m : ℕ) (y : Fin m → V), (∀ ξ : Fin m → ZMod p, ∃ l ∈ locallyConstantHomsZMod p V, ∀ e, l (y e) = ξ e) →
      ∃ (h : ℕ) (u : Fin h → V), h + m = R ∧
        ∀ l ∈ locallyConstantHomsZMod p V, (∀ j, l (u j) = 0) → (∀ e, l (y e) = 0) → l = 0
def HasHeisenbergMapKilling {V : Type} [Group V] [TopologicalSpace V] {m : ℕ} (y : Fin m → V) (l l' : V → ZMod p) : Prop :=
  ∃ T : V → ZMod p, IsLocallyConstant T ∧ (∀ a b, T (a * b) = T a + T b + l a * l' b) ∧ ∀ e, T (y e) = 0

def WreathExtensionOfMaps : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), ProP p F → MarkSys p α β x →
    ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D)) (i i' : F →* D) (r : D →* F)
    (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 → (∀ c, r (t c) = 1) →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ m cu τ μ (y : Fin (m + 1) → V), CuspData x V cu τ μ y →
    ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ (θ θ' : V →* P) (κ : Fin (m + 1) → P),
      IsLocallyConstant θ → IsLocallyConstant θ' → (∀ e, θ (y e) = κ e * θ' (y e) * (κ e)⁻¹) →
      ∃ (h : V.comap r →* P) (κ0 : P), IsLocallyConstant h ∧ (∃ e v, κ0 = θ v * κ e * (θ' v)⁻¹ ∧
          cu e = c0 ∧ ∃ a : ℕ, (v : F) * τ e * x c0 ^ a = 1) ∧
        (∀ (v : V) hv, h ⟨i v, hv⟩ = θ v) ∧ (∀ (v : V) hv, h ⟨i' v, hv⟩ = κ0 * θ' v * κ0⁻¹) ∧
        ∀ e hv, h ⟨i (τ e) * t (cu e) * (i' (τ e))⁻¹, hv⟩ = κ e * κ0⁻¹
def CuspidalFormNondegenerate : Prop := ExistsSurfaceDouble p → WreathExtensionOfMaps p → RiemannHurwitzFree p → CuspProperty p → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), ProP p F → MarkSys p α β x →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ m cu τ μ (y : Fin (m + 1) → V), CuspData x V cu τ μ y →
      ∀ l ∈ locallyConstantHomsZMod p V, (∀ e, l (y e) = 0) →
        (∀ l' ∈ locallyConstantHomsZMod p V, (∀ e, l' (y e) = 0) → HasHeisenbergMapKilling p y l l') → l = 0
def MarkedRelatorNormalForm : Prop := AdaptedBasisExists p → ∀ (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
    [TotallyDisconnectedSpace V], ProP p V →
    ∀ (R h m : ℕ) (v : Fin R → (⊤ : Subgroup V)) (u : Fin h → V) (y : Fin (m + 1) → V),
      FreeSys p ⊤ R v → h + m = R → 2 ≤ R →
      (∀ l ∈ locallyConstantHomsZMod p V, (∀ j, l (u j) = 0) → (∀ e : Fin m, l (y e.castSucc) = 0) → l = 0) →
      (∀ l, IsHom p (⊤ : Subgroup V) l → ∑ e, l (y e) = 0) →
      (∀ l ∈ locallyConstantHomsZMod p V, (∀ e, l (y e) = 0) →
        (∀ l' ∈ locallyConstantHomsZMod p V, (∀ e, l' (y e) = 0) → HasHeisenbergMapKilling p y l l') → l = 0) →
      ∃ (g' : ℕ) (α' β' : Fin g' → V) (s : Fin (m + 1) → V), s (Fin.last m) = 1 ∧
        MarkSys p α' β' fun e => s e * y e * (s e)⁻¹
def lam (P : Type) [Group P] : ℕ → Subgroup P
  | 0 => ⊤
  | k + 1 => Subgroup.closure {z | ∃ a ∈ lam P k, z = a ^ p} ⊔ ⁅lam P k, ⊤⁆
def FinitePGroupRelatorNormalForm : Prop :=
  ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ (g m : ℕ) (a b : Fin g → P) (y : Fin (m + 1) → P),
    Subgroup.closure (Set.range a ∪ Set.range b ∪ Set.range fun e : Fin m => y e.castSucc) = ⊤ →
    rel a b y ∈ ⁅lam p P 1, (⊤ : Subgroup P)⁆ →
    ∃ (a' b' : Fin g → P) (s : Fin (m + 1) → P), (∀ j, (a j)⁻¹ * a' j ∈ lam p P 1 ∧
      (b j)⁻¹ * b' j ∈ lam p P 1) ∧ s (Fin.last m) = 1 ∧ rel a' b' (fun e => s e * y e * (s e)⁻¹) = 1
def WeightOneMultiplicity : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    OnlyWeightsZeroOne p ρ → ∀ Th, ThSpec p ρ ⊤ Th → g + n - 1 ≤ mult p (⊤ : Subgroup F) Th 1
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
