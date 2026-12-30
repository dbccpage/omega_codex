import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CentralExtension.Defs
namespace AbsoluteGrothendieck.ProPTreeDecomposition
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section tree
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} (c : Fin k → F)
  {V : Type} [TopologicalSpace V] [MulAction F V] (o t : procyclicCosetSpace c → V)
def IsTreeCrossedMap (v0 : V) (u : F → measureModP p (procyclicCosetSpace c)) : Prop :=
  ∀ (g : F) (f : locallyConstantModP p (procyclicCosetSpace c)) (A : locallyConstantModP p V), (∀ e, A (t e) - A (o e) = f e) →
    u g f = A (g • v0) - A v0
def NoPartIsCoboundary : Prop := ∀ v0 u, IsTreeCrossedMap p c o t v0 u → ∀ s, ¬ ∃ m, ∀ g, measureOrbitPart p c s (u g) = measureCoboundary p m g
def Reps {R : ℕ} (r : Fin R → V) (ωs : Fin k × Bool → Fin R) (xs : Fin k × Bool → F) : Prop :=
  (∀ w, ∃ ω, ∃ x : F, x • r ω = w) ∧ (∀ ω ω' (x : F), x • r ω = r ω' → ω = ω') ∧
    ∀ f, xs f • r (ωs f) = baseEdgeEndpoint c o t f
end tree
def IsHomModPrimePow (m : ℕ) {F : Type} [Group F] [TopologicalSpace F] (G : Subgroup F) (h : F → ZMod (p ^ m)) : Prop :=
  IsLocallyConstant (fun x : G => h x) ∧ ∀ x ∈ G, ∀ y ∈ G, h (x * y) = h x + h y

def ExistsTreeNoPartCoboundary : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    orthogonalProcyclicHypotheses p g a b c → ∃ (V : Type) (_ : TopologicalSpace V) (_ : CompactSpace V) (_ : T2Space V)
      (_ : TotallyDisconnectedSpace V) (_ : MulAction F V) (_ : ContinuousSMul F V) (o t : procyclicCosetSpace c → V),
      isProfiniteTreeModP p c V o t ∧ isReducedTree c V o t ∧ NoPartIsCoboundary p c o t
def CoboundaryFixesVertex : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (k : ℕ) (c : Fin k → F) (V : Type) [TopologicalSpace V] [CompactSpace V] [T2Space V]
    [TotallyDisconnectedSpace V] [MulAction F V] [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), ProP p F →
    isProfiniteTreeModP p c V o t →
    ∀ v0, (∃ u, IsTreeCrossedMap p c o t v0 u ∧ isCrossedMeasureMap p u) ∧ ∀ u, IsTreeCrossedMap p c o t v0 u → ∀ Γ : Subgroup F,
      IsClosed (Γ : Set F) → (∃ m, ∀ g ∈ Γ, u g = measureCoboundary p m g) → ∃ v : V, ∀ g ∈ Γ, g • v = v
def FixesTwoVerticesFixesEdge : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (k : ℕ) (c : Fin k → F) (V : Type) [TopologicalSpace V] [CompactSpace V] [T2Space V]
    [TotallyDisconnectedSpace V] [MulAction F V] [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), ProP p F →
    isProfiniteTreeModP p c V o t →
    ∀ (Γ : Subgroup F) (v v' : V), IsClosed (Γ : Set F) → v ≠ v' → (∀ g ∈ Γ, g • v = v ∧ g • v' = v') →
      ∃ e, (o e = v ∨ t e = v) ∧ ∀ g ∈ Γ, g • e = e
def CoboundaryOnStabilisers : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F) (V : Type)
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V]
    [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), ProP p F → SurfSys p ⊤ g a b → isProfiniteTreeModP p c V o t →
    (∀ s, MaxCyc (c s)) → NoPartIsCoboundary p c o t → ∀ u : F → measureModP p (procyclicCosetSpace c), isCrossedMeasureMap p u → ∀ v : V,
      ∃ m, ∀ g ∈ stabilizer F v, u g = measureCoboundary p m g
def FD_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F) (V : Type)
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V]
    [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), ProP p F → SurfSys p ⊤ g a b → isProfiniteTreeModP p c V o t →
    ∀ v : V, FiniteDimensional (ZMod p) (locallyConstantHomsZMod p (stabilizer F v))
def FreenessStep : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), ProP p F →
    SurfSys p ⊤ g a b → ∀ G : Subgroup F, IsClosed (G : Set F) → ¬ IsOpen (G : Set F) →
    FiniteDimensional (ZMod p) (locallyConstantHomsZMod p G) → IsFreeProP p (⊤ : Subgroup G)
def FiniteRankClosedSubgroupRetract : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], ProP p F → IsFreeProP p (⊤ : Subgroup F) → ∀ G U0 : Subgroup F,
    IsClosed (G : Set F) → IsOpen (U0 : Set F) → G ≤ U0 → FiniteDimensional (ZMod p) (locallyConstantHomsZMod p G) →
    ∃ (U : Subgroup F) (h : G ≤ U) (π : U →* G), IsOpen (U : Set F) ∧ U ≤ U0 ∧ Continuous π ∧
      ∀ x : G, π ⟨x, h x.2⟩ = x
def ConnectingMapJumps : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F) (V : Type)
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V]
    [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), ProP p F → SurfSys p ⊤ g a b → isProfiniteTreeModP p c V o t →
    ∀ (R : ℕ) (r : Fin R → V) ωs xs, Reps c o t r ωs xs → (∀ s, c s ≠ 1) → ∀ m : ℕ, 1 ≤ m →
    ∃ u : Fin k → ZMod (p ^ m),
      (∀ h : Fin R → F → ZMod (p ^ m), (∀ ω, IsHomModPrimePow p m (stabilizer F (r ω)) (h ω)) →
        ∑ s, u s * (h (ωs (s, true)) ((xs (s, true))⁻¹ * c s * xs (s, true)) -
          h (ωs (s, false)) ((xs (s, false))⁻¹ * c s * xs (s, false))) = 0) ∧
      ∀ θ : Fin k → ZMod p, ∑ s, ((u s).val : ZMod p) * θ s = 0 →
        ∃ h : Fin R → F → ZMod p, (∀ ω, isLocallyConstantHomZMod p (stabilizer F (r ω)) (h ω)) ∧ ∀ s,
          h (ωs (s, true)) ((xs (s, true))⁻¹ * c s * xs (s, true)) -
            h (ωs (s, false)) ((xs (s, false))⁻¹ * c s * xs (s, false)) = θ s
def CountStatement : Prop := ConnectingMapJumps p → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F) (V : Type)
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V]
    [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), ProP p F → SurfSys p ⊤ g a b → isProfiniteTreeModP p c V o t →
    ∀ (R : ℕ) (r : Fin R → V) ωs xs, Reps c o t r ωs xs → (∀ s, c s ≠ 1) → 0 < k →
    ∀ ε : Fin k × Bool → ZMod p, (∀ f, ε f ≠ 0) →
    (∀ ω h, isLocallyConstantHomZMod p (stabilizer F (r ω)) h →
      ∑ f ∈ Finset.univ.filter (fun f => ωs f = ω), ε f * h ((xs f)⁻¹ * c f.1 * xs f) = 0) →
    ∀ ω, (∀ ξ : Fin k × Bool → ZMod p, ∑ f ∈ Finset.univ.filter (fun f => ωs f = ω), ε f * ξ f = 0 →
        ∃ h, isLocallyConstantHomZMod p (stabilizer F (r ω)) h ∧ ∀ f, ωs f = ω → h ((xs f)⁻¹ * c f.1 * xs f) = ξ f) ∧
      ∀ h, isLocallyConstantHomZMod p (stabilizer F (r ω)) h → (∀ f, ωs f = ω → h ((xs f)⁻¹ * c f.1 * xs f) = 0) →
        (∀ h', isLocallyConstantHomZMod p (stabilizer F (r ω)) h' → (∀ f, ωs f = ω → h' ((xs f)⁻¹ * c f.1 * xs f) = 0) →
          ∃ T : F → ZMod p, IsLocallyConstant (fun x : stabilizer F (r ω) => T x) ∧
            (∀ x ∈ stabilizer F (r ω), ∀ y ∈ stabilizer F (r ω), T (x * y) = T x + T y + h x * h' y) ∧
            ∀ f, ωs f = ω → T ((xs f)⁻¹ * c f.1 * xs f) = 0) → ∀ x ∈ stabilizer F (r ω), h x = 0
def PrimitivityStatement : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    ProP p F → SurfSys p ⊤ g a b → (∀ s, c s ≠ 1) → ∃ W : Subgroup F, W.Normal ∧ IsOpen (W : Set F) ∧
      ∀ s y, IsLift W (c s) y → ∃ l, isLocallyConstantHomZMod p W l ∧ l y ≠ 0
def TreeForOpenNormalSubgroup : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F) (V : Type)
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V]
    [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), ProP p F → SurfSys p ⊤ g a b → isProfiniteTreeModP p c V o t →
    (∀ s, MaxCyc (c s)) → isReducedTree c V o t → NoPartIsCoboundary p c o t → ∀ W : Subgroup F, W.Normal → IsOpen (W : Set F) →
    ∃ (k' : ℕ) (y : Fin k' → W) (η : procyclicCosetSpace y ≃ₜ procyclicCosetSpace c), (∀ (w : W) e, η (w • e) = (w : F) • η e) ∧
      (∀ j, MaxCyc (y j) ∧ IsLift W (c (η (baseEdge y j)).1) (y j)) ∧
      isProfiniteTreeModP p y V (o ∘ η) (t ∘ η) ∧ NoPartIsCoboundary p y (o ∘ η) (t ∘ η)
def RelationStatement : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F) (V : Type)
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V]
    [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), ProP p F → SurfSys p ⊤ g a b → isProfiniteTreeModP p c V o t →
    (∀ s, MaxCyc (c s)) → isReducedTree c V o t → NoPartIsCoboundary p c o t →
    ∀ (R : ℕ) (r : Fin R → V) ωs xs, Reps c o t r ωs xs → ∃ ε : Fin k × Bool → ℤ_[p]ˣ,
      ∀ ω l, IsHom p (stabilizer F (r ω)) l →
        ∑ f ∈ Finset.univ.filter (fun f => ωs f = ω), (ε f : ℤ_[p]) * l ((xs f)⁻¹ * c f.1 * xs f) = 0
def StabiliserOnOneSide : Prop := CoboundaryOnStabilisers p → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), ProP p F → MarkSys p α β x →
    ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D)) (i i' : F →* D) (r : D →* F)
    (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 →
    ∀ (k : ℕ) (c : Fin k → D) (ι : Fin n → Fin k) (V : Type) [TopologicalSpace V] [CompactSpace V]
      [T2Space V] [TotallyDisconnectedSpace V] [MulAction D V] [ContinuousSMul D V] (o' t' : procyclicCosetSpace c → V),
      (∀ b, c (ι b) = i (x b)) → Function.Injective ι → (∀ s, MaxCyc (c s)) → isProfiniteTreeModP p c V o' t' →
      NoPartIsCoboundary p c o' t' → ∀ v : V, ∃ s : D, (∀ z ∈ stabilizer D v, ∃ f, z = s * i f * s⁻¹) ∨
        ∀ z ∈ stabilizer D v, ∃ f, z = s * i' f * s⁻¹
def OrthogonalityOneCusp : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), ProP p F → MarkSys p α β x →
    ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D)) (i i' : F →* D) (r : D →* F)
    (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 →
    n = 1 → (∀ c, r (t c) = 1) → ∀ c (y : F), OrthAll p (i y) (i (x c)) ∧ OrthAll p (i (x c)) (i y)
def TransportStatement : Prop := CoboundaryOnStabilisers p → CoboundaryFixesVertex p → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F) (V : Type)
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V]
    [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), ProP p F → SurfSys p ⊤ g a b → isProfiniteTreeModP p c V o t →
    (∀ s, MaxCyc (c s)) → NoPartIsCoboundary p c o t → ∀ φ : MulAut F, Continuous φ →
    (∀ s, ConjCyc (c s) (φ (c s))) → ∀ v : V, ∃ v' : V, ∀ z ∈ stabilizer F v, φ z • v' = v'
def StabilityStep : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    ∀ (c : F) (H : Subgroup (padicInertiaSubgroup p)), IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 →
      (∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ConjCyc c (ρ σ c)) → c ∈ GaloisEigenclassElements p ρ
end
end AbsoluteGrothendieck.ProPTreeDecomposition
