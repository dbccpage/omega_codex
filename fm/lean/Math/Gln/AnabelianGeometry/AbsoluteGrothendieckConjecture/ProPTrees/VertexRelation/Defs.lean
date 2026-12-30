import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CrossedMapStatements
namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def vertexFamilyJump {F A : Type} [Group F] [AddGroup A] {k R : ℕ} (c : Fin k → F) (ωs : Fin k × Bool → Fin R)
    (xs : Fin k × Bool → F) (h : Fin R → F → A) (s : Fin k) : A :=
  h (ωs (s, true)) ((xs (s, true))⁻¹ * c s * xs (s, true)) -
    h (ωs (s, false)) ((xs (s, false))⁻¹ * c s * xs (s, false))

def PadicIntNoPPowerRootsOfUnity : Prop := p ≠ 2 → ∀ (χ : ℤ_[p]) (n : ℕ), χ ^ (p ^ n) = 1 → χ = 1

def ModPHomLiftsToPadicInt : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), ProP p F →
    SurfSys p ⊤ g a b → ∀ N : Subgroup F, IsClosed (N : Set F) → ∀ h, isLocallyConstantHomZMod p N h →
    ∃ l, IsHom p N l ∧ ∀ x ∈ N, PadicInt.toZMod (l x) = h x

def ProcyclicInterSubgroup : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (W : Subgroup F) [W.Normal], IsOpen (W : Set F) → ∀ c : F,
    Cyc c ⊓ W = Cyc (c ^ orderOf (QuotientGroup.mk' W c))

def ProcyclicCosetOrbitCount : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (W : Subgroup F) [W.Normal], IsOpen (W : Set F) → ∀ (c : F)
    (ι : Type) [Fintype ι] (q : ι → F ⧸ Cyc c), (∀ e, ∃ j, ∃ w ∈ W, w • q j = e) →
    (∀ j j', ∀ w ∈ W, w • q j = q j' → j = j') →
    Fintype.card ι * orderOf (QuotientGroup.mk' W c) = W.index

def JumpRelationUnitCoeffsUnique : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F) (V : Type)
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V]
    [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), ProP p F → SurfSys p ⊤ g a b → isProfiniteTreeModP p c V o t →
    (∀ s, MaxCyc (c s)) → NoPartIsCoboundary p c o t → (∀ s, ∃ l ∈ locallyConstantHomsZMod p F, l (c s) ≠ 0) →
    ∀ (R : ℕ) (r : Fin R → V) ωs xs, Reps c o t r ωs xs → ∃ ε : Fin k → ℤ_[p]ˣ,
      (∀ h : Fin R → F → ℤ_[p], (∀ ω, IsHom p (stabilizer F (r ω)) (h ω)) →
        ∑ s, (ε s : ℤ_[p]) * vertexFamilyJump c ωs xs h s = 0) ∧
      ∀ z : Fin k → ℤ_[p], (∀ h : Fin R → F → ℤ_[p], (∀ ω, IsHom p (stabilizer F (r ω)) (h ω)) →
        ∑ s, z s * vertexFamilyJump c ωs xs h s = 0) → ∀ s s', z s * ε s' = z s' * ε s

def JumpRelationDescent : Prop := JumpRelationUnitCoeffsUnique p → PadicIntNoPPowerRootsOfUnity p → ProcyclicInterSubgroup → ProcyclicCosetOrbitCount →
  ModPHomLiftsToPadicInt p → PrimitivityStatement p → TreeForOpenNormalSubgroup p → ExistsRepresentatives p → RelationStatement p
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
