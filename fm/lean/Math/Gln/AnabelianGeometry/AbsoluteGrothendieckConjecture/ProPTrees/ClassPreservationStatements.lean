import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.TreeStatements
namespace AbsoluteGrothendieck.ProPTreeDecomposition
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section gal
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
def OpenKeepsCyclicClass (ρ : H0 →* MulAut F) (c : F) : Prop :=
  ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
    ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ConjCyc c (ρ σ c)
def OpenKeepsSubgroupUpToConj (ρ : H0 →* MulAut F) (D : Subgroup F) : Prop :=
  ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
    ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∃ f : F, ∀ d, f * ρ σ d * f⁻¹ ∈ D ↔ d ∈ D
def OpenActsByCyclotomicOnClass (ρ : H0 →* MulAut F) (c : F) : Prop :=
  ∃ e : Multiplicative ℤ_[p] →* F, Continuous e ∧ e (Multiplicative.ofAdd 1) = c ∧
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H →
      ∃ s : F, ρ σ c = s * e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * s⁻¹
def Per (D : Subgroup F) {m : ℕ} (y : Fin m → D) (S : Set F) : Prop :=
  ∀ d : D, (d : F) ∈ S → d ∈ Cusp y
def Paired {k r : ℕ} (z : Fin k → F) (D : Fin r → Subgroup F) (o t : Fin k → Fin r) (a a' : Fin k → F)
    (nv : Fin r → ℕ) (y : ∀ v, Fin (nv v) → D v) : Prop :=
  ∀ v, ∃ φ : Fin (nv v) ≃ {f : Fin k × Bool // cond f.2 (t f.1) (o f.1) = v}, ∀ e, ∃ u ∈ D v,
    Cyc (y v e : F) = Cyc (u * ((cond (φ e).1.2 (a' (φ e).1.1) (a (φ e).1.1))⁻¹ * z (φ e).1.1 *
      cond (φ e).1.2 (a' (φ e).1.1) (a (φ e).1.1)) * u⁻¹)
def Fam {D : Type} [Group D] (i i' : F →* D) {n m : ℕ} (x : Fin n → F) (c : Fin m → F) :
    Fin (n + (m + m)) → D :=
  Fin.append (fun b => i (x b)) (Fin.append (fun j => i (c j)) (fun j => i' (c j)))
end gal

def CuspsAreEdgeGroupsAtVertex {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k R : ℕ} (c : Fin k → F)
    {V : Type} [MulAction F V] (r : Fin R → V) (ωs : Fin k × Bool → Fin R) (xs : Fin k × Bool → F)
    (ω : Fin R) {g' n' : ℕ} (α β : Fin g' → stabilizer F (r ω)) (y : Fin n' → stabilizer F (r ω)) : Prop :=
  MarkSys p α β y ∧ ∃ φ : Fin n' ≃ {f : Fin k × Bool // ωs f = ω}, ∀ e, ∃ v ∈ stabilizer F (r ω),
    Cyc (y e : F) = Cyc (v * ((xs (φ e))⁻¹ * c (φ e).1.1 * xs (φ e)) * v⁻¹)

def ExistsRepresentatives : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (k : ℕ) (c : Fin k → F) (V : Type)
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V]
    [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), isProfiniteTreeModP p c V o t →
    ∃ (R : ℕ) (r : Fin R → V) (ωs : Fin k × Bool → Fin R) (xs : Fin k × Bool → F), Reps c o t r ωs xs
def ConnectednessViaSurjection : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (k : ℕ) (c : Fin k → F) (V : Type)
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V]
    [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), isProfiniteTreeModP p c V o t →
    ∀ (R : ℕ) (r : Fin R → V) ωs xs, Reps c o t r ωs xs →
    ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : F →* E), Continuous π →
      Function.Surjective π → ∀ β : Fin R → E → ZMod p, (∀ ω, IsLocallyConstant (β ω)) →
      (∀ ω z, ∀ d ∈ stabilizer F (r ω), β ω (z * π d) = β ω z) →
      (∀ s z, β (ωs (s, false)) (z * π (xs (s, false))) = β (ωs (s, true)) (z * π (xs (s, true)))) →
      ∀ ω ω' z z', β ω z = β ω' z'
def FixesEdgeAtVertex : Prop := FixesTwoVerticesFixesEdge p → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (k : ℕ) (c : Fin k → F) (V : Type)
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V]
    [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), ProP p F →
    isProfiniteTreeModP p c V o t → ∀ (R : ℕ) (r : Fin R → V) ωs xs, Reps c o t r ωs xs →
    ∀ ω, ∀ d ∈ stabilizer F (r ω), d ∈ Cusp c → ∃ f, ωs f = ω ∧ ∃ v ∈ stabilizer F (r ω),
      d ∈ Cyc (v * ((xs f)⁻¹ * c f.1 * xs f) * v⁻¹)
def VertexGroupRankSum : Prop := ConnectingMapJumps p → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F) (V : Type)
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V]
    [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), ProP p F → SurfSys p ⊤ g a b → isProfiniteTreeModP p c V o t →
    ∀ (R : ℕ) (r : Fin R → V) ωs xs, Reps c o t r ωs xs → (∀ s, c s ≠ 1) → 0 < k →
    ∀ ε : Fin k × Bool → ZMod p, (∀ f, ε f ≠ 0) →
    (∀ ω h, isLocallyConstantHomZMod p (stabilizer F (r ω)) h →
      ∑ f ∈ Finset.univ.filter (fun f => ωs f = ω), ε f * h ((xs f)⁻¹ * c f.1 * xs f) = 0) →
    (∑ ω, Module.finrank (ZMod p) (locallyConstantHomsZMod p (stabilizer F (r ω)))) + 2 = 2 * g + R
def VertexGroupsMarkedByEdges : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F) (V : Type)
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V]
    [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), orthogonalProcyclicHypotheses p g a b c → 0 < k → isProfiniteTreeModP p c V o t →
    isReducedTree c V o t → NoPartIsCoboundary p c o t → ∀ (R : ℕ) (r : Fin R → V) ωs xs, Reps c o t r ωs xs →
    ∃ (gv nv : Fin R → ℕ) (α β : ∀ ω, Fin (gv ω) → stabilizer F (r ω))
      (y : ∀ ω, Fin (nv ω) → stabilizer F (r ω)), (∀ ω, CuspsAreEdgeGroupsAtVertex p c r ωs xs ω (α ω) (β ω) (y ω)) ∧
      (∑ ω, gv ω) + k + 1 = g + R
def NearOneKeepsStabilisers : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F) (V : Type)
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V]
    [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), orthogonalProcyclicHypotheses p g a b c → isProfiniteTreeModP p c V o t →
    isReducedTree c V o t → NoPartIsCoboundary p c o t → ∃ W : Subgroup F, W.Normal ∧ IsOpen (W : Set F) ∧
      ∀ φ : MulAut F, Continuous φ → (∀ s, ConjCyc (c s) (φ (c s))) → (∀ z, z⁻¹ * φ z ∈ W) →
        ∀ v : V, ∃ γ : F, ∀ z, γ * φ z * γ⁻¹ ∈ stabilizer F v ↔ z ∈ stabilizer F v
def ActionExtendsToDoubleNearOne : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D)) (i i' : F →* D) (r : D →* F)
    (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 →
    (n = 1 → ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → (∀ z, l (i' z) = 0) →
        om p A B l l' = ∑ j, (l (i (α j)) * l' (i (β j)) - l (i (β j)) * l' (i (α j)))) →
    ∀ W : Subgroup D, W.Normal → IsOpen (W : Set D) → ∃ H : Subgroup (padicInertiaSubgroup p),
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∃ φ : MulAut D,
        Continuous φ ∧ (∀ z, φ (i z) = i (ρ σ z)) ∧ (∃ s, ∀ z, φ (i' z) = s * i' (ρ σ z) * s⁻¹) ∧
        ∀ z, z⁻¹ * φ z ∈ W
def FamilyHypotheses : Prop := OrthogonalityOneCusp p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D)) (i i' : F →* D) (r : D →* F)
    (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 →
    (n = 1 → ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → (∀ z, l (i' z) = 0) →
        om p A B l l' = ∑ j, (l (i (α j)) * l' (i (β j)) - l (i (β j)) * l' (i (α j)))) →
    ∀ (m : ℕ) (c : Fin m → F) (w : Fin m → ℤ), (∀ j, MaxCyc (c j) ∧ c j ∉ Cusp x ∧ WtC p ρ (c j) (w j)) →
      (∀ j j', j ≠ j' → ¬ ConjCyc (c j) (c j')) → (∀ j j', w j + w j' ≠ 1) →
      orthogonalProcyclicHypotheses p G A B (Fam i i' x c)
def GraphOfGroupsFromNodes : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    ∀ (m : ℕ) (c : Fin m → F) (w : Fin m → ℤ),
      (∀ j, MaxCyc (c j) ∧ c j ∉ Cusp x ∧ WtC p ρ (c j) (w j) ∧ OpenKeepsCyclicClass p ρ (c j)) →
      (∀ j j', j ≠ j' → ¬ ConjCyc (c j) (c j')) → (∀ j j', w j + w j' ≠ 1) →
      ∃ (k r : ℕ) (z : Fin k → F) (D : Fin r → Subgroup F) (o t : Fin k → Fin r) (a a' : Fin k → F)
        (gv nv : Fin r → ℕ) (α' β' : ∀ v, Fin (gv v) → D v) (y : ∀ v, Fin (nv v) → D v),
        GraphOf p x z D o t a a' gv nv α' β' y ∧ Paired z D o t a a' nv y ∧ (∀ s, (∃ b, z s = x b) ∨ ∃ j, z s = c j) ∧
        (∀ j, ∃ s, z s = c j) ∧ ∀ v, OpenKeepsSubgroupUpToConj p ρ (D v) ∧ Per (D v) (y v) (Cusp z)
def MaximalProcyclicMalnormalOfType : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), ProP p F →
    MarkSys p α β x → (∀ d : F, d ≠ 1 → ∃ c, MaxCyc c ∧ d ∈ Cyc c) ∧
      (∀ c s d : F, MaxCyc c → d ≠ 1 → d ∈ Cyc c → s * d * s⁻¹ ∈ Cyc c → s ∈ Cyc c) ∧
      ∀ c : F, ∃ e : Multiplicative ℤ_[p] →* F, Continuous e ∧ e (Multiplicative.ofAdd 1) = c ∧
        e.range = Cyc c ∧ (c ≠ 1 → Function.Injective e)
def ExistsNormalisingSection : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    ∀ D : Subgroup F, IsClosed (D : Set F) → OpenKeepsSubgroupUpToConj p ρ D →
      ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (f : H1 → F) (ρ1 : H1 →* MulAut D),
        IsOpen (H1 : Set (padicInertiaSubgroup p)) ∧ TwistOn p ρ D H1 h f ρ1 ∧ isJointlyContinuousAction p H1 D ρ1
def OpenKeepsVertexCuspClasses : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    ∀ (k : ℕ) (z : Fin k → F) (D : Subgroup F) (g' n' : ℕ) (α' β' : Fin g' → D) (y : Fin n' → D),
      IsClosed (D : Set F) → MarkSys p α' β' y → (∀ s, MaxCyc (z s) ∧ OpenKeepsCyclicClass p ρ (z s)) →
      (∀ e, ∃ s u, Cyc (y e : F) = Cyc (u * z s * u⁻¹)) → Per D y (Cusp z) →
      ∀ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (f : H1 → F) (ρ1 : H1 →* MulAut D),
        IsOpen (H1 : Set (padicInertiaSubgroup p)) → TwistOn p ρ D H1 h f ρ1 → isJointlyContinuousAction p H1 D ρ1 →
        ∀ e, OpenKeepsCyclicClass p ρ1 (y e)
def CyclotomicActionWeightOne₂ : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    ∀ c : F, MaxCyc c → OpenActsByCyclotomicOnClass p ρ c → WtC p ρ c 1
def EdgeGroupsCyclotomicAction : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    ∀ (k r : ℕ) (z : Fin k → F) (D : Fin r → Subgroup F) (o t : Fin k → Fin r) (a a' : Fin k → F)
      (gv nv : Fin r → ℕ) (α' β' : ∀ v, Fin (gv v) → D v) (y : ∀ v, Fin (nv v) → D v),
      GraphOf p x z D o t a a' gv nv α' β' y → (∀ s, MaxCyc (z s) ∧ OpenKeepsCyclicClass p ρ (z s)) →
      (∀ v, OpenKeepsSubgroupUpToConj p ρ (D v) ∧ Per (D v) (y v) (Cusp z)) → ∀ s, OpenActsByCyclotomicOnClass p ρ (z s)
def GaloisActionStep : Prop := FiniteRankClosedSubgroupRetract p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    ∀ (k : ℕ) (z : Fin k → F) (D : Subgroup F) (g' n' : ℕ) (α' β' : Fin g' → D) (y : Fin n' → D),
      IsClosed (D : Set F) → MarkSys p α' β' y → (∀ s, MaxCyc (z s) ∧ OpenActsByCyclotomicOnClass p ρ (z s)) →
      (∀ e, ∃ s u, Cyc (y e : F) = Cyc (u * z s * u⁻¹)) → OpenKeepsSubgroupUpToConj p ρ D → Per D y (Cusp z) →
      GaloisEigenclassElements p ρ ⊆ Cusp z →
      ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (f : H1 → F) (ρ1 : H1 →* MulAut D),
        TwistOn p ρ D H1 h f ρ1 ∧ MarkedGaloisHypotheses p H1 D ρ1 α' β' y ∧ GaloisEigenclassElements p ρ1 ⊆ Cusp y ∧ (OnlyWeightsZeroOne p ρ → OnlyWeightsZeroOne p ρ1)
end
end AbsoluteGrothendieck.ProPTreeDecomposition
