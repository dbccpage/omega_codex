import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ClassPreservationStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement


namespace AbsoluteGrothendieck.ProPTreeDecomposition
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX MulAction

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def VertexGroupsMarkedByEdgesAtEveryPrime : Prop := 2 ≤ p → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F) (V : Type)
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V]
    [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), orthogonalProcyclicHypotheses p g a b c → 0 < k → isProfiniteTreeModP p c V o t →
    isReducedTree c V o t → NoPartIsCoboundary p c o t → ∀ (R : ℕ) (r : Fin R → V) ωs xs, Reps c o t r ωs xs →
    ∃ (gv nv : Fin R → ℕ) (α β : ∀ ω, Fin (gv ω) → stabilizer F (r ω))
      (y : ∀ ω, Fin (nv ω) → stabilizer F (r ω)), (∀ ω, CuspsAreEdgeGroupsAtVertex p c r ωs xs ω (α ω) (β ω) (y ω)) ∧
      (∑ ω, gv ω) + k + 1 = g + R

def ActionExtendsToDoubleNearOneAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D)) (i i' : F →* D) (r : D →* F)
    (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 →
    (n = 1 → ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → (∀ z, l (i' z) = 0) →
        om p A B l l' = ∑ j, (l (i (α j)) * l' (i (β j)) - l (i (β j)) * l' (i (α j)))) →
    ∀ W : Subgroup D, W.Normal → IsOpen (W : Set D) → ∃ H : Subgroup (padicInertiaSubgroup p),
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∃ φ : MulAut D,
        Continuous φ ∧ (∀ z, φ (i z) = i (ρ σ z)) ∧ (∃ s, ∀ z, φ (i' z) = s * i' (ρ σ z) * s⁻¹) ∧
        ∀ z, z⁻¹ * φ z ∈ W

def FamilyHypothesesAtEveryPrime : Prop := OrthogonalityOneCusp p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D)) (i i' : F →* D) (r : D →* F)
    (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 →
    (n = 1 → ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → (∀ z, l (i' z) = 0) →
        om p A B l l' = ∑ j, (l (i (α j)) * l' (i (β j)) - l (i (β j)) * l' (i (α j)))) →
    ∀ (m : ℕ) (c : Fin m → F) (w : Fin m → ℤ), (∀ j, MaxCyc (c j) ∧ c j ∉ Cusp x ∧ WtC p ρ (c j) (w j)) →
      (∀ j j', j ≠ j' → ¬ ConjCyc (c j) (c j')) → (∀ j j', w j + w j' ≠ 1) →
      orthogonalProcyclicHypotheses p G A B (Fam i i' x c)

def GraphOfGroupsFromNodesAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    ∀ (m : ℕ) (c : Fin m → F) (w : Fin m → ℤ),
      (∀ j, MaxCyc (c j) ∧ c j ∉ Cusp x ∧ WtC p ρ (c j) (w j) ∧ OpenKeepsCyclicClass p ρ (c j)) →
      (∀ j j', j ≠ j' → ¬ ConjCyc (c j) (c j')) → (∀ j j', w j + w j' ≠ 1) →
      ∃ (k r : ℕ) (z : Fin k → F) (D : Fin r → Subgroup F) (o t : Fin k → Fin r) (a a' : Fin k → F)
        (gv nv : Fin r → ℕ) (α' β' : ∀ v, Fin (gv v) → D v) (y : ∀ v, Fin (nv v) → D v),
        GraphOf p x z D o t a a' gv nv α' β' y ∧ Paired z D o t a a' nv y ∧ (∀ s, (∃ b, z s = x b) ∨ ∃ j, z s = c j) ∧
        (∀ j, ∃ s, z s = c j) ∧ ∀ v, OpenKeepsSubgroupUpToConj p ρ (D v) ∧ Per (D v) (y v) (Cusp z)

def ExistsNormalisingSectionAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    ∀ D : Subgroup F, IsClosed (D : Set F) → OpenKeepsSubgroupUpToConj p ρ D →
      ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (f : H1 → F) (ρ1 : H1 →* MulAut D),
        IsOpen (H1 : Set (padicInertiaSubgroup p)) ∧ TwistOn p ρ D H1 h f ρ1 ∧ isJointlyContinuousAction p H1 D ρ1

def OpenKeepsVertexCuspClassesAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    ∀ (k : ℕ) (z : Fin k → F) (D : Subgroup F) (g' n' : ℕ) (α' β' : Fin g' → D) (y : Fin n' → D),
      IsClosed (D : Set F) → MarkSys p α' β' y → (∀ s, MaxCyc (z s) ∧ OpenKeepsCyclicClass p ρ (z s)) →
      (∀ e, ∃ s u, Cyc (y e : F) = Cyc (u * z s * u⁻¹)) → Per D y (Cusp z) →
      ∀ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (f : H1 → F) (ρ1 : H1 →* MulAut D),
        IsOpen (H1 : Set (padicInertiaSubgroup p)) → TwistOn p ρ D H1 h f ρ1 → isJointlyContinuousAction p H1 D ρ1 →
        ∀ e, OpenKeepsCyclicClass p ρ1 (y e)

def CyclotomicActionWeightOne₂AtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    ∀ c : F, MaxCyc c → OpenActsByCyclotomicOnClass p ρ c → WtC p ρ c 1

def EdgeGroupsCyclotomicActionAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    ∀ (k r : ℕ) (z : Fin k → F) (D : Fin r → Subgroup F) (o t : Fin k → Fin r) (a a' : Fin k → F)
      (gv nv : Fin r → ℕ) (α' β' : ∀ v, Fin (gv v) → D v) (y : ∀ v, Fin (nv v) → D v),
      GraphOf p x z D o t a a' gv nv α' β' y → (∀ s, MaxCyc (z s) ∧ OpenKeepsCyclicClass p ρ (z s)) →
      (∀ v, OpenKeepsSubgroupUpToConj p ρ (D v) ∧ Per (D v) (y v) (Cusp z)) → ∀ s, OpenActsByCyclotomicOnClass p ρ (z s)

def GaloisActionStepAtEveryPrime : Prop := FiniteRankClosedSubgroupRetract p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    ∀ (k : ℕ) (z : Fin k → F) (D : Subgroup F) (g' n' : ℕ) (α' β' : Fin g' → D) (y : Fin n' → D),
      IsClosed (D : Set F) → MarkSys p α' β' y → (∀ s, MaxCyc (z s) ∧ OpenActsByCyclotomicOnClass p ρ (z s)) →
      (∀ e, ∃ s u, Cyc (y e : F) = Cyc (u * z s * u⁻¹)) → OpenKeepsSubgroupUpToConj p ρ D → Per D y (Cusp z) →
      GaloisEigenclassElements p ρ ⊆ Cusp z →
      ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (f : H1 → F) (ρ1 : H1 →* MulAut D),
        TwistOn p ρ D H1 h f ρ1 ∧ MarkedGaloisHypothesesAtEveryPrime p H1 D ρ1 α' β' y ∧ GaloisEigenclassElements p ρ1 ⊆ Cusp y ∧ (OnlyWeightsZeroOne p ρ → OnlyWeightsZeroOne p ρ1)

end

end AbsoluteGrothendieck.ProPTreeDecomposition
