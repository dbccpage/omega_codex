import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.InfiniteImage

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Kronecker Topology
def IsClosedSubnormal {E : Type} [Group E] [TopologicalSpace E] (N : Subgroup E) : Prop := ∃ (s : ℕ) (c : ℕ → Subgroup E), c 0 = N ∧ c s = ⊤ ∧ ∀ i, IsClosed (c i : Set E) ∧ c i ≤ c (i + 1) ∧ ∀ g ∈ c (i + 1), ∀ n ∈ c i, g * n * g⁻¹ ∈ c i
def HasMaximalConjugationSpan {K : Type} [Field K] {r : ℕ} (S : Set (Matrix (Fin r) (Fin r) K)) : Prop := (r ^ 2 - 1) ^ 2 + 1 ≤ Module.finrank K (Submodule.span K ((fun a => a ⊗ₖ a.adjugateᵀ) '' S))
def ForAllMatrixRepresentations (T : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (E : Type) [Group E] [TopologicalSpace E], (E →* Matrix (Fin r) (Fin r) ℂ_[p]) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] (ρ : E →* Matrix (Fin r) (Fin r) ℂ_[p]),
    2 ≤ r → Continuous ρ → (∀ g, Tendsto (fun k => ρ g ^ p ^ k) atTop (𝓝 1)) → T p r E ρ
def PowersReducibleOfScalarOpenSubgroup : Prop := ForAllMatrixRepresentations fun p _ r E _ _ ρ => ∀ (W : OpenSubgroup E) k, r ≤ p ^ k → (∀ g ∈ W, ∃ c : ℂ_[p], ρ g = c • 1) → Submodule.span ℂ_[p] (ρ '' Subgroup.closure (Set.range fun g : E => g ^ p ^ k)) ≠ ⊤
def NormalSubgroupsOfBigGroup : Prop := ForAllMatrixRepresentations fun p _ _ E _ _ ρ => HasMaximalConjugationSpan (Set.range ρ) → ∀ N : Subgroup E, N.Normal → IsClosed (N : Set E) → (∀ W : OpenSubgroup E, HasMaximalConjugationSpan (ρ '' (N ⊓ W.toSubgroup : Subgroup E))) ∨ ∀ g ∈ N, ∃ c : ℂ_[p], ρ g = c • 1
def IntertwinersOfPerfectCore : Prop := ForAllMatrixRepresentations fun p _ r E _ _ ρ => ∀ a (ρ' : E →* Matrix (Fin a) (Fin a) ℂ_[p]) (N : Subgroup E) (T : Matrix (Fin a) (Fin r) ℂ_[p]), Continuous ρ' → IsClosedSubnormal N → HasMaximalConjugationSpan (ρ '' N) → (∀ n ∈ N, ∃ c : ℂ_[p], ρ' n * T = c • T * ρ n) →
  ∃ (Y : Submodule ℂ_[p] _) (W : OpenSubgroup E), T ∈ Y ∧ ∀ B ∈ Y, (B = 0 ∨ B.mulVec.Injective) ∧ (∀ g ∈ W, ρ' g * B * ρ g⁻¹ ∈ Y) ∧
    ∀ σ : padicAbsGaloisGroup p, (∀ g, (ρ g).map (σ • ·) = ρ g ∧ (ρ' g).map (σ • ·) = ρ' g) → B.map (σ • ·) ∈ Y
def B2 : Prop := ∀ (K G : Type) [Field K] [CharZero K] [Group G] (r m : ℕ) (ρ : G →* Matrix (Fin r) (Fin r) K) (L : Submodule K (Matrix (Fin r) (Fin r) K)), (∀ a ∈ L, (∀ b ∈ L, a * b - b * a ∈ L) ∧
  (∀ g, ρ g * a * ρ g⁻¹ ∈ L) ∧ ∀ i j, i ≠ j → Matrix.single i j (a i j) ∈ L) → (∀ (f : G →* Equiv.Perm (Fin r)) g, f g ^ m = 1) →
  Submodule.span K (ρ '' Subgroup.closure (Set.range fun g : G => g ^ m)) = ⊤ → (∀ a ∈ L, ∃ c : K, a = c • 1) ∨ ∀ a, a.trace = 0 → a ∈ L
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] (O : Subgroup Q) {h r : ℕ} (x : Ix h → Q) (i : Ix h) (e : Fin r → Ix h)
def HasBigImageAt (N : Set (MulAut Q)) (ζ : CharacterSpace₂ p O) : Prop := ζ.1 (x i) ≠ 1 ∧ HasMaximalConjugationSpan ((my O x i e · ζ.1) '' {n ∈ N | IsTrivialOnHoms p O n})
def Cu.GaloisInducedAutomorphisms (A : Cu X Q) (S : Set X.Ω) : Set (MulAut Q) := {κ | ∃ s ∈ X.PointwiseFixingSubgroup S, A.IsCompatibleAutomorphismPair s κ}
def IsContinuousPairAction (A₀ : Cu X P) (A : Cu X Q) {E : Type} [Group E] [TopologicalSpace E] (μ : E →* MulAut P) (κ : E →* MulAut Q) : Prop := (Continuous fun z : E × P => μ z.1 z.2) ∧ (Continuous fun z : E × Q => κ z.1 z.2) ∧
  (∀ g, ActsTriviallyOnFrattiniQuotient p ⊤ (κ g)) ∧ ∀ W : OpenSubgroup E, HoldsNearIdentity₃ X fun s => ∃ g ∈ W, A₀.IsCompatibleAutomorphismPair s (μ g) ∧ A.IsCompatibleAutomorphismPair s (κ g)
def NearlyCommutesWith {E : Type} [Group E] [TopologicalSpace E] (μ : E →* MulAut P) (κ : E →* MulAut Q) (φ : P →* Q) (N : Subgroup E) : Prop :=
  ∀ U : OpenSubgroup Q, ∃ W : OpenSubgroup E, ∀ n ∈ N, n ∈ W → ∃ q ∈ U, ∀ u, φ (μ n u) = q * κ n (φ u) * q⁻¹
end
def BigImageGeneric : Prop := AZ' fun p _ Y O h x => ∀ r i (e : Fin r → Ix h) (N : Set (MulAut Y.Q)) ψ, HasBigImageAt (p := p) O x i e N ψ → HoldsOffThinTorsionSet (HasBigImageAt (p := p) O x i e N)
def B1 : Prop := AT' fun p _ X _ A O _ _ => ¬ A.Bad O → ∀ S : Set X.Ω, S.Finite → ∀ k, ∃ κ ∈ A.GaloisInducedAutomorphisms S, IsTrivialOnHoms p O κ ∧ (CurveLayerCondition A O → ¬ ActsByScalars p O (κ ^ p ^ k))
def BigImageOnGoodLayers : Prop := AT' fun p _ X _ A O h x => CurveLayerCondition A O → ¬ A.Bad O → ∀ r i (e : Fin r → Ix h) (S : Set X.Ω), EnumeratesComplementOfPair₂ i e → S.Finite → HoldsOffThinTorsionSet (HasBigImageAt (p := p) O x i e (A.GaloisInducedAutomorphisms S))
def ForAllPairActions (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (Y : ClosedProPSurfaceGroup p) (_ : Cu X Y.Q) (_ : Subgroup Y.Q) (h : ℕ) (_ : Ix h → Y.Q) (P E : Type) [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E],
    Cu X P → (E →* MulAut P) → (E →* MulAut Y.Q) → Subgroup E → Prop) : Prop := AT' fun p _ X Y A O h x => ∀ (P E : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] A₀ μ κ N, A₀.IsProPGroupOfCurve₂ → IsContinuousPairAction A₀ A μ κ → IsClosedSubnormal N → T p X Y A O h x P E A₀ μ κ N
def BigImageClosedSubgroup : Prop := ForAllPairActions fun p _ _ _ _ O h x _ E _ _ _ _ _ _ κ N => ∀ r i (e : Fin r → Ix h) (M : Subgroup E), EnumeratesComplementOfPair₂ i e → IsClosed (M : Set E) → M ≤ N → (∀ g ∈ N, ∀ n ∈ M, g * n * g⁻¹ ∈ M) →
  HoldsOffThinTorsionSet (HasBigImageAt (p := p) O x i e (κ '' N)) → HoldsOffThinTorsionSet (HasBigImageAt (p := p) O x i e (κ '' M)) ∨ ∀ n ∈ M, IsTrivialOnHoms p O (κ n) → ActsByScalars p O (κ n)
def M6 : Prop := ForAllPairActions fun p _ _ _ A O h x P _ _ _ _ _ A₀ μ κ N => ∀ A₁ (φ : P →* _) r i (e : Fin r → Ix h) (ζ : CharacterSpace₂ p O), Continuous φ → A₁.IsComposedWith A₀ φ → NearlyCommutesWith μ κ φ N → EnumeratesComplementOfPair₂ i e → Tr ζ → HasBigImageAt O x i e (κ '' N) ζ →
  (∃ c u, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c ∧ φ u ∈ O ∧ ζ.1 (φ u) = 1 ∧ c (φ u) ≠ 0) → A.HaveEqualCocycleKernels O A₁ ζ.1
def SubnormalChainPairActionStatement : Prop := ForAllPairActions fun p _ _ Y A O h x _ _ _ _ _ _ _ _ κ N => ∀ (n : MulAut Y.Q) A₁ r i (e : Fin r → Ix h) (ζ : CharacterSpace₂ p O), Continuous n → A₁.IsComposedWith A n → EnumeratesComplementOfPair₂ i e → Tr ζ → HasBigImageAt O x i e (κ '' N) ζ →
  (∀ g ∈ N, IsTrivialOnHoms p O (κ g) → ActsByScalars p O (n * κ g * n⁻¹ * (κ g)⁻¹)) → A.HaveEqualCocycleKernels O A₁ ζ.1
def S0c : Prop := ForAllPairActions fun _ _ X Y A _ _ _ P _ _ _ _ _ A₀ μ κ N => ∀ (A₁ : Cu X Y.Q) (φ : P →* _), Continuous φ → A₁.IsComposedWith A₀ φ → A₁.CurveMapAuxCondition → NearlyCommutesWith μ κ φ N → MulAut.conj.range.relIndex (N.map κ) = 0 → ∃ θ, A₁.Im A θ
def SubnormalChainImplications : Prop := (PowersReducibleOfScalarOpenSubgroup → NormalSubgroupsOfBigGroup) ∧ (NormalSubgroupsOfBigGroup → IntertwinersOfPerfectCore) ∧ (PowersReducibleOfScalarOpenSubgroup → B1 → B2 → BigImageGeneric → BigImageOnGoodLayers) ∧ (NormalSubgroupsOfBigGroup → BigImageGeneric → BigImageClosedSubgroup) ∧ (NormalSubgroupsOfBigGroup → IntertwinersOfPerfectCore → M6 ∧ SubnormalChainPairActionStatement) ∧ (BigImageOnGoodLayers → BigImageClosedSubgroup → M6 → SubnormalChainPairActionStatement → S0c)
end ProPGrothendieck.HyperbolicCurves
