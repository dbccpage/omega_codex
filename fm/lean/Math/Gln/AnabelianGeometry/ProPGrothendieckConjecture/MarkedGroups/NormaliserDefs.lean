import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.EdgeGroupDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.Defs

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
open AbsoluteGrothendieck.LevelTreeComparison (cj)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll Onto NoInclusionsBetweenVertexGroups)
section
variable (p : ℕ) [Fact p.Prime] {Q E F Ω : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] [Field F] [Field Ω] [Algebra F Ω] (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) {k n : ℕ}
def NormaliserIsCurveGroup (D : Subgroup Q) (𝓘 : Set (Set D)) : Prop := ∃ (L : IntermediateField F Ω) (i : D →* Subgroup.normalizer (D.map j : Set E)) (ρ : Subgroup.normalizer (D.map j : Set E) →* (Ω ≃ₐ[L] Ω)),
  FiniteDimensional F L ∧ (∀ d, (i d : E) = j d) ∧ (∀ e y, ρ e y = π e y) ∧ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ 𝓘 i ρ
def PermutesFlagsUpToConj (G : CuspidalGraphOfGroups Q k n) (c : MulAut Q) : Prop := ∀ b, ∃ b' f, Onto c f (G.D (G.vx b)) (G.D (G.vx b')) ∧ Onto c f (Cyc (G.y b)) (Cyc (G.y b'))
def IsProfiniteGraphWithEdge (x : Fin n → Q) (g : ℕ) : Prop := ∃ (k : ℕ) (G : CuspidalGraphOfGroups Q (k + 1) n), HasHyperbolicVertexGroups G x ∧ G.Cnt g ∧ PresAll G ∧ (∀ y ≠ 1, y ∉ Cusp x → Tendsto (fun m : ℕ => y ^ p ^ m) atTop (𝓝 1) →
  ((∃ U : OpenSubgroup E, ∀ e ∈ U, ∃ q, e * j y * e⁻¹ ∈ (Cyc (q * y * q⁻¹)).map j) ↔ ∃ i f, y ∈ cj f (Cyc (G.c i)))) ∧ (∀ (e : E) (c : MulAut Q), (∀ q, j (c q) = e * j q * e⁻¹) → PermutesFlagsUpToConj G c) ∧ ∀ v, NormaliserIsCurveGroup p j π (G.D v) (VertexEdgeMarkGroups G v)
end
def ProfiniteWeightsCurveOrGraph : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K], p ≠ 2 → ForallProfiniteExtension K fun _ Q _ _ _ _ _ _ _ _ _ R j π => ∀ g n (a b : Fin g → Q) (x : Fin n → Q),
  3 ≤ 2 * g + n → ProfiniteSurfaceGroupLocal.PreAll a b x → ActsOnMarksAsRootsOfUnity x j (π ·) → WeightsZeroOneWithOneOccurring p j π R → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ (MarkInertiaGroups x) j π ∨ IsProfiniteGraphWithEdge p j π x g
def ExistsMemberSecondKind : Prop := ∀ q r : ℕ, q.Prime → q ≠ 2 → 2 ≤ r → ¬ ForallHyperbolicProfiniteExtension fun p g n _ w _ c => p = q → g = r → n = 0 → w → c
def LocalGraphExists : Prop := AA fun p _ Q _ _ _ _ _ _ j κ r => ∀ g n (a b : Fin g → Q) (x : Fin n → Q), IsHyperbolicProfinitePresentation a b x → ActsOnMarksAsRootsOfUnity x j (r ·) → HasWeightsZeroOneAlong p (κ ·) r Set.univ → (n = 0 → W1 p κ r Set.univ) → ActsAsOnCurve p κ r Set.univ Set.univ (MarkInertiaGroups x) ∨
  ∃ (k : ℕ) (G : CuspidalGraphOfGroups Q (k + 1) n), HasHyperbolicVertexGroups G x ∧ G.Cnt g ∧ PresAll G ∧ (∀ N C, IsOpenCharacteristicSubgroup N → ((Mx p N C ∧ (∀ i f, C ≠ CyclicTraceOnLevel p N f (x i)) ∧ ClassFixedByOpenPart κ Set.univ N C) ↔ ∃ i f, C = CyclicTraceOnLevel p N f (G.c i))) ∧
    ∀ v, ∃ k : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k ∧ SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p Set.univ (VertexEdgeMarkGroups G v) fun (σ : Qb p ≃ₐ[k] Qb p) c => ∃ e, ⇑σ = r e ∧ ∀ d, (c d).1 = κ e d
def TracePreservingMapsActOnGraph : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] g n k (a b : Fin g → Q) (x : Fin n → Q) (G : CuspidalGraphOfGroups Q (k + 1) n),
  p ≠ 2 → IsHyperbolicProfinitePresentation a b x → HasHyperbolicVertexGroups G x → G.Cnt g → PresAll G → NoInclusionsBetweenVertexGroups G.D ∧ (∀ v, ∃ b, G.vx b = v) ∧ ∀ H : Subgroup (MulAut Q), (∀ φ ∈ H, Continuous φ ∧ (∀ c, ∃ f, φ (x c) ∈ cj f (Cyc (x c))) ∧
    ∀ N i, IsOpenCharacteristicSubgroup N → ∃ l f, (CyclicTraceOnLevel p N 1 (G.c i)).map φ.toMonoidHom = CyclicTraceOnLevel p N f (G.c l)) → ∀ φ ∈ H, PermutesFlagsUpToConj G φ
def VerticesAreCurves₂ : Prop := ForallUnramifiedExtension fun p _ _ _ W Q _ _ _ _ _ _ j π κ r => ∀ n k (G : CuspidalGraphOfGroups Q k n) x v (k₀ : IntermediateField ℚ_[p] (Qb p)), IsClosed (G.D v : Set Q) → NoInclusionsBetweenVertexGroups G.D → (∃ b, G.vx b = v) → (∀ e, PermutesFlagsUpToConj G (κ e)) →
  FiniteDimensional ℚ_[p] k₀ → (SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p Set.univ (VertexEdgeMarkGroups G v) fun (σ : Qb p ≃ₐ[k₀] Qb p) c => ∃ e ∈ DecompositionPreimage W π x, ⇑σ = r e ∧ ∀ d, (c d).1 = κ e d) → NormaliserIsCurveGroup p j π (G.D v) (VertexEdgeMarkGroups G v)
def ProfiniteNormalFormSameField : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K], p ≠ 2 → ForallProfiniteExtension K fun _ Q E _ _ _ _ _ _ _ _ R j π => ∃ (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) (W : HigherBaseExtension Z)
  (π' : E →* (W.Ω ≃ₐ[W.F] W.Ω)) (κ : E →* MulAut Q) (ρ : _), IsUnramifiedOverBaseCovering W π' ρ j κ ∧ (WeightsZeroOneWithOneOccurring p j π R → ∃ x, HasWeightsZeroOneAlong p (κ ·) (ρ ∘ π') (DecompositionPreimage W π' x) ∧ W1 p κ (ρ ∘ π') (DecompositionPreimage W π' x)) ∧
    (∀ n (x : Fin n → Q), ActsOnMarksAsRootsOfUnity x j (π ·) → ActsOnMarksAsRootsOfUnity x j fun e => ρ (π' e)) ∧ ∀ D 𝓘, NormaliserIsCurveGroup p j π' D 𝓘 → NormaliserIsCurveGroup p j π D 𝓘
def NormaliserImplications : Prop := (LocalGraphExists → CurveOrEdgesDichotomy) ∧ (ProfiniteNormalFormSameField → SL → LocalGraphExists → TracePreservingMapsActOnGraph → VerticesAreCurves₂ → ProPElementInTraceAtAllLevels → ProfiniteCurveActionConsequence → ProfiniteGroupCurveLaw → ProfiniteWeightsCurveOrGraph) ∧ (ProfiniteGroupCurveLaw → ExistsMemberSecondKind)
end ProPGrothendieck.MarkedSurfaceGroups
