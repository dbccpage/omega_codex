import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedProPGroupDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.EdgeGroups

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Cusp)
section
variable (p : ℕ) [Fact p.Prime] {Q E F Ω : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] [Field F] [Field Ω] [Algebra F Ω] (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) {n : ℕ}
def VertexEdgeMarkGroups {k : ℕ} (G : CuspidalGraphOfGroups Q k n) (v : Fin (G.r + 1)) : Set (Set (G.D v)) := insert {1} {H | ∃ b, G.vx b = v ∧ ∃ d ∈ G.D v, H = Subtype.val ⁻¹' Cyc (d * G.y b * d⁻¹)}
def IsMarkedGraphWithCyclicEdges (x : Fin n → Q) (g : ℕ) : Prop := ∃ (k : ℕ) (G : CuspidalGraphOfGroups Q k n), G.Good p x g ∧
  (∀ z, MaxCyc z → z ∉ Cusp x → ((∃ U : OpenSubgroup E, ∀ e ∈ U, ∃ q, e * j z * e⁻¹ ∈ (Cyc (q * z * q⁻¹)).map j) ↔ ∃ i, ConjCyc (G.c i) z)) ∧
  (∀ (e : E) (c : Q ≃* Q), (∀ q, j (c q) = e * j q * e⁻¹) → ∃ (u : ℤ_[p]ˣ) (I : _), G.NatBy p G c u I) ∧ ∀ v, SurfaceActionLimitTower.IsHyperbolicVertexNormaliser p j π (G.D v) (VertexEdgeMarkGroups G v)
end
def ForallMarkedProPEdgeExtension (T : ℕ → ℕ → ℕ → Cardinal → (_ _ _ : Prop) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K], p ≠ 2 →
  ForallProfiniteExtension K fun _ Q _ _ _ F _ _ _ _ _ R j π => ∀ g n (a b : Fin g → Q) (x : Fin n → Q), n = 0 ∧ IsProPSurfaceGroup p a b ∨ MarkSys p a b x → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
    (∀ e c, ∃ q, e * j (x c) * e⁻¹ ∈ (Cyc (q * x c * q⁻¹)).map j) → T p g n (Algebra.trdeg K F) (WeightsZeroOneWithOneOccurring p j π R) (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π) (IsMarkedGraphWithCyclicEdges p j π x g)
def ST : Prop := ForallMarkedProPEdgeExtension fun _ _ n _ w c s => w → n = 0 ∧ c ∨ s
def SR : Prop := ForallUnramifiedExtension fun p _ _ _ W Q E _ _ _ _ _ _ π κ r => ∀ g n (a b : Fin g → Q) (y : Fin n → Q), IsHyperbolicProPPresentation p a b y → (∀ e c, ∃ q, κ e (y c) ∈ Cyc (q * y c * q⁻¹)) → (∃ x, HasWeightsZeroOneAlong p (κ ·) r (DecompositionPreimage W π x) ∧ W1 p κ r (DecompositionPreimage W π x)) →
  ∃ (x : _) (U : OpenSubgroup (padicAbsGaloisGroup p)) (A : Subgroup E), A = DecompositionPreimage W π x ∩ r ⁻¹' U ∧ HasWeightsZeroOneAlong p (κ ·) r A ∧ MarksRaisedToCyclotomicPower p (κ.comp A.subtype) (r ·) y ∧ (n = 0 → ∀ e ∈ A, NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp a) (tp b) (κ e) (padicCyclotomicChar (r e) : ℤ_[p]ˣ)) ∧
    ∀ z, MaxCyc z → HasFiniteOrbitUnder κ A z → HasFiniteOrbitUnder κ Set.univ z
def LocalMarkedGraph : Prop := AA fun p _ Q _ _ _ _ _ _ _ κ r => ∀ g n (a b : Fin g → Q) (y : Fin n → Q), IsHyperbolicProPPresentation p a b y → HasWeightsZeroOneAlong p (κ ·) r Set.univ → MarksRaisedToCyclotomicPower p κ r y →
  (n = 0 → (∀ e, NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp a) (tp b) (κ e) (padicCyclotomicChar (r e) : ℤ_[p]ˣ)) ∧ ∃ z, MaxCyc z ∧ HasFiniteOrbitUnder κ Set.univ z) → ∃ (k : ℕ) (G : CuspidalGraphOfGroups Q k n), G.Good p y g ∧
    (∀ z, MaxCyc z → z ∉ Cusp y → (HasFiniteOrbitUnder κ Set.univ z ↔ ∃ i, ConjCyc (G.c i) z)) ∧ ∀ v, ∃ k : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k ∧
      SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} (VertexEdgeMarkGroups G v) fun (σ : Qb p ≃ₐ[k] Qb p) c => ∃ e, ⇑σ = r e ∧ ∀ d, (c d).1 = κ e d
def EdgePreservingMapsActOnGraph : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] g n k (a b : Fin g → Q) (y : Fin n → Q) (G : CuspidalGraphOfGroups Q k n),
  p ≠ 2 → IsHyperbolicProPPresentation p a b y → G.Good p y g → G.Rig ∧ ∀ φ : MulAut Q, Continuous φ → (∀ c, ConjCyc (y c) (φ (y c))) → (∀ i, (∃ l, ConjCyc (G.c l) (φ (G.c i))) ∧ ∃ l, ConjCyc (G.c l) (φ⁻¹ (G.c i))) →
    ∃ (u : ℤ_[p]ˣ) (I : _), G.NatBy p G φ u I
def VerticesAreCurves : Prop := ForallUnramifiedExtension fun p _ _ _ W Q _ _ _ _ _ _ j π κ r => ∀ g n k (y : Fin n → Q) (G : CuspidalGraphOfGroups Q k n) x (U : OpenSubgroup (padicAbsGaloisGroup p)) v (k₀ : IntermediateField ℚ_[p] (Qb p)), G.Good p y g → G.Rig →
  (∀ e, ∃ (u : ℤ_[p]ˣ) (I : _), G.NatBy p G (κ e) u I) → FiniteDimensional ℚ_[p] k₀ → (SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} (VertexEdgeMarkGroups G v) fun (σ : Qb p ≃ₐ[k₀] Qb p) c => ∃ e ∈ DecompositionPreimage W π x ∩ r ⁻¹' U, ⇑σ = r e ∧ ∀ d, (c d).1 = κ e d) →
    SurfaceActionLimitTower.IsHyperbolicVertexNormaliser p j π (G.D v) (VertexEdgeMarkGroups G v)
def GraphNormalFormSameField : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K], p ≠ 2 → ForallProfiniteExtension K fun _ Q E _ _ _ _ _ _ _ _ R j π => ∃ (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) (W : HigherBaseExtension Z)
  (π' : E →* (W.Ω ≃ₐ[W.F] W.Ω)) (κ : E →* MulAut Q) (ρ : _), IsUnramifiedOverBaseCovering W π' ρ j κ ∧ (WeightsZeroOneWithOneOccurring p j π R → ∃ x, HasWeightsZeroOneAlong p (κ ·) (ρ ∘ π') (DecompositionPreimage W π' x) ∧ W1 p κ (ρ ∘ π') (DecompositionPreimage W π' x)) ∧ ∀ D 𝓘, SurfaceActionLimitTower.IsHyperbolicVertexNormaliser p j π' D 𝓘 → SurfaceActionLimitTower.IsHyperbolicVertexNormaliser p j π D 𝓘
def ExistsMemberWithEdge : Prop := ∀ q r : ℕ, q.Prime → q ≠ 2 → 2 ≤ r → ¬ ForallMarkedProPEdgeExtension fun p g n _ w c _ => p = q → g = r → n = 0 → w → c
def OfS : Prop := (ExponentCyclotomicOnInertia → WeightsOfDoubleAnyExponent → H1 → S0 → SR) ∧ (GraphNormalFormSameField → SR → LocalMarkedGraph → EdgePreservingMapsActOnGraph → VerticesAreCurves → ClosedProPCriterion → ST)
end ProPGrothendieck.MarkedSurfaceGroups
