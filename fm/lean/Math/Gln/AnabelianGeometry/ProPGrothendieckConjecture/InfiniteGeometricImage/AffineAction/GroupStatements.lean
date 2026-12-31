import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.SaturatedLogarithmStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalLineStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.Inertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LengthBoundStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Semisimplicity.CurveLayersStatements

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Multiplicative PowerSeries Matrix ProPGrothendieck.SO.F ProPGrothendieck.SO.P ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime]
def rt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ_[p]) : Multiset ℂ_[p] := (lm p (bc M)).charpoly.roots
def T1 (φ : ℂ_[p] →+ ℝ) (z : ℂ_[p]) : Prop := z ≠ 0 ∧ (φ z = 0 ∨ φ z = 1)
variable (p) in
def PositiveAndGeneralWeights {E : Type} [Group E] [TopologicalSpace E] (M : ∀ n, (E →* Matrix (Fin n) (Fin n) ℚ_[p]) → Prop) : Prop := (∃ (s : E) (φ : ℂ_[p] →+ ℝ), ∀ n μ, M n μ → ∀ z ∈ rt (μ s), 1 ≤ φ z) ∧
  ∀ (n : ℕ → ℕ) (μ : ∀ i, E →* Matrix (Fin (n i)) (Fin (n i)) ℚ_[p]) (P : OpenSubgroup E) (u : E →* ℤ_[p]ˣ) e, (∀ i, M _ (μ i) ∧ ∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆, IsNilpotent (μ i e - 1)) → n 0 ≠ 0 → Continuous u → ¬ IsOfFinOrder (u e) →
    ∃ (s : E) (φ : _), ¬ IsOfFinOrder (u s) ∧ (∀ i, ∀ z ∈ rt (μ i s), T1 φ z) ∧ ∃ z ∈ rt (μ 0 s), φ z = 1
variable {Y : ClosedProPSurfaceGroup p}
def IsClosedNormalCharacterKernelData {Z : SurfaceActionWeightCriterion.Ac Y} (D : Subgroup Z.E) (u : Z.E →* ℤ_[p]ˣ) : Prop := IsClosed (D : Set Z.E) ∧ D.Normal ∧ Z.j.range ≤ D ∧ D ≤ u.ker ∧ Continuous u ∧ (∀ e, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) ∧ HasMultiplier₂ (Z.κ e) (u e)) ∧ PositiveAndGeneralWeights p fun _ => S.IsOuterHomologyQuotient D
variable (G : Subgroup (MulAut Y.Q)) (s : MulAut Y.Q) (U : Subgroup Y.Q)
def GeneratorWeightsBelowDegree (c : ℕ) (T : ℂ_[p] → Prop) : Prop := ∃ L : List ℂ_[p], (∀ κ ∈ L, T κ) ∧ ∀ k ∈ G, ∃ (a : G × G →₀ ℂ_[p]) (b : U →₀ ℂ_[p]), ∀ f : Y.Q → ℂ_[p], Continuous f → (∀ y ∉ U, f y = 0) → (∀ l : List Y.Q, l.length = c → (∀ y ∈ l, y ∈ U) → SurfaceGroupOuterActions.IteratedDifference₂ l f = 0) →
  L.foldr (fun κ A => br A (lg s) - κ • A) (lg k) f = (a.sum fun z c => c • br (lg z.1.1) (lg z.2.1) f) + b.sum fun q c => c • lg (MulAut.conj q.1) f
def IsAdjointEigenvalue (κ : ℂ_[p]) : Prop := ∃ N ∈ uu U G, ¬ EqOnHomology U N 0 ∧ ∀ l, IsZeroExtendedHom U l → lg s (N l) + κ • N l = N (lg s l)
def IsLastStepWeight (β : ℂ_[p]) : Prop := ∃ l, IsZeroExtendedHom U l ∧ HasGeneralizedWeight s β l ∧ (∃ t ∈ G, lg t l ≠ 0) ∧ ∀ t ∈ G, ∀ t' ∈ G, lg t' (lg t l) = 0
def WordsVanishOnRootDuals (k : ℕ) : Prop := ∀ (w : List G) (l : Y.Q → ℂ_[p]) y y', w.length = k → IsRootDifference G U y → IsRootDifference G U y' → IsPairingWith U y l → w.foldr (lg ·.1) l y' = 0
def ExistsLayerSubgroupInner : Prop := ∃ U, IsOpenCharacteristicSubgroup U ∧ HomologyTrivialStabilizer p G U ≤ U.map MulAut.conj
def HasConstantMoments (e : ℂ_[p]) : Prop := ∀ j, ∀ t ∈ FiniteOrderCharacters₂ p U, tj (.single s 1) e j t = tj (.single s 1) e j (1 : U →* _)
def Tq (t : MulAut Y.Q) (α β : ℂ_[p]) (x : Y.Q → ℂ_[p]) (a : Y.Q → Polynomial ℂ_[p]) : Prop := IsWeightPlane (.single s 1) (.single t 1) α β U x a ∧ (∃ N, IsUnipotentLogarithm U t N) ∧ (∀ y n, x y ∈ (algebraMap ℚ_[p] _).range ∧ (a y).coeff n ∈ (algebraMap ℚ_[p] _).range) ∧
  ∃ (τ : Multiplicative ℤ_[p] →* G) (K : Subgroup G) (B : Subgroup Y.Q) (n : ℕ) (q : ℤ_[p]ˣ) (K' : _), K' = K.map G.subtype ∧ τ (ofAdd 1) = t ∧ (Continuous fun z : _ × Y.Q => (τ z.1).1 z.2) ∧ (∀ y, y ∈ B ↔ y ∈ U ∧ x y = 0 ∧ a y = 0) ∧ n ≠ 0 ∧
    lm p (zC p q) = n * (β - α) ∧ s ^ n * t * (s ^ n)⁻¹ * (τ (ofAdd q.1)).1⁻¹ ∈ K' ∧ B.map MulAut.conj ≤ K' ∧ .closure {s ^ n, t} ≤ Subgroup.normalizer (K' : Set _) ∧ (∀ k ∈ K', SO.U.Kb U k B) ∧ ∀ ψ : U →* ℂ_[p], Continuous ψ → B.subgroupOf U ≤ ψ.ker → IsUnipotentOnCocycles K' ψ
end
def ForallGroupMultiplierLayer (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p), Subgroup (MulAut Y.Q) → MulAut Y.Q → ℤ_[p]ˣ → ℂ_[p] → Subgroup Y.Q → Prop) : Prop := ForallSurfaceGroups fun p _ Y => ∀ (G : Subgroup (MulAut Y.Q)) s q U, IsInfiniteNodeFree G → LongLogWordsVanish (Y := Y) G → (∀ k ∈ G, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k ∧ HasMultiplier₂ k 1) → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s → HasMultiplier₂ s q →
  s ∈ Subgroup.normalizer (G : Set _) → PowerKeptOnFlags G s → IsOpenCharacteristicSubgroup U → T p Y G s q (lm p (zC p q)) U
def InnerOrConstantMoments : Prop := ForallGroupMultiplierLayer fun _ _ _ G s _ e U => ExistsLayerSubgroupInner G ∨ HasConstantMoments s U e
def InnerLayerFiniteOrderMultiplier : Prop := ForallGroupMultiplierLayer fun _ _ _ G _ q _ _ => ExistsLayerSubgroupInner G → IsOfFinOrder q
def LastStepWeightOnRay : Prop := ForallGroupMultiplierLayer fun _ _ _ G s _ _ U => ∀ T β, GeneratorWeightsBelowDegree G s U 2 T → IsLastStepWeight G s U β → ∃ κ, T κ ∧ (β = 0 ∨ ∃ r : ℚ, 0 ≤ r ∧ β - κ = r * κ)
def PositiveWeightsMaximalWordLength : Prop := ForallGroupMultiplierLayer fun p _ _ G s _ _ _ => ∀ φ : ℂ_[p] →+ ℝ, (∀ U, IsOpenCharacteristicSubgroup U → GeneratorWeightsBelowDegree G s U 2 (1 ≤ φ ·)) → ∃ k, Mx G k
def MaximalWordsNonvanishingOnRoots : Prop := ForallGroupMultiplierLayer fun _ _ _ G _ _ _ _ => ∀ k, Mx G k → k ≠ 0 ∧ ∃ U, IsOpenCharacteristicSubgroup U ∧ ¬ WordsVanishOnRootDuals G U k
def RootWeightsAmongGenerators : Prop := ForallGroupMultiplierLayer fun _ _ _ G s _ _ U => ∀ T y l γ, GeneratorWeightsBelowDegree G s U 3 T → IsRootDifference G U y → IsZeroExtendedHom U l → (∀ t ∈ G, lg t l = 0) → HasGeneralizedWeight s γ l → l y ≠ 0 → T γ
def NonvanishingWordsWeightPairs : Prop := ForallGroupMultiplierLayer fun p _ _ G s _ e U => ∀ T T', ∀ k ≠ 0, GeneratorWeightsBelowDegree G s U 3 T → GeneratorWeightsBelowDegree G s U 2 T' → Mx G k → ¬ WordsVanishOnRootDuals G U k → ∃ (γ κ : Fin 2 → ℂ_[p]) (L : Fin k → ℂ_[p]), (∀ i, T (γ i) ∧ T' (κ i) ∧ IsLastStepWeight G s U (γ i + κ i)) ∧ (∀ i, T' (L i)) ∧ e = ∑ i, γ i + ∑ i, L i
def MaximalWordLengthWeights : Prop := ForallGroupMultiplierLayer fun _ _ _ G s _ e U => ∀ κ ≠ 0, ∀ k : ℕ, GeneratorWeightsBelowDegree G s U 2 (· = κ) → Mx G k → e = (k + 2) * κ → (∀ β, IsLastStepWeight G s U β → β = 0 ∨ β = κ ∨ β = 2 * κ) → OnlyWeightsMoveOn G s κ (Set.Icc 2 (k + 1)) U
def OneRootConstantMoments : Prop := ForallGroupMultiplierLayer fun p _ _ G s _ e U => ∀ t κ (r : ℚ) x a, κ ≠ 0 → 0 < r → Tq G s U t (r * κ) (r * κ + κ) x a → (∀ ψ : U →* ℂ_[p], Continuous ψ → (∀ y : U, x y = 0 → ψ y = 1) → IsUnipotentOnCocycles (.zpowers t) ψ) → ¬ HasConstantMoments s U e
def ForallInfiniteMultiplierWeights (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p), Subgroup (MulAut Y.Q) → MulAut Y.Q → Subgroup Y.Q → (ℂ_[p] →+ ℝ) → (_ _ : ℂ_[p]) → Prop) : Prop := ForallGroupMultiplierLayer fun p _ Y G s q e U => ∀ φ κ, ¬ IsOfFinOrder q → (∀ c, GeneratorWeightsBelowDegree G s U c (T1 φ)) → IsAdjointEigenvalue G s U κ → φ κ = 1 → T p Y G s U φ e κ
def K1 : Prop := ForallInfiniteMultiplierWeights fun _ _ _ G s U _ e κ => GeneratorWeightsBelowDegree G s U 2 (· = κ) ∧ ∃ r : ℚ, κ = r * e
def LastStepWeightPlanes : Prop := ForallInfiniteMultiplierWeights fun p _ _ G s U _ _ κ => ∀ r : ℚ, 0 < r → IsLastStepWeight G s U (r * κ + κ) → ∃ t x a, Tq G s U t (r * κ) (r * κ + κ) x a ∧ (r ≠ 1 → ∀ ψ : U →* ℂ_[p], Continuous ψ → (∀ y : U, x y = 0 → ψ y = 1) → IsUnipotentOnCocycles (.zpowers t) ψ)
def StablePieceAtOne : Prop := ForallInfiniteMultiplierWeights fun p _ _ G s U φ e κ => ∀ (k : ℕ) t x a E, k ≠ 0 → e = (k + 2) * κ → OnlyWeightsMoveOn G s κ (Set.Icc 2 (k + 1)) U → Tq G s U t κ (2 * κ) x a → E = PlaneCharacter x a (1 : U →* _) → ∃ (m : ℕ) (c : Fin (m + 1) → U → PolynomialPowerSeries ℂ_[p]⟦X⟧) (ν : _ → ℂ_[p]) (B : Matrix _ _ (PolynomialPowerSeries ℂ_[p]⟦X⟧)) (A : ℂ_[p]) (W : Multiset ℂ_[p]),
  LinearIndependent (PolynomialPowerSeries ℂ_[p]⟦X⟧) c ∧ c 0 = E - 1 ∧ B.trace = C (.C (C A * X)) ∧ (∀ j, tj (.single s 1) e j (1 : U →* _) + e ^ j = (W.map (· ^ j)).sum) ∧ Finset.univ.val.map (-ν ·) = 0 ::ₘ W.filter (φ e ≤ φ ·) ∧
    ∀ i, c i ∈ PlaneCocycles E ∧ ActsOnCoefficients (lg s) (c i) (D0 κ (2 * κ) ∘ c i - ν i • c i) ∧ ActsOnCoefficients (lg t) (c i) ((fun y => X * dw (c i y)) - ∑ j, B j i • c j)
def IsTriangularOneRootBlocks {k : Type} [Field k] (κ : k) {r : ℕ} (μ : Fin r → k) (B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)) : Prop := ∃ (o : Fin r → ℕ) (c : ℕ → k) (B' : _), B' = (of fun a b => if o a = o b then B a b else 0) - diagonal (fun a => C (.C (C (c (o a)) * X))) ∧
  (∀ a b, o b < o a → B a b = 0) ∧ Tm κ (2 * κ) κ μ μ B' = 0 ∧ PowersBoundedDegree κ (2 * κ) μ B'
def DoubleWeightGoodPoint : Prop := ForallGroupMultiplierLayer fun p _ _ G s _ e U => ∀ t κ x a, κ ≠ 0 → Tq G s U t κ (2 * κ) x a → ∃ ψ ∈ FiniteOrderCharacters₂ p U, ψ ≠ 1 ∧ (∀ y : U, x y = 0 → ψ y = 1) ∧ ∃ (r : ℕ) (b : Fin (r + 1) → _) (μ B : _),
  Ba (.single s 1) (.single t 1) κ (2 * κ) (PlaneCharacter x a ψ) b μ B ∧ b 0 = PlaneCharacter x a ψ - 1 ∧ IsTriangularOneRootBlocks κ μ B ∧ ∀ j, tj (.single s 1) e j ψ = ∑ i, (-μ i) ^ j
def GaugeMinorsStatement : Prop := P.ForallAlgClosedWeights fun k _ κ _ r => ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (j : k⟦X⟧ →ₐ[k] Ω) (μ : Fin r → k) B m (ν : Fin m → k) (A : k) (n : Matrix (Fin m) (Fin m) (PolynomialPowerSeries Ω)) (u : Matrix (Fin r) (Fin m) (PolynomialPowerSeries Ω)), j X ≠ 0 → IsTriangularOneRootBlocks κ μ B → n.trace = C (.C (A • j X ^ 2)) → Function.Injective u.mulVec →
  (∀ a b, X * (WeightedDerivative (algebraMap k Ω (2 * κ)) (u a b) + algebraMap k Ω (μ a - ν b) • u a b) = ((j (C κ * X) • B.map (mp j.toRingHom)) * u - u * n) a b) → ∃ (I : Fin m → Fin r) (N : ℕ), (u.submatrix I id).det ≠ 0 ∧ ∑ b, ν b = ∑ b, μ (I b) + N * κ
def MovingWeightPlaneStatement : Prop := ForallInfiniteMultiplierWeights fun _ _ _ G s U _ e κ => ∀ (k : ℕ) t x a, k ≠ 0 → e = (k + 2) * κ → OnlyWeightsMoveOn G s κ (Set.Icc 2 (k + 1)) U → Tq G s U t κ (2 * κ) x a → ¬ HasConstantMoments s U e
def MaximalWordsVanishOnRootDuals : Prop := ForallInfiniteMultiplierWeights fun _ _ _ G _ U _ _ _ => ∀ k ≠ 0, Mx G k → WordsVanishOnRootDuals G U k
def ForallSolubleNormalData (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : SurfaceActionWeightCriterion.Ac Y), Subgroup Z.E → Subgroup (MulAut Y.Q) → Prop) : Prop := ForallSurfaceGroups fun p _ Y => ∀ (Z : SurfaceActionWeightCriterion.Ac Y) D u, IsClosedNormalCharacterKernelData D u → IsVirtuallySolubleOnLayers Z.κ.range → IsInfiniteNodeFree (D.map Z.κ) → T p Y Z D (D.map Z.κ)
def LongWordsVanishAndFlags : Prop := ForallSolubleNormalData fun _ _ Y Z _ G => LongLogWordsVanish (Y := Y) G ∧ (∀ s, PowerKeptOnFlags G (Z.κ s)) ∧ ∀ U, IsOpenCharacteristicSubgroup U → ∃ P : OpenNormalSubgroup Z.E, ∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆, ∃ N, IsUnipotentLogarithm U (Z.κ e) N
def LayerMatrixRepresentations : Prop := ForallSolubleNormalData fun p _ Y Z D G => ∀ U, IsOpenCharacteristicSubgroup U → ∃ (n : ℕ → ℕ) (μ : ∀ i, Z.E →* Matrix (Fin (n i)) (Fin (n i)) ℚ_[p]) (P : OpenSubgroup Z.E), (∀ i, S.IsOuterHomologyQuotient D (μ i) ∧ ∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆, IsNilpotent (μ i e - 1)) ∧
  (n 0 = 0 → ∀ t ∈ G, ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → lg t l = 0) ∧ ∀ s, (∀ z ∈ rt (μ 0 s), IsAdjointEigenvalue G (Z.κ s) U z) ∧ ∀ c, ∃ i, GeneratorWeightsBelowDegree G (Z.κ s) U c (· ∈ rt (μ i s))
def NoSolubleNormalData : Prop := ForallSolubleNormalData fun _ _ _ _ _ _ => False
def RepresentationWeightStatement : Prop := S.ForallOpenImageExtensions fun p _ _ _ _ _ _ _ A _ _ ϖ D => PositiveAndGeneralWeights p fun _ μ => S.IsCoverHomologyQuotient A ϖ D μ ∧ ∀ e, Filter.Tendsto (fun k : ℕ => μ e ^ p ^ k) .atTop (nhds 1)
def GeometricGroupStatement (C : Cardinal → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (T : Set k), Cardinal.mk k ≤ Cardinal.continuum → IsTranscendenceBasis ℚ ((↑) : T → k) →
  MarkedSurfaceGroups.ForallProfiniteExtension k fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ (φ : Y.Q ≃ₜ* Q) (κ : E →* MulAut Y.Q), (∀ e q, j (φ (κ e q)) = e * j (φ q) * e⁻¹) → C (Algebra.trdeg k F) →
    IR.SingleIrreducibleLayer.FixingSetKeepsAction j π T → ∃ (Z : SurfaceActionWeightCriterion.Ac Y) (D : Subgroup Z.E) (u : _), IsClosedNormalCharacterKernelData D u ∧ D.map Z.κ ≤ κ.range ∧ (D.map Z.κ).relIndex κ.range ≠ 0
def GroupImplications : Prop := InnerOrConstantMoments ∧ (CyclicClassFiniteOrbit → InnerLayerFiniteOrderMultiplier) ∧ LastStepWeightOnRay ∧ (LastStepWeightOnRay → PositiveWeightsMaximalWordLength) ∧ (RootsMapOntoRoots → CommonNodeExists → MaximalWordsNonvanishingOnRoots) ∧ RootWeightsAmongGenerators ∧ (RootWeightsAmongGenerators → NonvanishingWordsWeightPairs) ∧ MaximalWordLengthWeights ∧ K1 ∧ (K1 → LastStepWeightPlanes ∧ StablePieceAtOne) ∧ (LocallyFiniteLineConnections → GaugeMinorsStatement) ∧ (LogTranscendentalOverBounded → (RationalLineTwoLeafPoints → OneRootConstantMoments) ∧ (BoundedDegreeOfFiniteRank → DoubleWeightGoodPoint)) ∧ (StablePieceAtOne → DoubleWeightGoodPoint → GaugeMinorsStatement → MovingWeightPlaneStatement) ∧ (InnerOrConstantMoments → InnerLayerFiniteOrderMultiplier → LastStepWeightOnRay → NonvanishingWordsWeightPairs → MaximalWordLengthWeights → OneRootConstantMoments → K1 → LastStepWeightPlanes → MovingWeightPlaneStatement → MaximalWordsVanishOnRootDuals) ∧ LongWordsVanishAndFlags ∧ (LongWordsVanishAndFlags → LayerMatrixRepresentations) ∧
  (LongWordsVanishAndFlags → LayerMatrixRepresentations → PositiveWeightsMaximalWordLength → MaximalWordsNonvanishingOnRoots → NonvanishingWordsWeightPairs → MaximalWordsVanishOnRootDuals → NoSolubleNormalData) ∧ (StableComplement.ReductionForAllFrobeniusMaps → IR.SingleIrreducibleLayer.RamifiedPlaceExists → S.HodgeTateWeightsZeroOne₂ → G.SPf → RepresentationWeightStatement) ∧ (RepresentationWeightStatement → GeometricGroupStatement (· = 1)) ∧ (GeometricGroupStatement (· = 1) → GeometricGroupStatement (· ≠ 0)) ∧ (GeometricGroupStatement (· ≠ 0) → NoSolubleNormalData → (GeometricOrbitsComplexBase → L1) ∧ (M0 → L0))
end ProPGrothendieck.SO.A.U
