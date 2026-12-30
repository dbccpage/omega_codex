import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.MultiplierStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.InfiniteOuterImageStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.NodeOrthogonalClass

namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
open Multiplicative AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups MulAut
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
open ProPGrothendieck.SO.U (Og)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (τ : Multiplicative ℤ_[p] →* MulAut F) (s : MulAut F) (q u : ℤ_[p]ˣ)
def IsTwistedOuterPair : Prop := (Continuous fun z : _ × F => τ z.1 z.2) ∧ Continuous s ∧ ∀ z : ℤ_[p], s * τ (ofAdd z) * s⁻¹ * (τ (ofAdd (q * z)))⁻¹ ∈ (conj : F →* _).range
def IsInfiniteOuterOrder : Prop := ∀ n ≠ (0 : ℕ), τ (ofAdd n) ∉ (conj : F →* _).range
variable {k n : ℕ} (G : CuspidalGraphOfGroups F k n)
def KeepsFlagsWithExponent : Prop := ∃ I : G.Iso G, I.τ = .refl _ ∧ G.NatBy p G s u I
def HasSmallCentralizers : Prop := (∀ v, ∀ f ∈ G.D v, (∀ d ∈ G.D v, Commute f d) → f = 1) ∧ ∀ e, ∀ d ∈ Cyc (G.c e), d ≠ 1 → ¬ IsOfFinOrder d ∧ ∀ f, Commute f d → f ∈ Cyc (G.c e)
end
def Tm {p : ℕ} [Fact p.Prime] (M : MarkedGroupWithDouble p) (τ : Multiplicative ℤ_[p] →* MulAut M.Q) (s : MulAut M.Q) (q u : ℤ_[p]ˣ) : Prop := IsTwistedOuterPair τ s q ∧ (∃ w, M.RaisesMarksToPower s u w) ∧ ∀ z, ∃ w, M.RaisesMarksToPower (τ z) 1 w
def ForallMarkedGraphs (T : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (k n : ℕ), CuspidalGraphOfGroups F k n → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (k n g : ℕ) (G : CuspidalGraphOfGroups F k n) (x : Fin n → F), p ≠ 2 → AbsoluteGrothendieck.SecondMomentDistributions.ProP p F → G.Good p x g → G.Rig → T p F k n G
def PowersKeepFlags : Prop := ForallMarkedGraphs fun p _ F _ _ _ _ _ G => ∀ (s : MulAut F) (u : ℤ_[p]ˣ) I, Continuous s → G.NatBy p G s u I → ∃ N ≠ (0 : ℕ), ∀ j : ℕ, KeepsFlagsWithExponent (s ^ (N * j)) (u ^ (N * j)) G
def GraphCentralizerStatement : Prop := ForallMarkedGraphs fun _ _ _ _ _ _ _ _ G => HasSmallCentralizers G
def TwistedPairRestrictsToVertex : Prop := ForallMarkedGraphs fun p _ F _ _ _ _ _ G => ∀ τ s (q u : ℤ_[p]ˣ) (N : ℕ), IsTwistedOuterPair τ s q → KeepsFlagsWithExponent s u G → KeepsFlagsWithExponent (τ (ofAdd N)) (1 : ℤ_[p]ˣ) G → ∀ v, ∃ (M : MarkedGroupWithDouble p) (ι : M.Q →* F) (τ' : _) (s' : _), Continuous ι ∧ Function.Injective ι ∧ ι.range = G.D v ∧
  M.g = G.gv v ∧ M.n + 1 = G.nv v ∧ Tm M τ' s' q u ∧ (∃ f, ∀ y, s (ι y) = f * ι (s' y) * f⁻¹) ∧ (∀ z : ℤ_[p], ∃ f, ∀ y, τ (ofAdd (N * z)) (ι y) = f * ι (τ' (ofAdd z) y) * f⁻¹) ∧
  ∀ y ≠ 1, ∀ e f, f * ι y * f⁻¹ ∈ Cyc (G.c e) → y ∈ Cusp M.x
def GraphTwists : Prop := ForallMarkedGraphs fun p _ _ _ _ _ _ _ G => ∀ τ s (q u : ℤ_[p]ˣ), ∀ N ≠ (0 : ℕ), IsTwistedOuterPair τ s q → IsInfiniteOuterOrder τ → KeepsFlagsWithExponent s u G → (∀ v, ∃ f, ∀ d ∈ G.D v, τ (ofAdd N) d = f * d * f⁻¹) → q = u
def FiniteOrbitFamilyNormalizer : Prop := ForallSurfaceGroups fun _ _ Y => ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (α : E →* MulAut Y.Q) (V : OpenSubgroup E), (Continuous fun z : E × Y.Q => α z.1 z.2) →
  In Y ≤ α.range → (In Y).relIndex α.range = 0 → (∀ e, HasMultiplier₂ (α e) 1) → ∀ x ≠ (1 : Y.Q), (∀ e ∈ V, ∃ q : Y.Q, α e x ∈ Cyc (q * x * q⁻¹)) →
  ∃ S : Set Y.Q, S.Nonempty ∧ 1 ∉ S ∧ (∀ a ∈ S, ∀ b ∈ S, Og a b) ∧ ∀ k ∈ Subgroup.normalizer (α.range : Set (MulAut Y.Q)), Continuous k → ∀ a ∈ S, k a ∈ S
def IsOrthogonalToConjugatesLine {p : ℕ} [Fact p.Prime] (M : MarkedGroupWithDouble p) (y : M.Q) : Prop := MaxCyc y ∧ y ∉ Cusp M.x ∧ ∃ a ∈ Cyc y, a ≠ 1 ∧ ∀ (l : SO.M.MarkedLevel M) g (n : ℕ), SO.M.OrthogonalOnLevel l (a ^ n) (g * a ^ n * g⁻¹)
def B1 : Prop := M.ForallMarkedCurves fun _ _ M => ∀ P : Subgroup (MulAut M.Q), conj.range ≤ P → (∀ k ∈ P, ∃ v τ, M.RaisesMarksToPower k v τ) → (∀ N : OpenNormalSubgroup M.Q, ∃ l : SO.M.MarkedLevel M, l.O ≤ N ∧ IsOpenCharacteristicSubgroup l.O.toSubgroup ∧ ∃ S, SO.M.IsInvariantOrthogonalFamily P l S) →
  ∃ y, IsOrthogonalToConjugatesLine M y ∧ ∀ k ∈ P, ∃ N ≠ (0 : ℕ), ConjCyc y ((k ^ N) y)
def InfiniteOnDeepLevels : Prop := M.ForallMarkedCurves fun p _ M => ∀ τ s (q u : ℤ_[p]ˣ), Tm M τ s q u → IsInfiniteOuterOrder τ → ∃ N : OpenNormalSubgroup M.Q, ∀ l : SO.M.MarkedLevel M, l.O ≤ N → IsOpenCharacteristicSubgroup l.O.toSubgroup → ∀ n ≠ (0 : ℕ), ∀ d, ¬ l.In (τ (ofAdd n)) (conj d)
def InvariantFamilyOnLevel : Prop := M.ForallMarkedCurves fun p _ M => ∀ τ s (q u : ℤ_[p]ˣ), Tm M τ s q u → ¬ IsOfFinOrder q → ∀ l : SO.M.MarkedLevel M, IsOpenCharacteristicSubgroup l.O.toSubgroup → (∀ n ≠ (0 : ℕ), ∀ d, ¬ l.In (τ (ofAdd n)) (conj d)) → ∃ S, SO.M.IsInvariantOrthogonalFamily (conj.range ⊔ .closure {s, τ (ofAdd 1)} : Subgroup _) l S
def CutAlongOneLine : Prop := M.ForallMarkedCurves fun p _ M => ∀ y, IsOrthogonalToConjugatesLine M y → ∃ G : CuspidalGraphOfGroups M.Q 1 (M.n + 1), G.Good p M.x M.g ∧ G.Rig ∧ ConjCyc y (G.c 0)
def ExistsOneEdgeInvariantGraph : Prop := M.ForallMarkedCurves fun p _ M => ∀ τ s (q u : ℤ_[p]ˣ), Tm M τ s q u → ¬ IsOfFinOrder q → IsInfiniteOuterOrder τ → ∃ (G : CuspidalGraphOfGroups M.Q 1 (M.n + 1)) (N : ℕ), N ≠ 0 ∧ G.Good p M.x M.g ∧ G.Rig ∧ KeepsFlagsWithExponent (s ^ N) (u ^ N) G ∧ KeepsFlagsWithExponent (τ (ofAdd N)) (1 : ℤ_[p]ˣ) G
def MultiplierRatioFiniteOrder : Prop := M.ForallMarkedCurves fun p _ M => ∀ τ s (q u : ℤ_[p]ˣ), Tm M τ s q u → ¬ IsOfFinOrder q → IsInfiniteOuterOrder τ → IsOfFinOrder (u / q)
def ExponentIsMultiplier {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} (s : MulAut Y.Q) (u : ℤ_[p]ˣ) (x : Y.Q) : Prop := ∃ N ≠ (0 : ℕ), ∃ f, AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p x (u ^ N : ℤ_[p]ˣ) (f⁻¹ * (s ^ N) x * f)
def MultiplierLinesOrthogonal : Prop := ForallSurfaceGroups fun p _ Y => ∀ (s : MulAut Y.Q) (u : ℤ_[p]ˣ), HasMultiplier₂ s u → ¬ IsOfFinOrder u → ∀ x y, ExponentIsMultiplier s u x → ExponentIsMultiplier s u y → Og x y
def FamilyGraphWithFlagPair : Prop := ForallSurfaceGroups fun p _ Y => ∀ τ (s : MulAut Y.Q) q u (S : Set Y.Q), A.IsInfiniteTwistedPairMultiplier τ s q u → S.Nonempty → 1 ∉ S → (∀ a ∈ S, ∀ b ∈ S, Og a b) → (∀ g, ∀ a ∈ S, g * a * g⁻¹ ∈ S) →
  (∀ k, k = s ∨ k = τ (ofAdd 1) → (∀ a ∈ S, k a ∈ S) ∨ ∀ a ∈ S, ∃ N ≠ (0 : ℕ), ∃ g, (k ^ N) a ∈ Cyc (g * a * g⁻¹)) → ∃ (k : ℕ) (G : CuspidalGraphOfGroups Y.Q k 0) (N : ℕ), 0 < k ∧ N ≠ 0 ∧ G.Good p (AbsoluteGrothendieck.NodalSurfaceGroup.nl _) Y.g ∧ G.Rig ∧
    KeepsFlagsWithExponent (s ^ N) (u ^ N) G ∧ KeepsFlagsWithExponent (τ (ofAdd N)) (1 : ℤ_[p]ˣ) G ∧ ∀ a ∈ S, ∃ e f, f * a * f⁻¹ ∈ Cyc (G.c e)
def SurfaceGraphImplications : Prop := (GraphCentralizerStatement → GraphTwists) ∧ (C.IntersectionNumbers → U.NodeGivesOrthogonalClass → FiniteOrbitFamilyNormalizer) ∧ (M.ExistsDeepLevels₂ → M.TreeOfFamily → M.EdgeGroupNotDeep → M.LevelProjectionFormula → M.OrthogonalLinesFiniteClasses → B1) ∧ (M.ExistsDeepLevels₂ → M.A1 → M.A3 → InfiniteOnDeepLevels) ∧ (A.CyclicClassFiniteOrbit → FiniteOrbitFamilyNormalizer → M.MarkExponentIsMultiplier → InvariantFamilyOnLevel) ∧ (M.ExistsDeepLevels₂ → M.PairingOnDouble₂ → CutAlongOneLine) ∧ (M.ExistsDeepLevels₂ → PowersKeepFlags → B1 → InfiniteOnDeepLevels → InvariantFamilyOnLevel → CutAlongOneLine → ExistsOneEdgeInvariantGraph) ∧ (TwistedPairRestrictsToVertex → GraphTwists → ExistsOneEdgeInvariantGraph → MultiplierRatioFiniteOrder) ∧ (PowersKeepFlags → FamilyGraphWithFlagPair) ∧
  (A.CyclicClassFiniteOrbit → FiniteOrbitFamilyNormalizer → FamilyGraphWithFlagPair → TwistedPairRestrictsToVertex → GraphTwists → MultiplierRatioFiniteOrder → MultiplierLinesOrthogonal → ExistsOneEdgeInvariantGraph → MultiplierAndInnerOnVertexGroups)
end ProPGrothendieck.SO.SurfaceGraphMultiplier
