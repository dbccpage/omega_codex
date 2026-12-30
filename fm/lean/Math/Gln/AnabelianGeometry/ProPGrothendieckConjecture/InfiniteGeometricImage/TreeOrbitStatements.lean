import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.MarkedPointsStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OrthogonalPairStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.MeanStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs

noncomputable section
namespace ProPGrothendieck.SO.M
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
open ProPGrothendieck.SO.U (PairingVanishesOn Og)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
open MulAction
structure FiniteOrbitTree (p : ℕ) (B : Type) [Group B] [TopologicalSpace B] where
  (V E : Type)
  [v1 : TopologicalSpace V] [v2 : CompactSpace V] [v3 : T2Space V] [v4 : TotallyDisconnectedSpace V] [v5 : MulAction B V] [v6 : ContinuousSMul B V]
  [e1 : TopologicalSpace E] [e2 : CompactSpace E] [e3 : T2Space E] [e4 : TotallyDisconnectedSpace E] [e5 : MulAction B E] [e6 : ContinuousSMul B E]
  (o t : E →[B] V)
  co : Continuous o ∧ Continuous t
  fin : Nonempty V ∧ Finite (orbitRel.Quotient B V) ∧ Finite (orbitRel.Quotient B E)
  con : ∀ f : V → ZMod p, IsLocallyConstant f → f ∘ t = f ∘ o → ∀ v w, f v = f w
  sur : ∀ h : E → ZMod p, IsLocallyConstant h → ∃ f : V → ZMod p, IsLocallyConstant f ∧ f ∘ t - f ∘ o = h
attribute [instance] FiniteOrbitTree.v1 FiniteOrbitTree.v2 FiniteOrbitTree.v3 FiniteOrbitTree.v4 FiniteOrbitTree.v5 FiniteOrbitTree.v6 FiniteOrbitTree.e1 FiniteOrbitTree.e2 FiniteOrbitTree.e3 FiniteOrbitTree.e4 FiniteOrbitTree.e5 FiniteOrbitTree.e6
section
variable {p : ℕ} [Fact p.Prime] (M : MarkedGroupWithDouble p)
abbrev MarkedLevel := ProPLevel p (⋃₀ MarkedSurfaceGroups.In M.x)
variable {M}
def OrthogonalOnLevel (l : MarkedLevel M) (y z : M.Q) : Prop := ∀ u v : l.O.toSubgroup, u.1 = y → v.1 = z → PairingVanishesOn ⊤ (l.q u) (l.q v)
def IsInvariantOrthogonalFamily (P : Set (MulAut M.Q)) (l : MarkedLevel M) (S : Set l.Y.Q) : Prop := S.Nonempty ∧ 1 ∉ S ∧ (∀ a ∈ S, ∀ b ∈ S, Og a b) ∧ ∀ k ∈ P, ∀ u v : l.O.toSubgroup, v.1 = k u → l.q u ∈ S → l.q v ∈ S
end
def ForallMarkedCurves (T : ∀ (p : ℕ) [Fact p.Prime], MarkedGroupWithDouble p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] M, T p M
def ExistsDeepLevels₂ : Prop := ForallMarkedCurves fun p _ M => IR.IsHyperbolicCurveGroup p {p} (MarkedSurfaceGroups.In M.x) ∧ ∃ N : OpenNormalSubgroup M.Q, ∀ O ≤ N, ∃ l : MarkedLevel M, l.O = O
def MarkExponentIsMultiplier : Prop := ForallMarkedCurves fun p _ M => ∀ (l : MarkedLevel M) k v τ c, M.RaisesMarksToPower k v τ → (∀ y, k y ∈ l.O ↔ y ∈ l.O) → l.In k c → IR.SingleIrreducibleLayer.MapActsOnSecondHomologyBy p l.Y.a l.Y.b c v
def InfiniteOrderOffCusps : Prop := ForallMarkedCurves fun _ _ M => ∀ y ∉ Cusp M.x, ∃ N : OpenNormalSubgroup M.Q, ∀ l : MarkedLevel M, l.O ≤ N → ∀ (u : l.O.toSubgroup) (n : ℕ), n ≠ 0 → u.1 = y ^ n → l.q u ≠ 1
def TreeOfFamily : Prop := ForallMarkedCurves fun p _ M => ∀ (l : MarkedLevel M) S, IsInvariantOrthogonalFamily (Set.range MulAut.conj) l S → ∃ T : FiniteOrbitTree p M.Q, (∀ v : T.V, ∃ g : M.Q, g • v ≠ v) ∧ (∀ u ∈ l.q.ker, (∀ v : T.V, u.1 • v = v) ∧ ∀ e : T.E, u.1 • e = e) ∧
  ∀ e : T.E, ∃ a ∈ S, ∀ u : l.O.toSubgroup, u.1 • e = e → Commute (l.q u) a
def EdgeGroupNotDeep : Prop := ForallMarkedCurves fun p _ M => ∀ (l : MarkedLevel M) (W : Subgroup l.Y.Q) (T : FiniteOrbitTree p M.Q), (∀ H : Subgroup M.Q, IsOpen (H : Set M.Q) → H ⊔ l.O.toSubgroup = ⊤ → H = ⊤) → W.Normal → V.ClassDyingOnMaximalSubgroups p W →
  (∀ y ∈ Cusp M.x, ∃ n : ℕ, (∀ v : T.V, y ^ p ^ n • v = v) ∧ ∀ e : T.E, y ^ p ^ n • e = e) → (∀ (e : T.E) (u : l.O.toSubgroup), u.1 • e = e → l.q u ∈ W) → ∃ v : T.V, ∀ g : M.Q, g • v = v
def LevelProjectionFormula : Prop := ForallMarkedCurves fun _ _ M => ∀ l l' : MarkedLevel M, l'.O ≤ l.O → ∀ y ∈ l'.O, ∀ z ∈ l'.O, (∀ g ∈ l.O, OrthogonalOnLevel l' y (g * z * g⁻¹)) → OrthogonalOnLevel l y z
def PairingOnDouble₂ : Prop := ForallMarkedCurves fun _ _ M => ∀ (l : MarkedLevel M) (W : Subgroup M.Y.Q), IsOpenCharacteristicSubgroup W → W.comap M.i = l.O.toSubgroup → ∀ y z, (OrthogonalOnLevel l y z → PairingVanishesOn W (M.i y) (M.i z)) ∧ ∀ d, (∀ q, d * M.i q ∉ W) → PairingVanishesOn W (M.i y) (d * M.i z * d⁻¹)
def OrthogonalLinesFiniteClasses : Prop := ForallMarkedCurves fun _ _ M => ∀ S : Set M.Q, (∀ y ∈ S, ∀ z ∈ S, ∀ (l : MarkedLevel M) g (n : ℕ), OrthogonalOnLevel l (y ^ n) (g * z ^ n * g⁻¹)) → ∃ T : Finset M.Q, ∀ y ∈ S, ∃ t ∈ T, ∃ q, q * y * q⁻¹ ∈ Cyc t
def B0 : Prop := ForallMarkedCurves fun _ _ M => ∀ P : Subgroup (MulAut M.Q), MulAut.conj.range ≤ P → (∀ k ∈ P, ∃ v τ, M.RaisesMarksToPower k v τ) → (∀ N : OpenNormalSubgroup M.Q, ∃ l : MarkedLevel M, l.O ≤ N ∧ IsOpenCharacteristicSubgroup l.O.toSubgroup ∧ ∃ S, IsInvariantOrthogonalFamily P l S) →
  ∃ y, MaxCyc y ∧ y ∉ Cusp M.x ∧ ∃ T : Finset M.Q, ∀ k ∈ P, ∃ t ∈ T, ConjCyc t (k y)
def FamilyOfFiniteOrbit : Prop := ForallSurfaceGroups fun _ _ Y => ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (α : E →* MulAut Y.Q) (Γ : Subgroup E) (V : OpenSubgroup E), (Continuous fun z : E × Y.Q => α z.1 z.2) →
  Γ.Normal → IsClosed (Γ : Set E) → In Y ≤ Γ.map α → (In Y).relIndex (Γ.map α) = 0 → (∀ e ∈ Γ, HasMultiplier₂ (α e) 1) → ∀ x ≠ (1 : Y.Q), (∀ e ∈ V, ∃ q : Y.Q, α e x ∈ Cyc (q * x * q⁻¹)) →
  ∃ S : Set Y.Q, S.Nonempty ∧ 1 ∉ S ∧ (∀ a ∈ S, ∀ b ∈ S, Og a b) ∧ ∀ e, ∀ a ∈ S, α e a ∈ S
def OfM : Prop := (MarkExponentIsMultiplier → LevelProjectionFormula) ∧ (ExistsDeepLevels₂ → PairingOnDouble₂ → OrthogonalLinesFiniteClasses) ∧ (ExistsDeepLevels₂ → TreeOfFamily → EdgeGroupNotDeep → LevelProjectionFormula → OrthogonalLinesFiniteClasses → B0) ∧ (GeometricOrbitsForPrimeSet → FamilyOfFiniteOrbit → ExistsDeepLevels₂ → MarkExponentIsMultiplier → InfiniteOrderOffCusps → B0 → MarkedPointsCurveCriterion)
end ProPGrothendieck.SO.M
