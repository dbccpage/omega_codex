import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.InfiniteOuterImageStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Statement

namespace ProPGrothendieck.SO.M
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
def NoFiniteCyclicOrbitOnLevel {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] {I : Set Q} (j : Q →* E) (l : ProPLevel p I) : Prop :=
  ∀ x ≠ 1, ∀ V : OpenSubgroup E, ∃ e ∈ V, ∃ c, IR.InducesOnLevel j l e c ∧ ∀ q : l.Y.Q, c x ∉ (Subgroup.zpowers (q * x * q⁻¹)).topologicalClosure
def ForallCharZeroBaseFields (T : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K], p ≠ 2 → IR.SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K ∨ (⊤ : IntermediateField ℚ K).FG → T p K
def P0 : Prop := ForallCharZeroBaseFields fun p _ K _ => MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q _ _ _ _ _ _ _ _ _ _ j π => ∀ 𝓘, IR.IsHyperbolicCurveGroup p {p} 𝓘 → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → (∀ e, ∀ x ∈ ⋃₀ 𝓘, e * j x * e⁻¹ ∈ j '' ⋃₀ 𝓘) →
  ((∀ U : OpenSubgroup Q, ∃ l : ProPLevel p (⋃₀ 𝓘), l.O.toOpenSubgroup ≤ U ∧ IR.HasInfiniteOuterImageOnLevel j π l ∧ NoFiniteCyclicOrbitOnLevel j l) ↔ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j π ∧ ∃ l : ProPLevel p (⋃₀ 𝓘), IR.HasInfiniteOuterImageOnLevel j π l)
def MarkedSetCurveCriterion : Prop := ForallCharZeroBaseFields fun p _ K _ => MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ g n (a b : Fin g → Q) (x : Fin (n + 1) → Q), AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkSys p a b x → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
  (∀ e, ∀ y ∈ ⋃₀ MarkedSurfaceGroups.In x, e * j y * e⁻¹ ∈ j '' ⋃₀ MarkedSurfaceGroups.In x) → (j.range ⊔ Subgroup.centralizer (j.range : Set E)).relIndex ((Ge F).comap π) = 0 → (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (MarkedSurfaceGroups.In x) j π ↔ MarkedSurfaceGroups.NoFiniteOrbitOffMarks x j)
def OneExponentOnOpenPart : Prop := ForallMarkedCurves fun p _ M => ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (κ : E →* MulAut M.Q), (Continuous fun z : E × M.Q => κ z.1 z.2) → TowerLevels₃.IsStableUnderAction κ (⋃₀ MarkedSurfaceGroups.In M.x) →
  ∃ (V : OpenNormalSubgroup E) (v : E →* ℤ_[p]ˣ), Continuous v ∧ (∀ e, κ e ∈ MulAut.conj.range → e ∈ V ∧ v e = 1) ∧ ∀ e ∈ V, (∃ τ, M.RaisesMarksToPower (κ e) (v e) τ) ∧ (IsOfFinOrder (v e) → v e = 1)
def OfZ : Prop := (A.L0 → GeometricOrbitsForPrimeSet → P0) ∧ (P0 → IR.SingleIrreducibleLayer.CharacterFiniteOrderOverAlgebraic → OneExponentOnOpenPart → FamilyOfFiniteOrbit → ExistsDeepLevels₂ → MarkExponentIsMultiplier → InfiniteOrderOffCusps → B0 → A1 → A3 → MarkedSetCurveCriterion)
end ProPGrothendieck.SO.M
