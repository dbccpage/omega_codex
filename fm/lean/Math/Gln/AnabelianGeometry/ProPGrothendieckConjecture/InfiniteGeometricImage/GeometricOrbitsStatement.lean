import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.CurveCriterionStatement

namespace ProPGrothendieck.SO
open ProPGrothendieck.IR
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
def GeometricGroupOrbits : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → IsSubPadic p K → MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → SurfaceActionLimitTower.ActsCyclotomicallyOnSecondHomology p j π a b →
  (j.range ⊔ Subgroup.centralizer (j.range : Set E)).relIndex ((Ge F).comap π) = 0 →
    (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π ↔ ∀ x ≠ 1, ∀ U : OpenSubgroup E, ∃ e ∈ U, π e ∈ Ge F ∧ ∀ q : Q, e * j x * e⁻¹ ∉ (Subgroup.zpowers (q * x * q⁻¹)).topologicalClosure.map j)
def M0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K], p ≠ 2 → SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K ∨ (⊤ : IntermediateField ℚ K).FG → MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b →
  (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → (j.range ⊔ Subgroup.centralizer (j.range : Set E)).relIndex ((Ge F).comap π) = 0 → (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π ↔ SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j ∧ ∃ O, IsOpenCharacteristicSubgroup O ∧ ¬ VirtuallySolubleAction.IsVirtuallySolubleOnHomology p j O)
def GeometricOrbitsComplexBase : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k], p ≠ 2 → Cardinal.mk k ≤ Cardinal.continuum → MarkedSurfaceGroups.ForallProfiniteExtension k fun _ Q E _ _ _ _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b →
  (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → (j.range ⊔ Subgroup.centralizer (j.range : Set E)).index = 0 → (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π ↔ SingleIrreducibleLayer.FiniteSetStabilizerKeepsAction j π ∧ SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j ∧ ∃ O, IsOpenCharacteristicSubgroup O ∧ ¬ VirtuallySolubleAction.IsVirtuallySolubleOnHomology p j O)
def GeometricOrbitsForPrimeSet : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K : Type) [Field K], p ≠ 2 → p ∈ P → IsSubPadic p K → MarkedSurfaceGroups.ForallProfiniteExtension K fun Ω Q E _ _ _ _ _ _ _ _ _ j π => ∀ 𝓘, IR.IsHyperbolicCurveGroup p P 𝓘 → (∀ e, ∀ x ∈ ⋃₀ 𝓘, e * j x * e⁻¹ ∈ j '' ⋃₀ 𝓘) →
  ((∀ U : OpenSubgroup Q, ∃ l : ProPLevel p (⋃₀ 𝓘), l.O.toOpenSubgroup ≤ U ∧ IR.HasInfiniteOuterImageOnLevel j π l ∧ (∀ e c, IR.InducesOnLevel j l e c → SingleIrreducibleLayer.MapActsOnSecondHomologyBy p l.Y.a l.Y.b c (cyclotomicCharacter Ω p (π e).toRingEquiv)) ∧
    ∀ x ≠ 1, ∀ V : OpenSubgroup E, ∃ e ∈ V, ∃ c, IR.InducesOnLevel j l e c ∧ ∀ q : l.Y.Q, c x ∉ (Subgroup.zpowers (q * x * q⁻¹)).topologicalClosure) ↔ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P 𝓘 j π ∧ ∃ l : ProPLevel p (⋃₀ 𝓘), IR.HasInfiniteOuterImageOnLevel j π l)
def IrreducibleLayersAnyField : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
  ∀ G, G = {c | ∃ e, π e ∈ Ge F ∧ ∀ y, j (c y) = e * j y * e⁻¹} → ((j.range ⊔ Subgroup.centralizer (j.range : Set E)).relIndex ((Ge F).comap π) = 0 → SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j → (∃ O, IsOpenCharacteristicSubgroup O ∧ ¬ VirtuallySolubleAction.IsVirtuallySolubleOnHomology p j O) → IrreducibleOnCofinalLayers p G ∧ G1 p G) ∧
    (IrreducibleOnCofinalLayers p G → (∀ x ≠ 1, ∀ U : OpenSubgroup E, ∃ e ∈ U, π e ∈ Ge F ∧ ∀ q : Q, e * j x * e⁻¹ ∉ (Subgroup.zpowers (q * x * q⁻¹)).topologicalClosure.map j) ∧ ∃ O, IsOpenCharacteristicSubgroup O ∧ ¬ VirtuallySolubleAction.IsVirtuallySolubleOnHomology p j O)
end ProPGrothendieck.SO
