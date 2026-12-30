import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.NormalisedGroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.HyperbolicCurveStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.NormalSubgroupDescentDefs

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
def ForallInertiaCharacterSetting (T : ℕ → ℕ → Cardinal → (_ _ _ : Prop) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q _ _ _ F _ _ _ _ _ R j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b →
  (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → T p g (Algebra.trdeg K F) (MarkedSurfaceGroups.CyclotomicOnInertiaAtPoint p j π R a b) (IrreducibleOnCofinalLayers p {k | ∃ e, π e ∈ Ge F ∧ ∀ y, j (k y) = e * j y * e⁻¹}) (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π)
def InertiaCharacterCriterion : Prop := ForallInertiaCharacterSetting fun _ _ _ h s c => h → s → c
def InertiaCharacterExample : Prop := ∀ q r d : ℕ, q.Prime → q ≠ 2 → 2 ≤ r → 1 ≤ d → ¬ ForallInertiaCharacterSetting fun p g t h s _ => p = q → g = r → t = d → h → ¬ s
def InertiaCharacterProPCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K : Type) [Field K], p ≠ 2 → p ∈ P → MarkedSurfaceGroups.ForallProfiniteExtension K fun Ω Q _ _ _ F _ _ _ _ _ R j π => ∀ 𝓘, IsHyperbolicCurveGroup p P 𝓘 → (∀ e, ∀ x ∈ ⋃₀ 𝓘, e * j x * e⁻¹ ∈ j '' ⋃₀ 𝓘) →
  (∀ U : OpenSubgroup Q, ∃ l : ProPLevel p (⋃₀ 𝓘), l.O.toOpenSubgroup ≤ U ∧ MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup ∧ IrreducibleOnCofinalLayers p {c | ∃ e, π e ∈ Ge F ∧ InducesOnLevel j l e c} ∧ MarkedSurfaceGroups.HoldsOnInertiaAtPoint p π R fun e => ∀ c, InducesOnLevel j l e c → ∀ m m' : l.Y.Q →* Multiplicative ℤ_[p],
    Continuous m → Continuous m' → om p (c ∘ l.Y.a) (c ∘ l.Y.b) m m' = (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ) * om p l.Y.a l.Y.b m m') → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P 𝓘 j π
def G0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (G : Set (MulAut Y.Q)), (∀ k ∈ G, Continuous k) → IrreducibleOnCofinalLayers p ((↑) '' G) → IrreducibleOnCofinalLayers p ((↑) '' {k ∈ G | NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) k 1})
def InertiaCharacterExtendsGlobally : Prop := SurfaceActionLimitTower.M.ForAllHigherBases fun p _ _ Z W => GeometricKernelIrreducibleLayers Z → (∃ x, Z.HoldsNearOne (W.De x) fun e => Z.pr e ∈ padicInertiaSubgroup p → Z.H2 e) → ∀ e, Z.H2 e
def OfJ : Prop := (G0 → IrreducibleLayersFiniteIndex → (UniversalFrameExists → NoCyclicClassFixedByOpen → WW → MarkedSurfaceGroups.H1 → InertiaCharacterExtendsGlobally) ∧ (InertiaCharacterExtendsGlobally → IrreducibleKernelCurveConditions → InertiaCharacterCriterion) ∧ (CofinalLevelsDetermine → InertiaCharacterCriterion → InertiaCharacterProPCriterion)) ∧ (IrreducibleLayersExample → InertiaCharacterExample)
end ProPGrothendieck.IR
