import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniLayerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.OuterActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaCharacterStatements

noncomputable section
namespace ProPGrothendieck.IR
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
def G1 (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (G : Set (Q → Q)) : Prop := ∃ O : Subgroup Q, IsOpenCharacteristicSubgroup O ∧ LiesInFrattiniSubgroup p O ∧ ActsIrreduciblyOnLayer p G O
def HyperbolicCriterionOneLayer : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K : Type) [Field K], p ≠ 2 → p ∈ P → IsSubPadic p K → MarkedSurfaceGroups.ForallProfiniteExtension K fun Ω Q _ _ _ F _ _ _ _ _ _ j π => ∀ 𝓘, IsHyperbolicCurveGroup p P 𝓘 → (∀ e, ∀ x ∈ ⋃₀ 𝓘, e * j x * e⁻¹ ∈ j '' ⋃₀ 𝓘) →
  ((∀ U : OpenSubgroup Q, ∃ l : ProPLevel p (⋃₀ 𝓘), l.O.toOpenSubgroup ≤ U ∧ IsOpenCharacteristicSubgroup l.O.toSubgroup ∧ G1 p {c | ∃ e, π e ∈ Ge F ∧ InducesOnLevel j l e c} ∧ ∀ e c, InducesOnLevel j l e c → ∀ m m' : l.Y.Q →* Multiplicative ℤ_[p], Continuous m → Continuous m' →
    om p (c ∘ l.Y.a) (c ∘ l.Y.b) m m' = (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ) * om p l.Y.a l.Y.b m m') ↔ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P 𝓘 j π ∧ ∃ l : ProPLevel p (⋃₀ 𝓘), HasInfiniteOuterImageOnLevel j π l)
def InertiaCharacterOneLayer : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q _ _ _ F _ _ _ _ _ R j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
  MarkedSurfaceGroups.CyclotomicOnInertiaAtPoint p j π R a b → G1 p {k | ∃ e, π e ∈ Ge F ∧ ∀ y, j (k y) = e * j y * e⁻¹} → SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π
def ArithmeticActionOneLayer : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] (K : Subfield k) [Algebra.IsAlgebraic K k], p ≠ 2 → IsSubPadic p K → MarkedSurfaceGroups.ForallProfiniteExtension k fun _ Q E _ _ _ _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b →
  (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → (NearIdentityKeepsOuterAction p K j π a b ∧ G1 p {c | ∃ e, ∀ y, j (c y) = e * j y * e⁻¹} ↔ SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π ∧ (j.range ⊔ Subgroup.centralizer (j.range : Set E)).index = 0)
def OneLayerGivesAllLayers : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (κ : E →* MulAut Y.Q), (Continuous fun z : E × Y.Q => κ z.1 z.2) →
  MulAut.conj.range ≤ κ.range → (IrreducibleOnCofinalLayers p (cs κ.range) → G1 p (cs κ.range)) ∧ ∀ c ∈ Subgroup.normalizer (κ.range : Set (MulAut Y.Q)), ∀ u : ℤ_[p]ˣ, Continuous c → ¬ IsOfFinOrder u →
    (∀ m m' : Y.Q →* Multiplicative ℤ_[p], Continuous m → Continuous m' → om p (c ∘ Y.a) (c ∘ Y.b) m m' = u * om p Y.a Y.b m m') → G1 p (cs κ.range) → IrreducibleOnCofinalLayers p (cs κ.range)
def OfE : Prop := (T2 → R4 → CofinalIrreducibilityCriterion → OneLayerGivesAllLayers) ∧ (OneLayerGivesAllLayers → (IK → HyperbolicCriterionOneLayer) ∧ (InertiaCharacterCriterion → InertiaCharacterOneLayer) ∧ (ArithmeticActionCriterion → ArithmeticActionOneLayer))
end ProPGrothendieck.IR
