import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CohomologyStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CompleteCurvesExistence

noncomputable section
namespace ProPGrothendieck.IR
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
section
variable (p : ℕ) [Fact p.Prime] {Q E K Ω : Type} [Group Q] [TopologicalSpace Q] [Group E] [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω}
def IsHyperbolicCurveGroup (P : Set ℕ) (𝓘 : Set (Set Q)) : Prop := ∃ (Ω₀ : Type) (_ : Field Ω₀) (_ : Algebra (PadicAlgCl p) Ω₀) (_ : IsAlgClosed Ω₀) (M : IntermediateField (PadicAlgCl p) Ω₀) (C : _) (h : Ge M →* Q), SurfaceActionLimitTower.IsHyperbolicCurveProGroup p P 𝓘 M C h
variable {p} (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) {J : Set Q} (l : ProPLevel p J)
def InducesOnLevel (e : E) (c : l.Y.Q → l.Y.Q) : Prop := ∀ u v : l.O.toSubgroup, j v = e * j u * e⁻¹ → l.q v = c (l.q u)
def IsIrreducibleCharacteristicLevel : Prop := MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup ∧ (∀ e c, InducesOnLevel j l e c → ∀ m m' : l.Y.Q →* Multiplicative ℤ_[p], Continuous m → Continuous m' →
  om p (c ∘ l.Y.a) (c ∘ l.Y.b) m m' = (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ) * om p l.Y.a l.Y.b m m') ∧ IrreducibleOnCofinalLayers p {c | ∃ e, π e ∈ Ge F ∧ InducesOnLevel j l e c}
def HasInfiniteOuterImageOnLevel : Prop := MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup ∧ ∀ S : Finset (l.Y.Q → l.Y.Q), ∃ e, π e ∈ Ge F ∧ ∀ c ∈ S, ∀ y, ¬ InducesOnLevel j l e fun z => y * c z * y⁻¹
end
def ForallHyperbolicCurveSetting (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K : Type) [Field K] (T : Cardinal → (_ _ _ _ : Prop) → Prop) : Prop := MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q _ _ _ F _ _ _ _ _ _ j π => ∀ 𝓘, IsHyperbolicCurveGroup p P 𝓘 → (∀ e, ∀ x ∈ ⋃₀ 𝓘, e * j x * e⁻¹ ∈ j '' ⋃₀ 𝓘) →
  T (Algebra.trdeg K F) (𝓘 ≠ {{1}}) (∀ U : OpenSubgroup Q, ∃ l : ProPLevel p (⋃₀ 𝓘), l.O.toOpenSubgroup ≤ U ∧ IsIrreducibleCharacteristicLevel j π l) (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P 𝓘 j π) (∃ l : ProPLevel p (⋃₀ 𝓘), HasInfiniteOuterImageOnLevel j π l)
def IK : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K : Type) [Field K], p ≠ 2 → p ∈ P → IsSubPadic p K → ForallHyperbolicCurveSetting p P K fun _ _ s c i => s ↔ c ∧ i
def HyperbolicCurveExample : Prop := ∀ (p : ℕ) [Fact p.Prime] (d : ℕ), p ≠ 2 → 1 ≤ d → ¬ ForallHyperbolicCurveSetting p {p} ℚ_[p] fun t u s _ _ => t = d → u → ¬ s
def CofinalLevelsDetermine : Prop := TowerLevels₃.ForAllLevelExtensions fun p _ k Q _ _ _ _ _ _ _ _ _ _ _ j π κ => ∀ P 𝓘, p ∈ P → IsHyperbolicCurveGroup p P 𝓘 → TowerLevels₃.IsStableUnderAction κ (⋃₀ 𝓘) → Function.Surjective π →
  (∀ U : OpenSubgroup Q, ∃ l : ProPLevel p (⋃₀ 𝓘), l.O.toOpenSubgroup ≤ U ∧ TowerLevels₃.IsStableUnderAction κ l.O ∧ ∃ T : BranchedGaloisCover k l.Y.Q, l.ActsOnLevelTowerNearOne π κ T) → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P 𝓘 j π
def HyperbolicCurveOneLevel : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K : Type) [Field K], p ≠ 2 → p ∈ P → IsSubPadic p K → MarkedSurfaceGroups.ForallProfiniteExtension K fun Ω Q E _ _ _ _ _ _ _ _ _ j π => ∀ [CharZero Ω] [IsAlgClosed Ω] 𝓘 (κ : E →* MulAut Q) (l : ProPLevel p (⋃₀ 𝓘)), IsHyperbolicCurveGroup p P 𝓘 →
  (∀ e q, j (κ e q) = e * j q * e⁻¹) → TowerLevels₃.IsStableUnderAction κ (⋃₀ 𝓘) → (IsIrreducibleCharacteristicLevel j π l → HasInfiniteOuterImageOnLevel j π l ∧ ∃ T : BranchedGaloisCover Ω l.Y.Q, l.ActsOnLevelTowerNearOne π κ T) ∧ (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P 𝓘 j π → HasInfiniteOuterImageOnLevel j π l → IsIrreducibleCharacteristicLevel j π l) ∧
    ∀ l' : ProPLevel p (⋃₀ 𝓘), l'.O ≤ l.O → MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l'.O.toSubgroup → HasInfiniteOuterImageOnLevel j π l → HasInfiniteOuterImageOnLevel j π l'
def OfL : Prop := (IrreducibleLayersFiniteIndex → IrreducibleLayersCriterion → HyperbolicCurveOneLevel) ∧ (CofinalLevelsDetermine → HyperbolicCurveOneLevel → IK) ∧ (IK → MarkedSurfaceGroups.ExistsCurveWithMarks → MarkedSurfaceGroups.ExistsMemberAllMovingTypes → HyperbolicCurveExample)
end ProPGrothendieck.IR
