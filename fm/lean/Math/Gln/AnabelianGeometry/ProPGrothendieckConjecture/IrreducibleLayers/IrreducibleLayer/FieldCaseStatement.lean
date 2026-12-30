import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements

namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
def FieldCaseHyperbolicCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K : Type) [Field K] [CharZero K], p ≠ 2 → p ∈ P → IsFiniteOverPurelyTranscendental₂ K ∨ (⊤ : IntermediateField ℚ K).FG → MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q _ _ _ F _ _ _ _ _ _ j π => ∀ 𝓘, IsHyperbolicCurveGroup p P 𝓘 →
  (∀ e, ∀ x ∈ ⋃₀ 𝓘, e * j x * e⁻¹ ∈ j '' ⋃₀ 𝓘) → ((∀ U : OpenSubgroup Q, ∃ l : ProPLevel p (⋃₀ 𝓘), l.O.toOpenSubgroup ≤ U ∧ MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup ∧ G1 p {c | ∃ e, π e ∈ Ge F ∧ InducesOnLevel j l e c}) ↔
    SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P 𝓘 j π ∧ ∃ l : ProPLevel p (⋃₀ 𝓘), HasInfiniteOuterImageOnLevel j π l)
def FieldCaseCuspidalCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (k : Type) [Field k] [CharZero k] [IsAlgClosed k], p ≠ 2 → p ∈ P → Cardinal.mk k ≤ Cardinal.continuum → MarkedSurfaceGroups.ForallProfiniteExtension k fun Ω Q _ _ _ _ _ _ _ _ _ _ j π => ∀ 𝓘, IsHyperbolicCurveGroup p P 𝓘 →
  (∀ e, ∀ x ∈ ⋃₀ 𝓘, e * j x * e⁻¹ ∈ j '' ⋃₀ 𝓘) → ((∃ S : Finset Ω, ∀ (s : Ω ≃+* Ω) (σ : k ≃+* k), (∀ z ∈ S, s z = z) → (∀ z, s (algebraMap k Ω z) = algebraMap k Ω (σ z)) → ∃ c : MulAut Q, (∀ x, c x ∈ ⋃₀ 𝓘 ↔ x ∈ ⋃₀ 𝓘) ∧ ConjugatesActionBy j π s c) ∧
    (∀ U : OpenSubgroup Q, ∃ l : ProPLevel p (⋃₀ 𝓘), l.O.toOpenSubgroup ≤ U ∧ MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup ∧ G1 p {c | ∃ e, InducesOnLevel j l e c}) ↔ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P 𝓘 j π ∧ ∃ l : ProPLevel p (⋃₀ 𝓘), HasInfiniteOuterImageOnLevel j π l)
end ProPGrothendieck.IR.SingleIrreducibleLayer
