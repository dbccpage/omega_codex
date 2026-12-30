import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open AbsoluteGrothendieck.L0 (Qb)
def IsHyperbolicCurveGroup₂ (l : ℕ) [Fact l.Prime] {P : Type} [Group P] [TopologicalSpace P] (𝓘 : Set (Set P)) : Prop := ∃ (k κ : Type) (_ : Field k) (_ : Field κ) (_ : Algebra k κ), IsAlgClosure k κ ∧ Nonempty (κ →+* Qb l) ∧
  SurfaceActionLimitTower.IsHyperbolicCurveOuterAction l Set.univ 𝓘 fun (_ : κ ≃ₐ[k] κ) _ => False
def ForallExtensionPreservingSubgroupUnion (R : ∀ (l : ℕ) [Fact l.Prime] (K κ P E : Type) [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [Group E] [TopologicalSpace E], Set (Set P) → (P →* E) → (E →* (κ ≃ₐ[K] κ)) → Set ℕ → Prop) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K κ P E : Type) [Field K] [NumberField K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Group P] [TopologicalSpace P] [MeasureValuedCocycles.Pf P] [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] (𝓘 : Set (Set P)) (j : P →* E) π,
    l ≠ 2 → IsGaloisExtensionByGroup j π → (∀ e : E, ∀ x ∈ ⋃₀ 𝓘, e * j x * e⁻¹ ∈ j '' ⋃₀ 𝓘) → R l K κ P E 𝓘 j π {p | ∃ _ : Fact (Nat.Prime p), LayerCohomologyPowerIsMotivic p 𝓘 j π}
def HyperbolicCurveCriterion : Prop := ForallExtensionPreservingSubgroupUnion fun l _ _ _ _ _ _ _ _ _ _ _ _ _ 𝓘 j π S => IsHyperbolicCurveGroup₂ l 𝓘 → (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup l Set.univ 𝓘 j π ↔ S.Infinite)
def CriterionForOneRelatorGroup : Prop := ForallExtensionPreservingSubgroupUnion fun l _ _ _ P _ _ _ _ _ _ _ _ _ 𝓘 j π S => ∀ g n (a b : Fin g → P) (x : Fin n → P), 3 ≤ 2 * g + n → AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b x → 𝓘 = MarkedSurfaceGroups.MarkInertiaGroups x → (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup l Set.univ 𝓘 j π ↔ S.Infinite)
def CuspedCurveExamples : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ForallExtensionPreservingSubgroupUnion fun l _ _ _ _ _ _ _ _ _ _ _ _ _ 𝓘 j π _ => l = q → IsHyperbolicCurveGroup₂ l 𝓘 → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup l Set.univ 𝓘 j π → ⋃₀ 𝓘 ⊆ {1}
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
