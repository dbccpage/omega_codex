import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Assembly.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Assembly.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open ProPGrothendieck.MeasureValuedCocycles (Pf)
def FillsCusps {P P' : Type} [Group P] [TopologicalSpace P] [Group P'] [TopologicalSpace P'] (𝓘 : Set (Set P)) {O : Subgroup P} (r : O →* P') : Prop :=
  Continuous r ∧ Function.Surjective r ∧ (r.ker : Set O) = closure (Subgroup.closure {u : O | u.1 ∈ ⋃₀ 𝓘})
def FilledLayersClosedSurfaces : Prop := ForallExtensionPreservingSubgroupUnion fun l _ _ _ P _ _ _ _ _ _ _ _ _ 𝓘 _ _ _ => IsHyperbolicCurveGroup₂ l 𝓘 → ∀ O : OpenSubgroup P, ∃ (P' : Type) (_ : Group P') (_ : TopologicalSpace P') (_ : Pf P') (r : O.toSubgroup →* P') (g : ℕ) (a b : Fin g → P'),
  FillsCusps 𝓘 r ∧ AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P')
def FilledExtensionsMotivic : Prop := ForallExtensionPreservingSubgroupUnion fun _ _ K κ P E _ _ _ _ _ _ _ _ 𝓘 j π S => ∀ (O : OpenSubgroup P) (P' : Type) [Group P'] [TopologicalSpace P'] [Pf P'] (r : O.toSubgroup →* P'), FillsCusps 𝓘 r →
  ∃ (k : IntermediateField K κ) (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (j' : P' →* E') (π' : E' →* (κ ≃ₐ[k] κ)) (R : OpenSubgroup E) (m : R →* E'), FiniteDimensional K k ∧ IsGaloisExtensionByGroup j' π' ∧ Continuous m ∧
    (∀ (u : O) (e : R), e = j u → m e = j' (r u)) ∧ (∀ u ∈ O, j u ∈ R) ∧ (∀ e y, π' (m e) y = π e y) ∧ S ⊆ {p | ∃ _ : Fact (Nat.Prime p), LayerCohomologyPowerIsMotivic p {{1}} j' π'}
def LevelsAreCurves₂ : Prop := ForallExtensionPreservingSubgroupUnion fun l _ _ κ P E _ _ _ _ _ _ _ _ 𝓘 j π S => IsHyperbolicCurveGroup₂ l 𝓘 → S.Infinite → ∀ [CharZero κ] [IsAlgClosed κ] (c : E →* MulAut P), (∀ e q, j (c e q) = e * j q * e⁻¹) → ∀ v : TowerLevels₃.ProPLevel l (⋃₀ 𝓘), ∃ T, v.ActsOnLevelTowerNearOne π c T
def FirstHyperbolicReductionStatement : Prop := ForallExtensionPreservingSubgroupUnion fun l _ _ _ _ _ _ _ _ _ _ _ _ _ 𝓘 j π S => SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup l Set.univ 𝓘 j π → ∀ p, p.Prime → p ∈ S
def SecondHyperbolicReductionStatement : Prop := ForallExtensionPreservingSubgroupUnion fun l _ _ _ P _ _ _ _ _ _ _ _ _ _ _ _ _ => ∀ g n (a b : Fin g → P) (x : Fin n → P), 3 ≤ 2 * g + n → AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b x → IsHyperbolicCurveGroup₂ l (MarkedSurfaceGroups.MarkInertiaGroups x)
def OfA : Prop := (ClosedSurfaceCurveCriterion → FilledLayersClosedSurfaces → FilledExtensionsMotivic → LevelsAreCurves₂) ∧ (LevelsAreCurves₂ → FirstHyperbolicReductionStatement → HyperbolicCurveCriterion) ∧ (SecondHyperbolicReductionStatement → HyperbolicCurveCriterion → CriterionForOneRelatorGroup)
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
