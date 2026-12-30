import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeQuotientStatements

noncomputable section
namespace ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.VirtuallySolubleAction (HoldsForPowersOnAllLayers)
open ProPGrothendieck.SO.U (IsSaturatedLatticePreimage Kb PowerHasSingleRoot LogarithmCommonKernel PreservesSubgroupFamily IsIsotropicSubgroup W2 UnipotentRoots IsotropicTowerHasNode UF')
def T0 : Prop := ForallSurfaceGroups fun p _ Y => ∀ (D : Subgroup (MulAut Y.Q)) (U B : Subgroup Y.Q), IsOpen (U : Set Y.Q) → IsSaturatedLatticePreimage U B → IsCompactOverInner (D ⊔ In Y) → IsVirtuallySolubleOnLayers (D ⊔ In Y) → (∀ k ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k ∧ Kb U k B ∧ ∃ N, IsUnipotentLogarithm U k N) →
  ∀ ψ : U →* ℂ_[p], Continuous ψ → B.subgroupOf U ≤ ψ.ker → VirtuallySolubleAction.IsUnipotentOnCocycles ⁅D, D⁆ ψ
def RootDifferencesExtendToCocycles : Prop := ForallSurfaceGroups fun p _ Y => ∀ (Z : SurfaceActionWeightCriterion.Ac Y) (D : Subgroup Z.E) (U B : Subgroup Y.Q) (P : OpenSubgroup Z.E) (S : Set Z.E), IsOpen (U : Set Y.Q) → IsSaturatedLatticePreimage U B → D.Normal → D = (Subgroup.closure S).topologicalClosure →
  (∀ e ∈ P, ∀ y, (y ∈ U → Z.κ e y ∈ U) ∧ (y ∈ B → Z.κ e y ∈ B)) → (∀ e ∈ S, Kb U (Z.κ e) B ∧ ∃ (r : ℕ) (t : Fin r → U), SO.U.HasRootsOnCharacters U (Z.κ e) B t) → (∀ ψ : U →* ℂ_[p], Continuous ψ → B.subgroupOf U ≤ ψ.ker → VirtuallySolubleAction.IsUnipotentOnCocycles ⁅D.map Z.κ, D.map Z.κ⁆ ψ) →
  ∀ k ∈ S, ∀ r (t : Fin r → U) i j, SO.U.HasRootsOnCharacters U (Z.κ k) B t → ∃ P' ≤ P, ∃ (c : P' → U) (m : ℕ), m ≠ 0 ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (∀ b ∈ B, l b = 0) → Continuous (l <| c ·) ∧ ∀ g, (∀ g', l (c (g * g')) = l (c g) + l (Z.κ g (c g'))) ∧
    (∀ q ∈ U, Z.κ g = MulAut.conj q → l (c g) = 0) ∧ ∀ n : ℕ, g = k ^ n → l (c g) = m * n * (l (t i) - l (t j))
def InertiaLogKernelRoots : Prop := ForallSolubleInertiaFamilies fun _ _ _ _ 𝓦 => ∀ k ∈ GeometricInertiaUnion 𝓦, PowerHasSingleRoot (LogarithmCommonKernel (GeometricInertiaUnion 𝓦)) k
def PositiveWeightTower : Prop := ForallSurfaceGroups fun p _ Y => ∀ (s k : MulAut Y.Q) q e (a : ℕ → ℕ) (c : Y.Q), HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k → HasMultiplier₂ s q → ¬ IsOfFinOrder q → HasMultiplier₂ k 1 → e = lm p (zC p q) → LongLogWordsVanish {k} → W1 {k} s e → OnlyWeightsMoveOnAllLayers {k} s e {1} → k ∉ In Y →
  (∀ N : OpenSubgroup Y.Q, ∀ᶠ n in Filter.atTop, ∀ y, (s (k y))⁻¹ * (c * (k ^ a n) (s y) * c⁻¹) ∈ N) → ∃ X, SO.U.IsSubgroupTower X ∧ PreservesSubgroupFamily X k ∧ PowerHasSingleRoot X k ∧ ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → IsIsotropicSubgroup U (X U)
def F1 : Prop := ForallSolubleInertiaFamilies fun p _ _ _ 𝓦 => (∀ W, ¬ W2 (GeometricInertiaUnion 𝓦) W) → ∃ x, ∀ k ∈ GeometricInertiaUnion 𝓦, HoldsForPowersOnAllLayers p (.zpowers k) x
def OfN : Prop := (VirtuallySolubleAction.DerivedLengthBounded → T0) ∧ (InertiaGeneralElement → InertiaLongWordsVanish → InertiaWeightOne → UnipotentRoots → T0 → RootDifferencesExtendToCocycles → InertiaLogKernelRoots) ∧ (LF → InnerOverFieldAtAllDepths → UnipotentRoots → PositiveWeightTower ∧ (InertiaLongWordsVanish → InertiaLogWeight → InertiaWeightOne → C6 → PositiveWeightTower → IsotropicTowerHasNode → F1)) ∧ (InertiaLongWordsVanish → C6 → InertiaLogKernelRoots → F1 → UF' → GeometricInertiaCommonNode)
end ProPGrothendieck.SO.F
