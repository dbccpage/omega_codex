import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeometricOrbitsStatement

noncomputable section
namespace ProPGrothendieck.StableComplement
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
def IsSemisimpleOnAdditiveMaps (R : Type) [Field R] [TopologicalSpace R] {Q : Type} [Group Q] [TopologicalSpace Q] (G : Set (Q → Q)) (O : Subgroup Q) : Prop := ∀ W : Submodule R (Q → R), (∀ l ∈ W, IsZeroExtendedHom O l ∧ ∀ k ∈ G, l ∘ k ∈ W) →
  ∃ W' : Submodule R (Q → R), (∀ l ∈ W', IsZeroExtendedHom O l ∧ ∀ k ∈ G, l ∘ k ∈ W') ∧ Disjoint W W' ∧ ∀ l, IsZeroExtendedHom O l → l ∈ W ⊔ W'
def ForAllClosedSurfaceGroupActions (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (T : (_ _ _ _ _ : Prop) → Prop) : Prop := MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
  T (SurfaceActionLimitTower.ActsCyclotomicallyOnSecondHomology p j π a b) (∀ O, IsOpenCharacteristicSubgroup O → IsSemisimpleOnAdditiveMaps ℚ_[p] {c | ∃ e, π e ∈ Ge F ∧ ∀ y, j (c y) = e * j y * e⁻¹} O) (∃ O, IsOpenCharacteristicSubgroup O ∧ ∀ i : Q →* (Ge F).comap π, (∀ y, i y = j y) → ¬ VirtuallySolubleAction.IsVirtuallySolubleOnHomology p i O)
    ((j.range ⊔ Subgroup.centralizer (j.range : Set E)).relIndex ((Ge F).comap π) = 0) (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π)
def SemisimpleCaseSubPadicFields : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → IsSubPadic p K → ForAllClosedSurfaceGroupActions p K fun x s n _ c => x → s → n → c
def SemisimpleCaseFinitelyGeneratedFields : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K], p ≠ 2 → IR.SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K ∨ (⊤ : IntermediateField ℚ K).FG → ForAllClosedSurfaceGroupActions p K fun _ s _ i c => s → i → c
end ProPGrothendieck.StableComplement
