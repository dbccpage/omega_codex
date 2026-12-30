import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniLayerStatements

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
def IsVirtuallySolubleOnHomology (p : ℕ) [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] (j : Q →* E) (O : Subgroup Q) : Prop := ∃ (P : Subgroup E) (d : ℕ), P.index ≠ 0 ∧ ∀ e ∈ derivedSeries P d,
  ∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∀ y z : O, j z = e.1 * j y * e.1⁻¹ → l z = l y
def ForAllSurfaceGroupActions₂ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (T : ℕ → Cardinal → (_ _ _ _ : Prop) → Prop) : Prop := MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b →
  (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → SurfaceActionLimitTower.ActsCyclotomicallyOnSecondHomology p j π a b → T g (Algebra.trdeg K F) (SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j) (∃ O, IsOpenCharacteristicSubgroup O ∧ ¬ IsVirtuallySolubleOnHomology p j O) (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π)
    ((j.range ⊔ Subgroup.centralizer (j.range : Set E)).relIndex ((Ge F).comap π) = 0)
def SubPadicCurveCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → IsSubPadic p K → ForAllSurfaceGroupActions₂ p K fun _ _ f s c i => i → (c ↔ f ∧ s)
def MM : Prop := ∀ (p : ℕ) [Fact p.Prime] (r d : ℕ), p ≠ 2 → 2 ≤ r → 1 ≤ d → ¬ ForAllSurfaceGroupActions₂ p ℚ_[p] fun g t f s _ i => g = r → t = d → i → f → ¬ s
end ProPGrothendieck.VirtuallySolubleAction
