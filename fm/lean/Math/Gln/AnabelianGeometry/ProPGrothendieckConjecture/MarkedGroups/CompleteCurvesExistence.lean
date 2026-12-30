import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.ConverseDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CompleteFibre

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
def CompleteCurvesExistEachGenus : Prop := ∀ (p : ℕ) [Fact p.Prime] (r d : ℕ), p ≠ 2 → 2 ≤ r → ¬ ForallProfiniteExtension ℚ_[p] fun _ Q _ _ _ F _ _ _ _ _ _ _ π => ∀ a b : Fin r → Q, IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
  Algebra.trdeg ℚ_[p] F = d → ¬ SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π
def ExistsCurveWithMarks : Prop := ∀ (p : ℕ) [Fact p.Prime] (r k d : ℕ), p ≠ 2 → (r = 0 → 3 ≤ k) → 1 ≤ d → ¬ ForallProfiniteExtension ℚ_[p] fun _ Q _ _ _ F _ _ _ _ _ _ j π => ∀ (a b : Fin r → Q) (x : Fin (k + 1) → Q), AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkSys p a b x →
  (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → Algebra.trdeg ℚ_[p] F = d → ¬ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (In x) j π
theorem Sp_padic₂ (p : ℕ) [Fact p.Prime] : IsSubPadic p ℚ_[p] := ⟨ℚ_[p], _, inferInstance, IntermediateField.fg_of_noetherian ⊤, ⟨.id _⟩⟩
theorem dom_of (xm : SurfaceActionLimitTower.SubPadicSurfaceExtensionExamples) (xs : SurfaceActionLimitTower.OneFibreCriterionSubPadic) : CompleteCurvesExistEachGenus := fun p _ r d hp hr H => xm p ℚ_[p] r d hp (Sp_padic₂ p) hr (by
  intro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ g a b j π h1 h2 s u c1 c2 c3 c4 c5 c6 e t o
  subst e
  exact H Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6 a b s u t (xs p ℚ_[p] hp (Sp_padic₂ p) Ω Q E F A R g a b j π h1 h2 s u c1 c2 c3 c4 c5 c6 o))
theorem existsCurveWithMarks_of_lemmas (xm : ExistsMemberAllMovingTypes) (xt : AllTypesOverSubPadicField) : ExistsCurveWithMarks := fun p _ r k d hp hr hd H => xm p r k d hp hr hd (by
  intro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ g n a b x j π v h1 h2 s u c1 c2 c3 c4 c5 c6 c7 e e' t o
  subst e e'
  exact H Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6 a b x s u t (xt p ℚ_[p] hp (Sp_padic₂ p) Ω Q E F A R g n a b x j π v h1 h2 s u c1 c2 c3 c4 c5 c6 c7 o))
end ProPGrothendieck.MarkedSurfaceGroups
