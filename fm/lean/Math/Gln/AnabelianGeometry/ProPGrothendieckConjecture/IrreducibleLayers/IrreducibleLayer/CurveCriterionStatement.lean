import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
def SingleLayerCurveCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K], p ≠ 2 → IsFiniteOverPurelyTranscendental₂ K ∨ (⊤ : IntermediateField ℚ K).FG → MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
  (G1 p {k | ∃ e, π e ∈ Ge F ∧ ∀ y, j (k y) = e * j y * e⁻¹} ↔ SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π ∧ (j.range ⊔ Subgroup.centralizer (j.range : Set E)).relIndex ((Ge F).comap π) = 0)
def PurelyTranscendentalExample : Prop := ∃ K : Subfield ℂ, IsFiniteOverPurelyTranscendental₂ K ∧ ∀ (p : ℕ) [Fact p.Prime] (r d : ℕ), p ≠ 2 → 2 ≤ r → 1 ≤ d → ¬ MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q _ _ _ F _ _ _ _ _ _ j π => ∀ a b : Fin r → Q, IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
  Algebra.trdeg K F = d → ¬ G1 p {k | ∃ e, π e ∈ Ge F ∧ ∀ y, j (k y) = e * j y * e⁻¹}
def CurveCriterionExample : Prop := ∀ (p : ℕ) [Fact p.Prime] (r d : ℕ), p ≠ 2 → 2 ≤ r → 1 ≤ d → ¬ MarkedSurfaceGroups.ForallProfiniteExtension ℂ fun _ Q _ _ _ F _ _ _ _ _ _ j π => ∀ a b : Fin r → Q, IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
  Algebra.trdeg ℂ F = d → FiniteSetStabilizerKeepsAction j π → ¬ G1 p {c | ∃ e, ∀ y, j (c y) = e * j y * e⁻¹}
def OfB : Prop := (IR.BB → SingleIrreducibleLayerTheorem → FiniteOverTranscendentalClosure → SingleLayerCurveCriterion) ∧ (IR.FinitelyFixedComplexBases → IR.FinitelyFixedExample → PurelyTranscendentalExample) ∧ (IR.FinitelyFixedExample → CurveCriterionExample)
end ProPGrothendieck.IR.SingleIrreducibleLayer
