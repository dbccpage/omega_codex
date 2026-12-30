import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FunctionFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CompleteCurveGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements

namespace ProPGrothendieck.SO.CyclotomicWeightsLemmas
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
def CompleteCurveViaFloors : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (k Ω P E : Type) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] (X : CuspidalExtension.Mx (cy p k Ω) g 0 P E),
  2 ≤ g → IsSubPadic p k → SurfaceActionLimitTower.IsCompleteCurveGroup₂ p X.π.toMonoidHom → CuspidalExtension.IsImageOfCurveGroupOver X ⊤
def CyclotomicWeightAuxiliary : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (k Ω E : Type) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] [Group E] [TopologicalSpace E] [Pf E] (j : Y.Q →* E) (π : E →* (Ω ≃ₐ[k] Ω)), IsSubPadic p k → Continuous j → Function.Injective j → Continuous π →
  Function.Surjective π → π.ker = j.range → SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π → (∃ σ, ¬ IsOfFinOrder (cy p k Ω σ)) ∧ ∀ e (c : Y.Q → Y.Q), (∀ q, j (c q) = e * j q * e⁻¹) → IR.SingleIrreducibleLayer.MapActsOnSecondHomologyBy p Y.a Y.b c (cy p k Ω (π e))
def SurfaceGroupStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (k Ω Ω' E : Type) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] [Field Ω'] [Algebra k Ω'] [IsAlgClosed Ω'] (M : IntermediateField k Ω') [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (π : E →* (Ω ≃ₐ[k] Ω)) θ (i : (Ω' ≃ₐ[M] Ω') →* E), p ≠ 2 → IsSubPadic p k → SurfaceActionLimitTower.IsCompleteCurveGroup p π θ i → (∃ x ∈ π.ker, ∃ y ∈ π.ker, x * y ≠ y * x) → CompactSpace E ∧ Continuous π ∧ ∃ (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (j : Y.Q →* E), Continuous j ∧ Function.Injective j ∧ π.ker = j.range
end ProPGrothendieck.SO.CyclotomicWeightsLemmas
