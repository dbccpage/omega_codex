import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.AutomorphismGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.Commutators

noncomputable section
namespace ProPGrothendieck.SO.A.U
theorem inner_of_small_of_pow_mem_inner (au : S.CompactAutomorphismMultiplier) (hi : F.InnerOverFieldAtAllDepths) : ForallSurfaceGroups fun p _ Y => ∀ k : MulAut Y.Q, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k⁻¹ → (∃ m ≠ 0, k ^ (m : ℕ) ∈ In Y) → k ∈ In Y := by
  intro p _ Y k sk si ⟨m, m0, hm⟩
  obtain ⟨-, C, _, _, _, L, J, η, U, li, lift, LJ, cJ, cη, hη, into, iJ, hU⟩ := au p Y
  have JL : ∀ e q, J (L e q) = e * J q * e⁻¹ := fun e q => li (by ext; simp [LJ])
  obtain ⟨e, rfl⟩ := lift k sk.1
  refine hi p Y (L e) sk fun c => ?_
  obtain ⟨_, _, _, _, l3, _⟩ := F.c6_lev ({ E := C, j := J, κ := L, pr := 1, con := ⟨cJ, iJ, continuous_const⟩, inn := fun e q => ⟨JL e q, rfl⟩ } : SurfaceActionWeightCriterion.Ac Y) c
  have := l3 e⁻¹ (show HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (L e⁻¹) by rw [map_inv]; exact si) ⟨m, m0, show L e⁻¹ ^ m ∈ In Y by rw [map_inv, inv_pow]; exact inv_mem hm⟩
  rwa [inv_inv] at this
end ProPGrothendieck.SO.A.U
