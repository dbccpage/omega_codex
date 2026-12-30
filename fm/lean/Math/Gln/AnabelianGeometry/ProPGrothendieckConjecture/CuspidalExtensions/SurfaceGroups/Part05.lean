import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp

noncomputable section
namespace ProPGrothendieck.CuspidalExtension

theorem surfaceGroups_SY_holds : FunctionCocycleLemma := by
  intro G Y R _ _ _ m h1 h0
  let s : Y → Y := fun y => (Quotient.mk (MulAction.orbitRel G Y) y).out
  have hs : ∀ y, ∃ z : G, z • y = s y := fun y => Quotient.mk_out (s := MulAction.orbitRel G Y) y
  choose z hz using hs
  refine ⟨fun y => m (z y) (s y), fun x y => ?_⟩
  have h2 : s (x⁻¹ • y) = s y := congrArg Quotient.out (Quotient.sound ⟨x⁻¹, rfl⟩)
  have h3 : (z y * x * (z (x⁻¹ • y))⁻¹) • s y = s y := by
    conv_lhs => rw [← h2, ← hz]
    rw [mul_smul, inv_smul_smul, mul_smul, smul_inv_smul, hz]
  have h4 := h1 (z y * x * (z (x⁻¹ • y))⁻¹) (z (x⁻¹ • y)) (s y)
  rw [h0 _ _ h3, inv_mul_cancel_right, h1, zero_add, inv_smul_eq_iff.2 h3.symm, inv_smul_eq_iff.2 (hz y).symm] at h4
  simp only [h2]
  rw [← h4]; abel
end ProPGrothendieck.CuspidalExtension
