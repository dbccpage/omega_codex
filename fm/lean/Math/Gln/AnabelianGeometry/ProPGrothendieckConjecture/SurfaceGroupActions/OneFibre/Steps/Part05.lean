import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.PointsOnLines

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open ProPGrothendieck.SurfaceActionLimitTower.M MvPolynomial Classical
theorem oneFibre_GP_holds : GeneralPointExists := by
  intro k Ω _ _ _ _ d t B h hB
  have m : ∀ z : Ω, ∃ f : MvPolynomial (Fin d) k, f ≠ 0 ∧ aeval t f * z ∈ CoordinateIntegralClosure k t := fun z => by
    obtain ⟨y, hy, hz⟩ := (h.isAlgebraic.isAlgebraic z).exists_integral_multiple
    obtain ⟨f, rfl⟩ := h.1.aevalEquiv.surjective y
    exact ⟨f, fun e => hy (by rw [e, map_zero]), hz⟩
  choose f f0 hf using m
  have n : ∏ b ∈ B, f b * f b⁻¹ ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => mul_ne_zero (f0 _) (f0 _)
  obtain ⟨y, hy⟩ : ∃ y, eval y (∏ b ∈ B, f b * f b⁻¹) ≠ 0 := by
    by_contra c
    exact n (MvPolynomial.funext fun y => by rw [map_zero]; exact not_not.1 fun e => c ⟨y, e⟩)
  obtain ⟨x, -, hx⟩ := exists_algHom_vanishing_with_values (tA k t) (isIntegral_aeval_tA h.1) ⊥ y (fun g hg => by
    have : g = 0 := injective_aeval_tA h.1 (by simpa using hg)
    rw [this, map_zero])
  have e : tx x = y := funext hx
  refine ⟨x, fun b hb => ?_⟩
  have b0 : b ≠ 0 := fun c => hB (c ▸ hb)
  rw [map_prod] at hy
  have q := Finset.prod_ne_zero_iff.1 hy b hb
  rw [← e, ← px_aeval_tA_eq_eval] at q
  refine ⟨aeval (tA k t) (f b), ⟨_, hf b⟩, by rw [val_aeval_tA, mul_comm], fun c => q ?_, fun c => q ?_⟩
  · rw [map_mul, map_mul, c, zero_mul]
  · have : (aeval (tA k t) (f b * f b⁻¹) : CoordinateIntegralClosure k t) = ⟨_, hf b⟩ * ⟨_, hf b⁻¹⟩ := Subtype.ext (by
      rw [val_aeval_tA, map_mul]
      change _ = _ * b * (_ * b⁻¹)
      field_simp)
    rw [this, map_mul, c, zero_mul]
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
