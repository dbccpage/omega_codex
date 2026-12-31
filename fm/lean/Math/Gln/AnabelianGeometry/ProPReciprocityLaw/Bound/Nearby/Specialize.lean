import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Nearby.Base
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Steps

set_option autoImplicit false

open Filter MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

namespace MainClauses.AnabelianReciprocity.ProP.Bound

open Approximate Nearby

theorem approximationSpecializes : ApproximationSpecializes := by
  intro K₀ n g l _ Φ hΦ K _ p _ io z x A hz hK hg hx
  have h : Std Φ K l := ⟨hΦ, le_sup_left.trans hK, inferInstance⟩
  obtain ⟨φ, hφ⟩ := val_reg h io hz hg hx
  choose ψ hψ using fun j => val_reg h io hz hg (near_point A hx j)
  have key (f : RegK Φ K) (hf : φ f = 0) : ∀ᶠ j in A.filter, ψ j f = 0 := by
    obtain ⟨s, hs⟩ := int_clear h (isIntegral_algebraMap (x := f))
    filter_upwards [A.norm_sub_le (A.exponent + 1), eventually_eq_zero A (norm_le_one_of_near hg hx)
      (isIntegralElem_coordinates pol_le (f := ⟨_, pol_le (bd_mem h)⟩ ^ s * f) hs)] with j hε hzero
    have hsmall : ‖ψ j f - φ f‖ ≤ ((p : ℝ) ^ A.scale j ^ (A.exponent + 1))⁻¹ := by
      rw [(hφ f).1, (hψ j f).1]
      exact norm_evS_sub_le (reg_ser h io ⟨z, hz⟩ hg f.2) hx (near_point A hx j)
        inv_prime_pow_pos.le hε
    rw [hf, sub_zero] at hsmall
    have := hzero (ψ j) (comp_coordinates hΦ hz _ fun f => (hψ j f).1)
      (by rw [map_mul, mul_comm]; exact norm_mul_le_of_le_one hsmall (hψ j _).2.1)
    rwa [map_mul, (((IsUnit.of_mul_eq_one _ (bd_unit h)).pow s).map (ψ j)).mul_right_eq_zero] at this
  obtain ⟨G, hG⟩ := (isNoetherianRing_regK Φ K).noetherian (RingHom.ker φ)
  filter_upwards [G.eventually_all.2 fun f hf => key f (hG.le (Submodule.subset_span hf))]
    with j hj f hf h0
  exact (hψ j ⟨f, hf⟩).1.symm.trans ((Submodule.span_le (p := RingHom.ker (ψ j))).2 hj
    (hG.ge ((hφ ⟨f, hf⟩).1.trans h0)))

end MainClauses.AnabelianReciprocity.ProP.Bound
