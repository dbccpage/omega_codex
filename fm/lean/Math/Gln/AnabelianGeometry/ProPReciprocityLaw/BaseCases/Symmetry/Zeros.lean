import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Symmetry.Taylor

set_option autoImplicit false

open scoped Manifold Topology Real NNReal
open UpperHalfPlane hiding I
open Filter PowerSeries Derivative

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Symmetry

variable {q : ℕ} [Fact q.Prime] {j : ℂ →+* ℂ_[q]} {f g : ℍ → ℂ} {w x y : ℂ_[q]}

theorem iteratedDeriv_comp_ofComplex (f : ℍ → ℂ) (n : ℕ) (τ : ℍ) :
    iteratedDeriv n (f ∘ ofComplex) τ = (2 * π * Complex.I) ^ n * D^[n] f τ := by
  induction n generalizing τ with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply', normalizedDerivOfComplex, pow_succ,
      mul_assoc (_ ^ n), mul_inv_cancel_left₀ Complex.two_pi_I_ne_zero, ← deriv_const_mul_field]
    apply EventuallyEq.deriv_eq
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hz, ← ih]

theorem eq_of_iterate_deriv_eq (hf : MDiff f) (hg : MDiff g) (τ : ℍ)
    (h : ∀ n, D^[n] f τ = D^[n] g τ) : f = g := by
  have hf := (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticOnNhd isOpen_upperHalfPlaneSet
  have hg := (UpperHalfPlane.mdifferentiable_iff.mp hg).analyticOnNhd isOpen_upperHalfPlaneSet
  have H := (hf τ τ.im_pos).hasFPowerSeriesAt.sub (hg τ τ.im_pos).hasFPowerSeriesAt
  simp only [iteratedDeriv_comp_ofComplex, h, sub_self] at H
  ext z
  simpa using hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_im_gt 0).isPreconnected
    (z₀ := τ) τ.im_pos (H.eventually_eq_zero.mono fun _ => sub_eq_zero.mp) (x := z) z.im_pos

namespace HasIntegralTaylor

theorem eq_of_taylorSum_eq (hf : HasIntegralTaylor j f) (hg : HasIntegralTaylor j g) (hq : 3 ≤ q)
    (h : ∀ w, ‖w‖ ≤ (q : ℝ)⁻¹ → taylorSum j f w = taylorSum j g w) : f = g := by
  refine eq_of_iterate_deriv_eq hf.1 hg.1 UpperHalfPlane.I fun n => j.injective ?_
  have H := congrArg (coeff n) (((hf.hasDiscSeries hq).congr h).unique (hg.hasDiscSeries hq))
  rwa [coeff_taylorSeries, coeff_taylorSeries,
    div_left_inj' (Nat.cast_ne_zero.mpr n.factorial_ne_zero)] at H

theorem norm_eq_one (hf : HasIntegralTaylor j f) (hq : 3 ≤ q) (h : ‖j (f UpperHalfPlane.I)‖ = 1)
    (hw : ‖w‖ ≤ (q : ℝ)⁻¹) : ‖taylorSum j f w‖ = 1 :=
  (norm_eq_of_norm_sub_lt (((hf.norm_sub_le hq hw).trans hw).trans_lt
    (radius_lt_one.trans_eq h.symm))).trans h

theorem norm_sub_linear_le (hf : HasIntegralTaylor j f) (hq : 3 ≤ q) (hx : ‖x‖ ≤ (q : ℝ)⁻¹)
    (hy : ‖y‖ ≤ (q : ℝ)⁻¹) :
    ‖taylorSum j f x - taylorSum j f y - (x - y) * j (D f UpperHalfPlane.I)‖ ≤
      (q : ℝ)⁻¹ * ‖x - y‖ :=
  le_of_eq_of_le (congrArg _ (by ring)) (norm_add_le_bound (hf.norm_remainder_le hq hx hy)
    (norm_mul_le_of_le ((hf.deriv.norm_sub_le hq hy).trans hy) le_rfl))

theorem eq_zero (hf : HasIntegralTaylor j f) (hq : 3 ≤ q) (h0 : f UpperHalfPlane.I = 0)
    (h1 : ‖j (D f UpperHalfPlane.I)‖ = 1) (hw : ‖w‖ ≤ (q : ℝ)⁻¹) (h : taylorSum j f w = 0) :
    w = 0 := by
  have H : ‖w‖ ≤ (q : ℝ)⁻¹ * ‖w‖ := by
    simpa [h, taylorSum_at_zero, h0, h1] using hf.norm_sub_linear_le hq hw norm_zero_le_radius
  by_contra hw
  exact H.not_gt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hw) radius_lt_one)

theorem exists_zero (hf : HasIntegralTaylor j f) (hq : 3 ≤ q)
    (h0 : ‖j (f UpperHalfPlane.I)‖ ≤ (q : ℝ)⁻¹) (h1 : ‖j (D f UpperHalfPlane.I)‖ = 1) :
    ∃ w, ‖w‖ ≤ (q : ℝ)⁻¹ ∧ taylorSum j f w = 0 := by
  have ha : j (D f UpperHalfPlane.I) ≠ 0 := norm_ne_zero_iff.mp (h1 ▸ one_ne_zero)
  have hm : Set.MapsTo (fun w => w - taylorSum j f w / j (D f UpperHalfPlane.I))
      {w | ‖w‖ ≤ (q : ℝ)⁻¹} {w | ‖w‖ ≤ (q : ℝ)⁻¹} := fun w hw => norm_sub_le_bound hw <| by
    simpa [h1] using norm_add_le_bound ((hf.norm_sub_le hq hw).trans hw) h0
  have hc : ContractingWith (q : ℝ≥0)⁻¹ (hm.restrict _ _ _) := by
    refine ⟨radius_lt_one, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simp only [Subtype.dist_eq, Set.MapsTo.val_restrict_apply, dist_eq_norm]
    refine le_of_eq_of_le ?_ (hf.norm_sub_linear_le hq x.2 y.2)
    rw [← mul_one ‖_‖, ← h1, ← norm_mul, ← norm_neg]
    congr 1; field_simp; ring
  obtain ⟨w, hw, h, -⟩ := hc.exists_fixedPoint' (isClosed_le continuous_norm continuous_const).isComplete
    hm (x := 0) norm_zero_le_radius (edist_ne_top _ _)
  exact ⟨w, hw, (div_eq_zero_iff.mp (sub_eq_self.mp h)).resolve_right ha⟩

end HasIntegralTaylor

end MainClauses.AnabelianReciprocity.ProP.Seeds.Symmetry
