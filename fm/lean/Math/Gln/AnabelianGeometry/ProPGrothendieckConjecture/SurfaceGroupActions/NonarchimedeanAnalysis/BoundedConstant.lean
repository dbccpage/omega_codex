import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Lines

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
section
variable {C : Type} [NormedField C]

private lemma ratFunc_eval_eq_num_div_denom (r : RatFunc C) (t : C) : ev r t = r.num.eval t / r.denom.eval t := by
  simp [ev, RatFunc.eval, eval₂_id]

private lemma ratFunc_eval_add_of_denom_ne_zero {r s : RatFunc C} {t : C} (hr : r.denom.eval t ≠ 0) (hs : s.denom.eval t ≠ 0) :
    (r + s).denom.eval t ≠ 0 ∧ ev (r + s) t = ev r t + ev s t := by
  refine ⟨fun h => ?_, RatFunc.eval_add _ _ (by rwa [eval₂_id]) (by rwa [eval₂_id])⟩
  have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd r s) h
  rw [eval_mul] at this
  exact mul_ne_zero hr hs this

private lemma ratFunc_eval_neg_one_mul {r : RatFunc C} {t : C} (hr : r.denom.eval t ≠ 0) :
    (RatFunc.C (-1) * r).denom.eval t ≠ 0 ∧ ev (RatFunc.C (-1) * r) t = - ev r t := by
  refine ⟨fun h => ?_, ?_⟩
  · have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd _ r) h
    rw [RatFunc.denom_C, one_mul] at this
    exact hr this
  · unfold ev
    rw [RatFunc.eval_mul _ _ (by rw [RatFunc.denom_C]; simp) (by rwa [eval₂_id]), RatFunc.eval_C]
    simp

private lemma ratFunc_eval_eq_of_bounded_on_dense [IsAlgClosed C] (hu : ∀ M : ℝ, ∃ z : C, M < ‖z‖) {S : Set C} (hS : Dense S) (u : RatFunc C) (hn : HasNoPoleOn u S)
    (M : ℝ) (hM : ∀ t ∈ S, ‖ev u t‖ ≤ M) (t s : C) : ev u t = ev u s := by
  have h1 : ∀ t, ‖u.num.eval t‖ ≤ M * ‖u.denom.eval t‖ := fun t => by
    refine hS.induction (P := fun t => ‖u.num.eval t‖ ≤ M * ‖u.denom.eval t‖) (fun t ht => ?_)
      (isClosed_le u.num.continuous.norm (continuous_const.mul u.denom.continuous.norm)) t
    have := hM t ht
    rwa [ratFunc_eval_eq_num_div_denom, norm_div, div_le_iff₀ (norm_pos_iff.2 (hn t ht))] at this
  have h2 : u.denom = 1 := by
    refine (Monic.degree_le_zero_iff_eq_one u.monic_denom).1 (le_of_eq ?_)
    by_contra h
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ h
    have h3 := h1 z
    rw [hz.eq_zero, norm_zero, mul_zero, norm_le_zero_iff] at h3
    obtain ⟨a, b, hab⟩ := u.isCoprime_num_denom
    have := congrArg (eval z) hab
    simp [h3, hz.eq_zero] at this
  have h3 : u.num.degree ≤ 0 := by
    by_contra h
    push Not at h
    obtain ⟨w, hw⟩ := hu M
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (u.num - Polynomial.C w) (by rw [degree_sub_C h]; exact h.ne')
    have h4 := h1 z
    have h5 : u.num.eval z = w := by simpa [sub_eq_zero] using hz.eq_zero
    rw [h5, h2, eval_one, norm_one, mul_one] at h4
    linarith
  rw [ratFunc_eval_eq_num_div_denom, ratFunc_eval_eq_num_div_denom, h2, eq_C_of_degree_le_zero h3]
  simp
end

theorem approximableIsRational_holds : ApproximableIsRational := by
  intro p _ C _ _ _ _ _ hp S c hS hc
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hu : ∀ M : ℝ, ∃ z : C, M < ‖z‖ := fun M => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M hp1
    exact ⟨((p : C)⁻¹) ^ n, by rwa [norm_pow, norm_inv, hp, inv_inv]⟩
  obtain ⟨r, hr, hr1⟩ := hc 1 one_pos
  obtain ⟨s, hs⟩ := hS.nonempty
  have hC : ∀ a t : C, (RatFunc.C a).denom.eval t ≠ 0 := fun a t => by rw [RatFunc.denom_C]; simp
  refine ⟨r + RatFunc.C (c s - ev r s), fun t ht => (ratFunc_eval_add_of_denom_ne_zero (hr t ht) (hC _ t)).1, fun t ht => ?_⟩
  rw [(ratFunc_eval_add_of_denom_ne_zero (hr t ht) (hC _ t)).2, show ev (RatFunc.C (c s - ev r s)) t = c s - ev r s from RatFunc.eval_C _ _,
    ← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨q, hq, hq1⟩ := hc (ε / 2) (half_pos hε)
  have h1 : ∀ x ∈ S, (q + RatFunc.C (-1) * r).denom.eval x ≠ 0 ∧ ev (q + RatFunc.C (-1) * r) x = ev q x - ev r x := fun x hx => by
    obtain ⟨a, b⟩ := ratFunc_eval_neg_one_mul (hr x hx)
    obtain ⟨a', b'⟩ := ratFunc_eval_add_of_denom_ne_zero (hq x hx) a
    exact ⟨a', by rw [b', b, sub_eq_add_neg]⟩
  have h2 := ratFunc_eval_eq_of_bounded_on_dense hu hS _ (fun x hx => (h1 x hx).1) (1 + ε / 2) (fun x hx => by
    rw [(h1 x hx).2, show ev q x - ev r x = (c x - ev r x) - (c x - ev q x) by ring]
    exact (norm_sub_le _ _).trans (add_le_add (hr1 x hx) (hq1 x hx))) t s
  rw [(h1 t ht).2, (h1 s hs).2] at h2
  rw [show c t - (ev r t + (c s - ev r s)) = (c t - ev q t) - (c s - ev q s) by linear_combination h2]
  have := norm_sub_le (c t - ev q t) (c s - ev q s)
  have := hq1 t ht
  have := hq1 s hs
  linarith
end ProPGrothendieck.SurfaceActionLimitTower.A
