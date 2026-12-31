import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Inertia.MonodromyFixedPoint

namespace AbsoluteGrothendieck.PuncturedLineGroup.In
open Polynomial Filter Topology

theorem exists_circle_eval2_ne_zero (q : ℂ[X][X]) (hq : q ≠ 0) (M : ℝ) : ∃ r T : ℝ, M < r ∧ ∀ u t : ℂ, T < ‖u‖ → ‖t‖ = r →
    q.eval₂ (evalRingHom t) u ≠ 0 := by
  have hl : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq
  have hfin : ((fun t : ℂ => ‖t‖) '' {t : ℂ | q.leadingCoeff.IsRoot t}).Finite :=
    (Polynomial.finite_setOfPred_isRoot hl).image _
  obtain ⟨r, hr1, hr2⟩ := (Set.Ioi_infinite M).exists_notMem_finite hfin
  have h : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ t ∈ Metric.sphere (0 : ℂ) r, (q.reverse.map (evalRingHom t)).eval w ≠ 0 := by
    refine (isCompact_sphere (0 : ℂ) r).eventually_forall_of_forall_eventually fun t ht => ?_
    have hc : Continuous fun z : ℂ × ℂ => (q.reverse.map (evalRingHom z.2)).eval z.1 :=
      (CurveFundamentalGroupGenerators.In.in_cont q.reverse).comp continuous_swap
    refine (hc.tendsto (0, t)).eventually_ne fun h0 => hr2 ⟨t, ?_, by simpa using ht⟩
    rw [← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_reverse] at h0
    exact h0
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine ⟨r, ε⁻¹, hr1, fun u t hu ht h0 => ?_⟩
  have hu0 : 0 < ‖u‖ := (inv_pos.2 hε).trans hu
  have hne : u ≠ 0 := norm_pos_iff.1 hu0
  let _ : Invertible u := invertibleOfNonzero hne
  have h1 := eval₂_reverse_mul_pow (evalRingHom t) u q
  rw [h0, mul_eq_zero] at h1
  refine hb u⁻¹ ?_ t (by simpa using ht) ?_
  · rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_of_inv_lt₀ hε hu
  · rw [eval_map]
    exact h1.resolve_right (pow_ne_zero _ hne)

theorem in_swap (p : ℂ[X][X]) (u t : ℂ) :
    (Bivariate.swap p).eval₂ (evalRingHom t) u = p.eval₂ (evalRingHom u) t := by
  have h : ∀ (p : ℂ[X][X]) (u t : ℂ), p.eval₂ (evalRingHom u) t = aevalAeval u t p := fun p u t => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [eval₂_add, map_add, hp, hq]
    | monomial n a => simp [← C_mul_X_pow_eq_monomial]
  rw [h, h, Bivariate.aevalAeval_swap]

theorem in_circ (p : ℂ[X][X]) (hp : p ≠ 0) (M : ℝ) : ∃ r T : ℝ, M < r ∧ ∀ u t : ℂ, T < ‖u‖ → ‖t‖ = r →
    p.eval₂ (evalRingHom u) t ≠ 0 := by
  obtain ⟨r, T, h1, h2⟩ := exists_circle_eval2_ne_zero (Bivariate.swap p) ((map_ne_zero_iff _ Bivariate.swap.injective).2 hp) M
  exact ⟨r, T, h1, fun u t a b => in_swap p u t ▸ h2 u t a b⟩

variable {L : Type} [Field L] [Algebra ℂ L] (R : Subalgebra ℂ L) (x : R)

theorem in_rel (hi : ∀ f : R, ∃ q : ℂ[X][X], q.Monic ∧ CurveFundamentalGroupGenerators.ev x f q = 0) (a b : R) (hb : b ≠ 0) :
    ∃ p : ℂ[X][X], p ≠ 0 ∧ ∀ P : R →ₐ[ℂ] ℂ, P b ≠ 0 → p.eval₂ (evalRingHom (P x)) (P a / P b) = 0 := by
  let j : ℂ[X] →+* R := (aeval x : ℂ[X] →ₐ[ℂ] R).toRingHom
  let i : R →+* L := R.val.toRingHom
  let _ : Algebra ℂ[X] L := (i.comp j).toAlgebra
  have hal : ∀ f : R, IsAlgebraic ℂ[X] (f : L) := fun f => by
    obtain ⟨q, hq, h0⟩ := hi f
    refine ⟨q, hq.ne_zero, ?_⟩
    have := hom_eval₂ q j i f
    rw [show q.eval₂ j f = 0 from h0, map_zero] at this
    exact this.symm
  obtain ⟨p, hp, h0⟩ := (hal a).mul (IsAlgebraic.inv_iff.2 (hal b))
  have hb' : (b : L) ≠ 0 := fun h => hb (Subtype.ext h)
  have h1 : (p.map j).eval₂ i ((a : L) * (b : L)⁻¹) = 0 := by rw [eval₂_map]; exact h0
  have h2 := scaleRoots_eval₂_mul (p := p.map j) i ((a : L) * (b : L)⁻¹) b
  have e : i b * ((a : L) * (b : L)⁻¹) = i a := by
    show (b : L) * _ = (a : L)
    field_simp
  rw [h1, mul_zero, e, eval₂_at_apply] at h2
  have h3 : ((p.map j).scaleRoots b).eval a = 0 := Subtype.ext h2
  refine ⟨p, hp, fun P hP => ?_⟩
  have h4 := scaleRoots_eval₂_mul (p := p.map j) (P : R →+* ℂ) (P a / P b) b
  have e' : (P : R →+* ℂ) b * (P a / P b) = (P : R →+* ℂ) a := by
    show P b * _ = P a
    field_simp
  rw [e', eval₂_at_apply, h3, map_zero, eval₂_map] at h4
  have h5 := (mul_eq_zero.1 h4.symm).resolve_left (pow_ne_zero _ hP)
  rw [← h5]
  congr 1
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp [j]
  · simp [j]

def AvoidsLargeCircles : Prop := ∀ a b : R, b ≠ 0 → ∀ M : ℝ, ∃ r T : ℝ, M < r ∧
  ∀ P : R →ₐ[ℂ] ℂ, T < ‖P x‖ → ‖P a‖ ≠ r * ‖P b‖

theorem avoidsLargeCircles_of_algebraic (hi : ∀ f : R, ∃ q : ℂ[X][X], q.Monic ∧ CurveFundamentalGroupGenerators.ev x f q = 0)
    (hr : ∀ f : R, {u : ℂ | ∃ P : R →ₐ[ℂ] ℂ, P x = u ∧ P f = 0}.Infinite → f = 0) : AvoidsLargeCircles R x := by
  intro a b hb M
  obtain ⟨p, hp, h0⟩ := in_rel R x hi a b hb
  obtain ⟨r, T, h1, h2⟩ := in_circ p hp M
  have hfin : {u : ℂ | ∃ P : R →ₐ[ℂ] ℂ, P x = u ∧ P b = 0}.Finite := Set.not_infinite.1 fun h => hb (hr b h)
  obtain ⟨T', hT'⟩ := (hfin.image fun u : ℂ => ‖u‖).bddAbove
  refine ⟨r, max T T', h1, fun P hP h => ?_⟩
  have hPb : P b ≠ 0 := fun h3 =>
    absurd (hT' ⟨P x, ⟨P, rfl, h3⟩, rfl⟩) (not_le.2 ((le_max_right _ _).trans_lt hP))
  refine h2 (P x) (P a / P b) ((le_max_left _ _).trans_lt hP) ?_ (h0 P hPb)
  rw [norm_div, h, mul_div_assoc, div_self (norm_ne_zero_iff.2 hPb), mul_one]

end AbsoluteGrothendieck.PuncturedLineGroup.In
