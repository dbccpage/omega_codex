import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.NullValueDependence

open Complex Matrix Filter Topology
namespace MumfordTateTateForms.LG.LevelRing.C
variable {ι : Type} [Fintype ι] {g : ℕ}

theorem flat (θ : ι → (Fin g → ℂ) → ℂ) (d : ∀ i, Differentiable ℂ (θ i)) (nz : ∀ z, ∃ i, θ i z ≠ 0)
    (add : ∀ i j, ∃ c : ι × ι × ι × ι → ℂ, ∀ z w, θ i (z + w) * θ j (z - w) = ∑ s, c s * (θ s.1 z * θ s.2.1 z * (θ s.2.2.1 w * θ s.2.2.2 w)))
    (z v) (c : ℂ) (h : ∀ i, fderiv ℂ (θ i) z v = c * θ i z) : ∀ᶠ t : ℂ in 𝓝 0, ∃ a, ∀ i, θ i (t • v) = a * θ i 0 := by
  have D : ∀ i (u w : Fin g → ℂ) (t₀ : ℂ), HasDerivAt (fun t : ℂ => θ i (u + t • v + w)) (fderiv ℂ (θ i) (u + t₀ • v + w) v) t₀ := fun i u w t₀ => by
    have := (d i (u + t₀ • v + w)).hasFDerivAt.comp_hasDerivAt t₀ ((((hasDerivAt_id t₀).smul_const v).const_add u).add_const w)
    simpa [Function.comp_def] using this
  have d0 : ∀ i, HasDerivAt (fun t : ℂ => θ i (z + t • v)) (c * θ i z) 0 := fun i => by simpa [h] using D i z 0 0
  have all : ∀ u, ∃ c', ∀ i, fderiv ℂ (θ i) u v = c' * θ i u := fun u => by
    obtain ⟨w, rfl⟩ : ∃ w, u = z + w := ⟨u - z, by abel⟩
    obtain ⟨j, hj⟩ := nz (z + -w)
    refine ⟨2 * c - fderiv ℂ (θ j) (z + -w) v / θ j (z + -w), fun i => ?_⟩
    obtain ⟨κ, R⟩ := add i j
    have a := (D i z w 0).fun_mul (D j z (-w) 0)
    have b := HasDerivAt.fun_sum (u := Finset.univ) fun (s : ι × ι × ι × ι) _ =>
      (((d0 s.1).fun_mul (d0 s.2.1)).mul_const (θ s.2.2.1 w * θ s.2.2.2 w)).const_mul (κ s)
    simp only [← R, sub_eq_add_neg] at b
    have e := a.unique b
    have e' := congrArg (2 * c * ·) (R z w)
    simp only [zero_smul, add_zero, sub_eq_add_neg, Finset.mul_sum] at e e'
    have t := e.trans ((Finset.sum_congr rfl fun h _ => by ring).trans e'.symm)
    field_simp
    linear_combination t
  have D1 : ∀ i (t₀ : ℂ), HasDerivAt (fun t : ℂ => θ i (t • v)) (fderiv ℂ (θ i) (t₀ • v) v) t₀ := fun i t₀ => by simpa using D i 0 0 t₀
  obtain ⟨o, ho⟩ := nz 0
  obtain ⟨ε, e0, hε⟩ := Metric.eventually_nhds_iff_ball.1 ((D1 o 0).continuousAt.eventually_ne (y := 0) (by simpa using ho))
  filter_upwards [Metric.ball_mem_nhds 0 e0] with t ht
  refine ⟨θ o (t • v) / θ o 0, fun i => ?_⟩
  have q : ∀ t ∈ Metric.ball (0 : ℂ) ε, HasDerivAt (fun t : ℂ => θ i (t • v) / θ o (t • v)) 0 t := fun t ht => by
    obtain ⟨c', k⟩ := all (t • v)
    convert (D1 i t).fun_div (D1 o t) (hε t ht) using 1
    rw [k, k]; ring
  have := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) ε).isPreconnected
    (fun t ht => (q t ht).differentiableAt.differentiableWithinAt) (fun t ht => (q t ht).deriv) ht (Metric.mem_ball_self e0)
  simp only [zero_smul] at this
  rw [div_eq_div_iff (hε t ht) ho] at this
  field_simp
  linear_combination this

theorem zero_of_int {x : ℝ} (h : ∀ᶠ t : ℝ in 𝓝 0, ∃ m : ℤ, t * x = m) : x = 0 := by
  have a : ∀ᶠ t : ℝ in 𝓝 0, |t * x| < 1 := ContinuousAt.eventually_lt (f := fun t : ℝ => |t * x|) (by fun_prop) continuousAt_const (by simp)
  obtain ⟨t, ⟨⟨m, hm⟩, h1⟩, h0⟩ := (((h.and a).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  rw [hm] at h1
  have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [this, Int.cast_zero] at hm
  exact (mul_eq_zero.1 hm).resolve_left h0

theorem dehom {κ τ α : Type} [Finite κ] (e : κ ≃ Option τ) (Q : MP κ ℂ) (hQ : Q ≠ 0) (f : α → Option τ → ℂ)
    (h : ∀ (z) (a : ℂ), MvPolynomial.eval (fun k => a * f z (e k)) Q = 0) :
    ∃ Q' : MP τ ℂ, Q' ≠ 0 ∧ ∀ z, f z none ≠ 0 → MvPolynomial.eval (fun s => f z (some s) / f z none) Q' = 0 := by
  obtain ⟨p, hp⟩ : ∃ p, MvPolynomial.eval p (MvPolynomial.X (e.symm none) * Q) ≠ 0 := by
    by_contra! z
    exact mul_ne_zero (MvPolynomial.X_ne_zero _) hQ (MvPolynomial.funext fun p => by rw [z, map_zero])
  rw [map_mul, MvPolynomial.eval_X] at hp
  let Q' : MP τ ℂ := MvPolynomial.aeval (fun k => MvPolynomial.C (p (e.symm none)) * (e k).elim 1 MvPolynomial.X) Q
  have ev : ∀ y : Option τ → ℂ, y none ≠ 0 → MvPolynomial.eval (fun s => y (some s) / y none) Q' =
      MvPolynomial.eval (fun k => p (e.symm none) / y none * y (e k)) Q := fun y hy => by
    simp only [← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe, Q']
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext k
    cases e k <;> simp <;> field_simp
  refine ⟨Q', fun z => ?_, fun z hz => (ev _ hz).trans (h z _)⟩
  have := ev (p ∘ e.symm) (left_ne_zero_of_mul hp)
  simp only [z, map_zero, Function.comp, div_self (left_ne_zero_of_mul hp), one_mul, Equiv.symm_apply_apply] at this
  exact right_ne_zero_of_mul hp this.symm

theorem spread {H : Type} [Fintype H] [DecidableEq ι] (κ : H → ℂ) (μ : H → ι × ι × ι × ι) (f : ι → ι → ι → ι → ℂ) :
    ∑ r, ∑ s, ∑ t, ∑ u, (∑ h with μ h = (r, s, t, u), κ h) * f r s t u = ∑ h, κ h * f (μ h).1 (μ h).2.1 (μ h).2.2.1 (μ h).2.2.2 := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := μ)]
  simp only [Fintype.sum_prod_type, Finset.sum_mul]
  iterate 4 refine Finset.sum_congr rfl fun _ _ => ?_
  exact Finset.sum_congr rfl fun h k => by rw [(Finset.mem_filter.1 k).2]

end MumfordTateTateForms.LG.LevelRing.C
