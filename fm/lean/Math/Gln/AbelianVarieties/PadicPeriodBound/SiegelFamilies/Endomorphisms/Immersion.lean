import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.FourTermRelation

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace B
variable {g : ℕ} {Ω W : Mat ℂ g}

theorem sieg_near (h : Sieg Ω) : ∀ᶠ u in 𝓝 Ω, u.IsSymm → Sieg u := by
  obtain ⟨H, h1, h2⟩ := h.exists_reg
  have c : Continuous fun u : Mat ℂ g => 2 * H * nm (u - Ω) := by unfold nm; fun_prop
  filter_upwards [c.continuousAt.eventually_lt (x₀ := Ω) (continuousAt_const (y := (1 : ℝ))) (by simp [nm])] with u hu s
  have r := h2.near (by linarith) hu.le
  refine ⟨s, PosDef.of_dotProduct_mulVec_pos (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact s.map _) fun v hv => ?_⟩
  have p : 0 < v ⬝ᵥ v := by simpa using dotProduct_star_self_pos_iff.2 hv
  exact (mul_pos_iff_of_pos_left (by linarith)).1 (p.trans_le (r v))

theorem line_near (h : Sieg Ω) (hW : W.IsSymm) : ∀ᶠ t : ℂ in 𝓝 0, Sieg (Ω + t • W) := by
  have c : Continuous fun t : ℂ => Ω + t • W := by fun_prop
  exact ((c.tendsto' 0 Ω (by simp)).eventually (sieg_near h)).mono fun t ht => ht (h.1.add (hW.smul t))

theorem diff_line {t : ℂ} (h : Sieg (Ω + t • W)) (β x) : DifferentiableAt ℂ (fun t : ℂ => X0 (Ω + t • W) β x) t := by
  obtain ⟨H, h1, h2⟩ := h.exists_reg
  exact ((thetaSeries_differentiableAt (by linarith) h2 (x + ch β)).comp t (f := fun t : ℂ => fun i j => Ω i j + t * W i j) (by fun_prop)).const_mul _

theorem cont_deriv {Y : Type} [TopologicalSpace Y] (F : Y → ℂ → ℂ) (h : ∀ᶠ t in 𝓝 0, ∀ y, DifferentiableAt ℂ (F y) t ∧
    ContinuousAt (fun q : Y × ℂ => F q.1 q.2) (y, t)) : Continuous fun y => deriv (F y) 0 := by
  obtain ⟨r, r0, hr⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  refine continuous_iff_continuousAt.2 fun y => Metric.tendsto_nhds.2 fun ε e0 => ?_
  have a : ∀ᶠ y' in 𝓝 y, ∀ t ∈ Metric.sphere (0 : ℂ) r, ‖F y' t - F y t‖ ≤ ε / 2 * r :=
    (isCompact_sphere 0 r).eventually_forall_of_forall_eventually fun t ht => by
      have k := hr (Metric.sphere_subset_closedBall ht) y
      exact ((k.2.sub (k.1.continuousAt.comp (f := Prod.snd) (x := (y, t)) continuousAt_snd)).norm.eventually_lt continuousAt_const
        (by simp; positivity)).mono fun _ h => h.le
  filter_upwards [a] with y' hy
  have z := hr (Metric.mem_closedBall_self r0.le)
  have b := norm_deriv_le_of_forall_mem_sphere_norm_le (f := fun t => F y' t - F y t) r0 (DifferentiableOn.diffContOnCl (by
    rw [closure_ball _ r0.ne']
    exact fun t ht => ((hr ht y').1.sub (hr ht y).1).differentiableWithinAt)) hy
  rw [deriv_fun_sub (z y').1 (z y).1, mul_div_cancel_right₀ _ r0.ne'] at b
  rw [dist_eq_norm]; linarith

theorem imm_all (hF : Facts g) (hR : RieRow) (hP : SupRow) (s : Sieg Ω) (hW : W.IsSymm) {c : ℂ}
    (h : ∀ β, deriv (fun t : ℂ => nul (Ω + t • W) β) 0 = c * nul Ω β) (x) :
    ∀ β, deriv (fun t : ℂ => X0 (Ω + t • W) β x) 0 = c * X0 Ω β x := by
  have N := line_near s hW
  have D := fun β x => (diff_line N.self_of_nhds β x).hasDerivAt
  simp only [← X0_zero] at h
  refine dyadic (P := {x | ∀ β, deriv (fun t : ℂ => X0 (Ω + t • W) β x) 0 = c * X0 Ω β x}) ?_ (fun l β => ?_) (fun x hx => ?_) x
  · rw [Set.setOf_forall]
    refine isClosed_iInter fun β => isClosed_eq (cont_deriv (fun x t => X0 (Ω + t • W) β x) (N.mono fun t ht y => ⟨diff_line ht β y, ?_⟩))
      (continuous_const.mul (continuous_thetaChar s β))
    exact (cont2 ht β y).comp (f := fun q : Vr g × ℂ => (Ω + q.2 • W, q.1)) (x := (y, t)) (by fun_prop)
  · have p : ∀ u, Sieg u → X0 u β (zr (4 • l)) = X0 u β 0 := fun u su => by
      have := per4 hF su β 0 l
      rwa [zero_add, RealAlternatingForm, zero_dotProduct, zero_div, expTwoPiI_zero, one_mul] at this
    rw [p Ω s, ← h]
    exact EventuallyEq.deriv_eq (N.mono fun t ht => p _ ht)
  · have hh : hd (fun _ => x) = ![x + x, 0, 0, 0] := by
      funext k; fin_cases k <;> simp [hd] <;> module
    have Q : ∀ i j δ, j = i + δ + δ → deriv (fun t : ℂ => X0 (Ω + t • W) i x) 0 * X0 Ω j x ^ 3 +
        3 * X0 Ω i x * X0 Ω j x ^ 2 * deriv (fun t : ℂ => X0 (Ω + t • W) j x) 0 = 4 * c * (X0 Ω i x * X0 Ω j x ^ 3) := fun i j δ e => by
      obtain ⟨κ, μ, R⟩ := rieCh hF hR ![i, j, j, j] ⟨i + j + δ, by simp [e]; abel⟩
      have R' := fun u su => R u su fun _ => x
      simp only [hh, Fin.prod_univ_four, cons_val] at R'
      have d1 := (((D i x).fun_mul (D j x)).fun_mul (D j x)).fun_mul (D j x)
      have d2 := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        ((((D (μ k 0) (x + x)).fun_mul (D (μ k 1) 0)).fun_mul (D (μ k 2) 0)).fun_mul (D (μ k 3) 0)).const_mul (κ k)
      have q := d1.unique (d2.congr_of_eventuallyEq (N.mono fun t ht => R' _ ht))
      simp only [zero_smul, add_zero, h, hx _] at q
      have r := congrArg (4 * c * ·) (R' Ω s)
      simp only [Finset.mul_sum] at r
      have t := q.trans ((Finset.sum_congr rfl fun k _ => by ring).trans r.symm)
      linear_combination t
    intro β
    obtain ⟨δ, hδ⟩ := (hP g Ω s x).1 β
    have n : X0 Ω (β + δ + δ) x ^ 3 ≠ 0 := pow_ne_zero 3 hδ
    have q1 := Q β _ δ rfl
    rw [mul_right_cancel₀ n (a := deriv (fun t : ℂ => X0 (Ω + t • W) (β + δ + δ) x) 0) (c := c * X0 Ω (β + δ + δ) x)
      (by linear_combination (1 / 4) * Q (β + δ + δ) (β + δ + δ) 0 (by simp))] at q1
    exact mul_right_cancel₀ n (by linear_combination q1)
end B
open B

theorem immRow_of (hS : Stk) (hR : RieRow) (hP : SupRow) : ImmRow := by
  intro g Ω W c s hW h
  obtain ⟨V, hV, o, z⟩ := eventually_nhds_iff.1 (line_near s hW)
  have := hS.imm g V (fun t => Ω + t • W) c o z (fun i j => by simp only [Matrix.add_apply, Matrix.smul_apply]; fun_prop) hV fun N m _ => by
    simpa only [thetaChar_zero_eq_theta, zero_smul, add_zero] using imm_all (hS.facts g).toFacts hR hP s hW h (rr N m) 0
  ext i j
  simpa using this i j

end MumfordTateTateForms.LG.LevelRing
