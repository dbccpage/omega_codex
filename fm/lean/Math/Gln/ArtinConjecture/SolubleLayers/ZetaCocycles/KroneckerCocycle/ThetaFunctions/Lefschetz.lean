import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctions.Heisenberg
noncomputable section
open Matrix Filter Topology Set MeasureTheory Module
open scoped Real ComplexOrder ComplexConjugate
namespace ArtinSoluble.Z.K.Th
variable {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {H H' H'' : Matrix J J ℂ} {θ θ' f : (J → ℂ) → ℂ} {a b z w : J → ℂ}

theorem move (h : IsPol L H) (hθ : θ ∈ theta L H) (a z : J → ℂ) :
    ∃ g, Differentiable ℂ g ∧ g z ≠ 0 ∧ (fun x => θ (x + a) * g x) ∈ theta L (2 • H) := by
  obtain ⟨G, hG, G0⟩ := exists_ne_zero h (z + -a)
  refine ⟨shift H a 1 * shift H (-a) G,
    .mul (fun x => (analytic_shift (f := 1) (fun _ => analyticAt_const) x).differentiableAt) (diff_shift hG _),
    by simpa [shift_eq_zero] using G0, ?_⟩
  rw [two_smul]
  convert square_mem (L := L) h.pos.1 hθ.1 hG.1 (fun b hb => ⟨1, by simp [hθ.2 b hb, hG.2 b hb]⟩) a using 1
  ext x; simp only [Pi.mul_apply, shift_apply, Pi.one_apply]; ring

theorem mem_of_zeros (h : IsPol L H) (e : ∀ θ ∈ theta L H, ∀ x, θ x = 0 → θ (x + a) = 0) : a ∈ L := by
  choose t ht t0 using exists_ne_zero h
  obtain ⟨g, hg⟩ : ∃ g : (J → ℂ) → ℂ, ∀ θ ∈ theta L H, ∀ x, shift H a θ x = g x * θ x := by
    refine ⟨fun x => shift H a (t x) x / t x x, fun θ hθ x => ?_⟩
    have := e _ (sub_mem hθ (Submodule.smul_mem _ (θ x / t x x) (ht x))) x (by simp [t0])
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at this
    simp only [shift_apply, this]; ring
  have hd : Differentiable ℂ g := fun x =>
    ((analytic_shift (H := H) (a := a) (ht x).1 x).div ((ht x).1 x) (t0 x)).differentiableAt.congr_of_eventuallyEq <| by
      filter_upwards [((ht x).1 x).continuousAt.eventually_ne (t0 x)] with y hy
      simp [hg _ (ht x), hy]
  obtain ⟨x₀, hb⟩ := exists_max h.lat hd.continuous.norm fun x b hb => by
    have p (y) : ‖normalisedValue H (t x) (y + b)‖ = ‖normalisedValue H (t x) y‖ := by rw [← norm_normalisedValue_shift h.pos.1, (ht x).2 b hb]
    have k (y) : ‖g y‖ * ‖normalisedValue H (t x) y‖ = ‖normalisedValue H (t x) (y + a)‖ := by
      rw [← norm_normalisedValue_shift h.pos.1, ← norm_mul, normalisedValue, normalisedValue, hg _ (ht x), mul_left_comm]
    have := k (x + b)
    rw [add_right_comm, p, p, ← k] at this
    exact mul_right_cancel₀ (by simp [normalizedValue_eq_zero_iff, t0]) this
  have hs (θ) (hθ : θ ∈ theta L H) : shift H a θ = g 0 • θ := funext fun x => by
    rw [hg θ hθ, hd.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨_, forall_mem_range.2 hb⟩) x 0]; rfl
  refine mem_lattice_of_heisenbergCommutator_eq_one h fun b hb => ?_
  have := shift_comm (a := a) (b := b) (f := t (b + a)) h.pos.1
  rw [hs _ (shift_mem h.pos.1 (mem_dual.1 hb) (ht _)), ← map_smul, ← hs _ (ht _)] at this
  exact (right_eq_mul₀ (by simp [shift_eq_zero, t0])).1 (congrFun this 0)

theorem separate (h : IsPol L H) (hz : z - w ∉ L) : ∃ θ ∈ theta L (2 • H), θ z ≠ 0 ∧ θ w = 0 := by
  have := mt (mem_of_zeros h) hz
  push Not at this
  obtain ⟨θ, hθ, x, e, e'⟩ := this
  obtain ⟨g, -, g0, m⟩ := move h hθ (x - w) z
  exact ⟨_, m, mul_ne_zero (by rwa [show z + (x - w) = x + (z - w) by abel]) g0, by simp [e]⟩

theorem exists_deriv (h : IsPol L H) (ha : a ≠ 0) : ∃ θ ∈ theta L (2 • H), ∃ x, θ x = 0 ∧ fderiv ℂ θ x a ≠ 0 := by
  by_contra! hn
  obtain ⟨G, hG, G0⟩ := exists_ne_zero (h.nsmul two_ne_zero) 0
  have := h.lat.discrete
  have hl : ∀ᶠ x in 𝓝 (0 : J → ℂ), x ∈ L → x = 0 := by
    have : ∀ᶠ x in 𝓝 (0 : L), x = 0 := by simp
    rw [nhds_induced, eventually_comap] at this
    exact this.mono fun x e hx => congrArg Subtype.val (e ⟨x, hx⟩ rfl)
  have ht : Tendsto (fun t : ℂ => t • a) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (zero_smul _ _)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (ht.eventually (hl.and ((hG.1 0).continuousAt.eventually_ne G0)))
  obtain ⟨s, s0, hs⟩ := NormedField.exists_norm_lt ℂ hr
  rw [← mem_ball_zero_iff] at hs
  obtain ⟨θ, hθ, e, e'⟩ := separate (z := s • a) (w := 0) h fun m =>
    smul_ne_zero (norm_pos_iff.1 s0) ha ((hb s hs).1 (by simpa using m))
  have D {f} (hf : f ∈ theta L (2 • H)) (t : ℂ) : HasDerivAt (fun t => f (t • a)) (fderiv ℂ f (t • a) a) t :=
    (diff hf _).hasFDerivAt.comp_hasDerivAt t (by simpa using (hasDerivAt_id t).smul_const a)
  have k (t) (ht : t ∈ Metric.ball (0 : ℂ) r) : HasDerivAt (fun t => θ (t • a) / G (t • a)) 0 t := by
    refine ((D hθ t).fun_div (D hG t) (hb t ht).2).congr_deriv (div_eq_zero_iff.2 (.inl ?_))
    have := hn _ (sub_mem (Submodule.smul_mem _ (G (t • a)) hθ) (Submodule.smul_mem _ (θ (t • a)) hG)) (t • a)
      (by simp [mul_comm])
    rw [(((diff hθ _).hasFDerivAt.const_smul _).sub ((diff hG _).hasFDerivAt.const_smul _)).fderiv] at this
    rw [mul_comm]; exact this
  have := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    (fun t ht => (k t ht).differentiableAt.differentiableWithinAt) (fun t ht => (k t ht).deriv) hs (Metric.mem_ball_self hr)
  simp [e, e', (hb s hs).2] at this

theorem tangent (h : IsPol L H) (z : J → ℂ) (l : (J → ℂ) →L[ℂ] ℂ) : ∃ θ ∈ theta L (4 • H), θ z = 0 ∧ fderiv ℂ θ z = l := by
  let S : Submodule ℂ (Dual ℂ (J → ℂ)) :=
    { carrier := {l | ∃ θ ∈ theta L (4 • H), θ z = 0 ∧ (fderiv ℂ θ z).toLinearMap = l}
      zero_mem' := ⟨0, zero_mem _, rfl, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, a0, rfl⟩ ⟨b, hb, b0, rfl⟩
        exact ⟨_, add_mem ha hb, by simp [a0, b0], by rw [fderiv_add (diff ha _) (diff hb _)]; rfl⟩
      smul_mem' := by
        rintro c _ ⟨a, ha, a0, rfl⟩
        exact ⟨_, Submodule.smul_mem _ c ha, by simp [a0], by rw [fderiv_const_smul (diff ha _)]; rfl⟩ }
  have : Submodule.span ℂ (S : Set (Dual ℂ (J → ℂ))) = ⊤ := Submodule.span_eq_top_of_ne_zero fun v hv => by
    obtain ⟨θ, hθ, x, e, e'⟩ := exists_deriv h hv
    obtain ⟨g, hg, g0, m⟩ := move (h.nsmul two_ne_zero) hθ (x - z) z
    rw [smul_smul] at m
    refine ⟨_, ⟨_, m, by simp [e], rfl⟩, ?_⟩
    have := diff hθ
    rw [fderiv_fun_mul (by fun_prop) (hg z), fderiv_comp_add_right]
    simp [e, e', g0]
  obtain ⟨θ, hθ, e, e'⟩ : l.toLinearMap ∈ S := by rw [← S.span_eq, this]; trivial
  exact ⟨θ, hθ, e, ContinuousLinearMap.coe_injective e'⟩

end ArtinSoluble.Z.K.Th
