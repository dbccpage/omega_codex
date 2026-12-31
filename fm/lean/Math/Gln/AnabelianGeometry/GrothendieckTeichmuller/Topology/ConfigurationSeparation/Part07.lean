import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSeparation.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace ConvexSeparation

theorem norm_exp_two_pi_I_mul_int (s : unitInterval) (k : ℤ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (s : ℝ) * (k : ℂ))‖ = 1 := by
  have : 2 * Real.pi * Complex.I * (s : ℝ) * (k : ℂ) = ((2 * Real.pi * (s : ℝ) * k : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem convex_combination_ne_zero_of_disc {m d1 d2 : ℂ} {r t : ℝ} (hr : 0 < r) (hm : ‖m‖ = r) (h1 : ‖d1 - m‖ ≤ r / 2)
    (h2 : ‖d2 - m‖ ≤ r / 2) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (1 - (t : ℂ)) * d1 + (t : ℂ) * d2 ≠ 0 := by
  intro h
  have e : m = -((1 - (t : ℂ)) * (d1 - m) + (t : ℂ) * (d2 - m)) := by
    linear_combination h
  have : ‖m‖ ≤ r / 2 := by
    rw [e, norm_neg]
    calc ‖(1 - (t : ℂ)) * (d1 - m) + (t : ℂ) * (d2 - m)‖
        ≤ ‖(1 - (t : ℂ)) * (d1 - m)‖ + ‖(t : ℂ) * (d2 - m)‖ := norm_add_le _ _
      _ = (1 - t) * ‖d1 - m‖ + t * ‖d2 - m‖ := by
          rw [norm_mul, norm_mul]
          have a : ‖(1 - (t : ℂ))‖ = 1 - t := by
            rw [show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (by linarith)]
          rw [a, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t0]
      _ ≤ (1 - t) * (r / 2) + t * (r / 2) := by
          gcongr
      _ = r / 2 := by ring
  linarith

end ConvexSeparation

theorem ConvexSeparation.main : WindingAndOrder.S5 := by
  intro I _ b e γ μ hγ hμ
  apply cls_hom
  let f : unitInterval × unitInterval → (I → ℂ) := fun p i =>
    (1 - ((p.1 : ℝ) : ℂ)) * (γ p.2).1 i + ((p.1 : ℝ) : ℂ) * (μ p.2).1 i
  have hinj : ∀ p, Function.Injective (f p) := by
    intro p i j hij
    by_contra hne
    have hb : b.1 i - b.1 j ≠ 0 := sub_ne_zero.2 (fun h => hne (b.2 h))
    have hr : 0 < ‖b.1 i - b.1 j‖ := norm_pos_iff.2 hb
    have hm : ‖(b.1 i - b.1 j) * Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℝ) * (e i j : ℂ))‖
        = ‖b.1 i - b.1 j‖ := by rw [norm_mul, ConvexSeparation.norm_exp_two_pi_I_mul_int, mul_one]
    apply ConvexSeparation.convex_combination_ne_zero_of_disc hr hm (hγ i j p.2) (hμ i j p.2) p.1.2.1 p.1.2.2
    simp only [f] at hij
    linear_combination hij
  have hcont : Continuous f := by
    apply continuous_pi
    intro i
    have cγ : Continuous fun p : unitInterval × unitInterval => (γ p.2).1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp (γ.continuous.comp continuous_snd))
    have cμ : Continuous fun p : unitInterval × unitInterval => (μ p.2).1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp (μ.continuous.comp continuous_snd))
    have ct : Continuous fun p : unitInterval × unitInterval => (((p.1 : ℝ)) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    exact ((continuous_const.sub ct).mul cγ).add (ct.mul cμ)
  refine ⟨{
    toFun := fun p => ⟨f p, hinj p⟩
    continuous_toFun := hcont.subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro s
    apply Subtype.ext
    funext i
    simp [f]
  · intro s
    apply Subtype.ext
    funext i
    simp [f]
  · intro t x hx
    apply Subtype.ext
    funext i
    rcases hx with rfl | hx
    · simp [f]; ring
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      simp [f]; ring
