import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace WindingContinuity

theorem disc (c d : ℂ) (h : ‖d‖ < ‖c‖) : ∃ θ : C(unitInterval, ℂ),
    (∀ s : unitInterval, c + Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) * d = Complex.exp (θ s)) ∧
    θ 1 - θ 0 = 0 := by
  have hc0 : 0 < ‖c‖ := lt_of_le_of_lt (norm_nonneg _) h
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  have hs : ∀ s : unitInterval,
      1 + Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) * (d / c) ∈ Complex.slitPlane := by
    intro s
    apply Complex.mem_slitPlane_of_norm_lt_one
    have : ‖Complex.exp (2 * Real.pi * Complex.I * (s : ℝ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [norm_mul, this, one_mul, norm_div, div_lt_one hc0]
    exact h
  refine ⟨⟨fun s => Complex.log c +
    Complex.log (1 + Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) * (d / c)),
    continuous_const.add (Continuous.clog (by fun_prop) hs)⟩, fun s => ?_, ?_⟩
  · rw [ContinuousMap.coe_mk, Complex.exp_add, Complex.exp_log hc,
      Complex.exp_log (Complex.slitPlane_ne_zero (hs s))]
    field_simp
  · simp

theorem lift {I : Type} {A : Set I} {b : PlaneConfiguration I} {γ : Path b b} (h : Turn A γ) {i j : I}
    (hij : i ≠ j) : ∃ θ : C(unitInterval, ℂ),
    (∀ s, (γ s).1 i - (γ s).1 j = Complex.exp (θ s)) ∧
    θ 1 - θ 0 = 2 * Real.pi * Complex.I * (cnt [A] 1 i j : ℤ) := by
  obtain ⟨z, r, h1, h2, h3⟩ := h
  have hb : b.1 i - b.1 j ≠ 0 := sub_ne_zero.2 fun e => hij (b.2 e)
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
  · refine ⟨⟨fun s => Complex.log (b.1 i - b.1 j) + 2 * Real.pi * Complex.I * (s : ℝ),
      by fun_prop⟩, fun s => ?_, by simp [cnt, hi, hj]⟩
    rw [ContinuousMap.coe_mk, Complex.exp_add, Complex.exp_log hb, (h3 s).1 i hi, (h3 s).1 j hj]
    ring
  · obtain ⟨θ, e, e'⟩ := disc (z - b.1 j) (b.1 i - z)
      (by rw [norm_sub_rev z]; exact (h1 i hi).trans (h2 j hj))
    refine ⟨θ, fun s => ?_, by simp [cnt, hj, e']⟩
    rw [← e, (h3 s).1 i hi, (h3 s).2 j hj]; ring
  · obtain ⟨θ, e, e'⟩ := disc (b.1 i - z) (z - b.1 j)
      (by rw [norm_sub_rev z]; exact (h1 j hj).trans (h2 i hi))
    refine ⟨θ, fun s => ?_, by simp [cnt, hi, e']⟩
    rw [← e, (h3 s).2 i hi, (h3 s).1 j hj]; ring
  · refine ⟨ContinuousMap.const _ (Complex.log (b.1 i - b.1 j)), fun s => ?_, by simp [cnt, hi]⟩
    rw [ContinuousMap.const_apply, Complex.exp_log hb, (h3 s).2 i hi, (h3 s).2 j hj]

theorem cont {I : Type} (i j k l : I) (hkl : k ≠ l) :
    Continuous fun a : PlaneConfiguration I => (a.1 i - a.1 j) / (a.1 k - a.1 l) := by
  have c : ∀ i, Continuous fun a : PlaneConfiguration I => a.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  exact ((c i).sub (c j)).div ((c k).sub (c l)) fun a => sub_ne_zero.2 fun e => hkl (a.2 e)

end WindingContinuity

theorem WindingContinuity.main (h1 : P1.All) (nf : ContinuousNormalForm) (wa : WindingAndOrder.WDa) (wb : WindingAndOrder.WDb) : WindingAndOrder.WDc := by
  intro I _ i j k l hij hkl
  have hc := WindingContinuity.cont i j k l hkl
  have h0 : ∀ a : PlaneConfiguration I, (a.1 i - a.1 j) / (a.1 k - a.1 l) ≠ 0 := fun a =>
    div_ne_zero (sub_ne_zero.2 fun e => hij (a.2 e)) (sub_ne_zero.2 fun e => hkl (a.2 e))
  refine ⟨?_, fun w hw => ⟨fun w' a hw' p hp => ?_, ?_⟩⟩
  · have hs : ∀ a b : PlaneConfiguration I, (affineSetoid I).r a b →
        (a.1 i - a.1 j) / (a.1 k - a.1 l) = (b.1 i - b.1 j) / (b.1 k - b.1 l) := by
      rintro a b ⟨c, d, h, e⟩
      rw [e, e, e, e, ← mul_div_mul_left _ _ h]
      congr 1 <;> ring
    obtain ⟨w, hw⟩ := wa (M I) ⟨Quotient.lift (s := affineSetoid I) _ hs, hc.quotient_lift hs⟩
      (by rintro ⟨a⟩; exact h0 a)
    refine ⟨w, fun x γ θ n e e' => ?_⟩
    change w (profinitePathMap mk (cls γ)) = _
    rw [gmap_cls_eq_cls_map]
    exact hw _ _ θ n e e'
  · obtain ⟨ν, hν⟩ := nf I i j hij
    have e : mk.comp ν = ContinuousMap.id (M I) := ContinuousMap.ext fun a => (hν a).1
    have e' : profinitePathMap mk (profinitePathMap ν p) = p := by rw [← profinitePathMap_comp, e, gmap_id_apply]
    have := (wb (PlaneConfiguration I) ⟨_, hc⟩ h0).1 _ _ (ν a) hw hw' (profinitePathMap ν p)
      (mem_Pi.2 (P.map ν (mem_Pi.1 hp)))
    rw [← e']
    exact this
  · rintro A a _ ⟨b, γ, hγ, t, -, rfl⟩
    rw [map_mul, map_mul, map_inv, h1.zh.1 (w t), mul_inv_cancel_right]
    obtain ⟨θ, e, e'⟩ := WindingContinuity.lift hγ hij
    obtain ⟨η, f, f'⟩ := WindingContinuity.lift hγ hkl
    refine hw b γ (θ - η) _ (fun s => ?_) ?_
    · rw [ContinuousMap.sub_apply, Complex.exp_sub, ← e, ← f]
    · rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply]
      push_cast
      linear_combination e' - f'

end PadicSections.GrothendieckTeichmullerTheory
