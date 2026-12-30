import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopRelations.Part03
noncomputable section
open Polynomial Filter Topology Set
namespace PadicSections.GrothendieckTeichmullerTheory.X

theorem discretePathClass_eq_of_forall_eq {Y : Type} [TopologicalSpace Y] {x y x' y' : Y} (p : Path x y) (q : Path x' y')
    (h : ∀ s, p s = q s) : discretePathClass p = discretePathClass q := by
  obtain rfl : x = x' := by rw [← p.source, h, q.source]
  obtain rfl : y = y' := by rw [← p.target, h, q.target]
  rw [show p = q from Path.ext (funext h)]

theorem xiClauseTwo_holds : Z.xiClauseTwo := fun L Y _ F x y γ δ h1 h2 => by
  let H : γ.toContinuousMap.Homotopy δ.toContinuousMap :=
    ⟨F, fun s => (h2 s).1.symm, fun s => (h2 s).2.symm⟩
  let i : Path (0 : unitInterval) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  have := (L.lib.ta.homotopy_holds _ _ _ _ H 0 1).1 _ ⟨i, rfl⟩
  rw [umap, umap, PathGroupoidUniversalGroup.lift_apply_ucls, PathGroupoidUniversalGroup.lift_apply_ucls, discretePathClass_eq_of_forall_eq (i.map δ.toContinuousMap.continuous) δ fun _ => rfl,
    discretePathClass_eq_of_forall_eq (i.map γ.toContinuousMap.continuous) γ fun _ => rfl, discretePathClass_eq_of_forall_eq (H.evalAt 0) (H.evalAt 1) h1] at this
  exact isConj_iff.2 ⟨_, by rw [← this, mul_inv_cancel_right]⟩

theorem exists_path_ne_zero_norm_le {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ e : Path a b, ∀ s, e s ≠ 0 ∧ (‖e s‖ ≤ ‖a‖ ∨ ‖e s‖ ≤ ‖b‖) := by
  refine ⟨⟨⟨fun s => Complex.exp ((1 - (s : ℝ)) * Complex.log a + (s : ℝ) * Complex.log b),
    by fun_prop⟩, by simp [Complex.exp_log ha], by simp [Complex.exp_log hb]⟩,
    fun s => ⟨Complex.exp_ne_zero _, ?_⟩⟩
  have e : ((1 - (s : ℝ)) * Complex.log a + (s : ℝ) * Complex.log b : ℂ).re =
      (1 - s) * Real.log ‖a‖ + s * Real.log ‖b‖ := by simp [Complex.log_re]
  have s0 := s.2.1
  have s1 := s.2.2
  show ‖Complex.exp _‖ ≤ _ ∨ ‖Complex.exp _‖ ≤ _
  rw [Complex.norm_exp, e, ← Real.le_log_iff_exp_le (norm_pos_iff.2 ha),
    ← Real.le_log_iff_exp_le (norm_pos_iff.2 hb)]
  rcases le_total (Real.log ‖a‖) (Real.log ‖b‖) with k | k
  · right; nlinarith
  · left; nlinarith

section
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} {D : ClosedPlaneData K d f} {ι : K →+* ℂ} {z : ℂ} {ε δ : ℝ}
theorem norm_sub_pow_lt_of_bx (gb : Z.IsGoodBox D ι z ε δ) {u : ℂ × ℂ} (h : Z.MemBoxAtRoot d z ε δ u) : ∀ g ∈ D.Gr, g ≠ X ^ d →
    ‖u.2 - u.1 ^ d‖ < ‖g.eval₂ ι u.1 - u.1 ^ d‖ := fun g hg hn =>
  h.2.trans ((gb.bad _ h.1).2.2.2 g hg hn)
theorem snd_ne_eval_of_mem_box (gb : Z.IsGoodBox D ι z ε δ) {u : ℂ × ℂ} (h : Z.MemBoxAtRoot d z ε δ u) (h0 : Z.fa d u ≠ 0) :
    ∀ g ∈ D.Gr, u.2 ≠ g.eval₂ ι u.1 := fun g hg e => by
  by_cases k : g = X ^ d
  · exact h0 (by simp [Z.fa, e, k, eval₂_pow])
  · have := norm_sub_pow_lt_of_bx gb h g hg k
    rw [e] at this; exact this.false
theorem exists_pl_eq_of_fv_eq_zero (gb : Z.IsGoodBox D ι z ε δ) {u : ℂ × ℂ} (h : Z.MemBoxAtRoot d z ε δ u) (h0 : Z.fa d u ≠ 0) :
    ∀ g ∈ D.SurfaceFormSet, fv ι g u = 0 → ∃ l : D.Pl, g = D.g2 none - D.g2 (some l) ∧
      (u.1 - ι l.1.1) * u.2 = l.1.2.eval₂ ι u.1 := by
  rintro _ ((⟨x, rfl⟩ | ⟨g, rfl⟩) | ⟨m, rfl⟩) e
  · exact ((gb.bad _ h.1).1 x x.2 (sub_eq_zero.1 ((fv_g0_sub D ι x _).symm.trans e))).elim
  · exact (snd_ne_eval_of_mem_box gb h h0 g g.2 (sub_eq_zero.1 ((fv_g1_sub D ι g _).symm.trans e))).elim
  · exact ⟨m, rfl, sub_eq_zero.1 ((fv_g2_sub D ι m _).symm.trans e)⟩
theorem sub_ne_zero_of_norm_sub_lt (gb : Z.IsGoodBox D ι z ε δ) {t : ℂ} (h : ‖t - z‖ < δ) : ∀ l ∈ D.Pl, t - ι l.1 ≠ 0 :=
  fun l hl => sub_ne_zero.2 ((gb.bad t h).1 _ (D.sl l hl).1)
theorem eval_eq_sub_mul_pow_sub_eval {m : K × K[X]} (e : (X - C m.1) * X ^ d - m.2 = f) (t : ℂ) :
    f.eval₂ ι t = (t - ι m.1) * t ^ d - m.2.eval₂ ι t := by
  rw [← e]; simp [eval₂_pow]
theorem X_sub_C_j0_mul_X_pow_sub_eq (D : ClosedPlaneData K d f) : (X - C D.j0.1.1) * X ^ d - D.j0.1.2 = f := by
  linear_combination -D.hj.1
theorem om_mem_fo (D : ClosedPlaneData K d f) : om K d ∈ D.SurfaceFormSet :=
  Or.inl (Or.inr ⟨⟨_, D.mem.2.2.1⟩, (g1_sub_eq_om_iff D _).2 rfl⟩)
end

theorem xiClauseEight_holds : Z.xiClauseEight := fun _ fh K _ ι d f _ _ _ _ _ D z ε δ v v' x y γ γ' gb mv mv' hγ => by
  set g0 := D.g2 none - D.g2 (some D.j0) with hg0
  let c : ℂ → ℂ := fun t => D.j0.1.2.eval₂ ι t / (t - ι D.j0.1.1)
  let ok : ℂ → ℂ → Prop := fun η t =>
    Z.MemBoxAtRoot d z ε δ (t, c t + η) ∧ ∀ g ∈ D.SurfaceFormSet, g ≠ g0 → fv ι g (t, c t + η) ≠ 0
  let Q : Set (ℂ × ℂ) := {w | w.2 ≠ 0 ∧ ∀ η, ‖η‖ ≤ ‖w.2‖ → ok η w.1}
  have hc : ∀ t, ‖t - z‖ < δ → (t - ι D.j0.1.1) * c t = D.j0.1.2.eval₂ ι t := fun t h =>
    mul_div_cancel₀ _ (sub_ne_zero_of_norm_sub_lt gb h _ D.j0.2)
  have hm : ∀ v, Z.IsFibreCircleInBox D ι z ε δ v → ∃ w ∈ Q, w.1 - z ≠ 0 ∧ v = fun s => (w.1, c w.1 + w.2 * unitCirclePoint₂ s) := by
    rintro _ ⟨t, c', η, h0, rfl, hl, hb⟩
    have ht : ‖t - z‖ < δ := (hb c' (by simp)).1
    have e := hl.2.1
    rw [fv_g2_sub] at e
    obtain rfl : c' = c t := mul_left_cancel₀ (sub_ne_zero_of_norm_sub_lt gb ht _ D.j0.2)
      ((sub_eq_zero.1 e).trans (hc t ht).symm)
    refine ⟨(t, η), ⟨h0, fun η' h => ⟨hb _ (by simpa using h),
      fun g hg hn => hl.2.2 g hg hn _ (by simpa using h)⟩⟩, fun k => ?_, rfl⟩
    refine hl.2.2 _ (om_mem_fo D) (g2_sub_ne_om D _).symm (c t) (by simp) ?_
    rw [fv_om_eq_sub_pow]
    refine mul_left_cancel₀ (sub_ne_zero_of_norm_sub_lt gb ht _ D.j0.2) ?_
    have h1 := eval_eq_sub_mul_pow_sub_eval (ι := ι) (X_sub_C_j0_mul_X_pow_sub_eq D) t
    have h2 : f.eval₂ ι t = 0 := by rw [show t = z from sub_eq_zero.1 k]; exact gb.pos.2.2
    linear_combination e + h1 - h2
  have op : ∀ t, t - z ≠ 0 → ‖t - z‖ < δ → ∀ᶠ w : ℂ × ℂ in 𝓝 (0, t), ok w.1 w.2 := by
    intro t h0 ht
    have sl := sub_ne_zero_of_norm_sub_lt gb ht _ D.j0.2
    have h1 := eval_eq_sub_mul_pow_sub_eval (ι := ι) (X_sub_C_j0_mul_X_pow_sub_eq D) t
    have h2 : (t - ι D.j0.1.1) * (c t - t ^ d) = -f.eval₂ ι t := by linear_combination hc t ht + h1
    have bx : Z.MemBoxAtRoot d z ε δ (t, c t + 0) := ⟨ht, by
      have h3 := (gb.bad t ht).2.2.1
      rw [← norm_neg, ← h2, norm_mul, mul_comm] at h3
      have := lt_of_mul_lt_mul_right h3 (norm_nonneg _)
      simp only [Z.fa, add_zero]; linarith [gb.pos.1]⟩
    have a0 : Z.fa d (t, c t + 0) ≠ 0 := fun e => h0 (sub_eq_zero.2 ((gb.bad t ht).2.1
      (Or.inr ⟨_, D.j0.2, by
        simp only [Z.fa, add_zero] at e
        rw [← hc t ht, sub_eq_zero.1 e]⟩)))
    have cc : ContinuousAt (fun w : ℂ × ℂ => (w.2, c w.2 + w.1)) (0, t) := by
      have := continuous_polynomial_eval2_complex ι D.j0.1.2
      simp only [c]; fun_prop (disch := exact sl)
    refine cc.eventually (p := fun u => Z.MemBoxAtRoot d z ε δ u ∧ ∀ g ∈ D.SurfaceFormSet, g ≠ g0 → fv ι g u ≠ 0)
      (Eventually.and (IsOpen.mem_nhds (IsOpen.inter (isOpen_lt (f := fun u : ℂ × ℂ => ‖u.1 - z‖) (by fun_prop) continuous_const)
        (isOpen_lt (f := fun u : ℂ × ℂ => ‖u.2 - u.1 ^ d‖) (by fun_prop) continuous_const)) bx)
        ((eventually_all_finite (finite_Fo D)).2 fun g hg => eventually_imp_distrib_left.2 fun hn =>
          (continuous_fv₂ ι g).continuousAt.eventually_ne fun e0 => ?_))
    obtain ⟨m, rfl, e⟩ := exists_pl_eq_of_fv_eq_zero gb bx a0 g hg e0
    have hF := (gb.one _ bx).2 m m.2 e
    have h3 := eval_eq_sub_mul_pow_sub_eval (ι := ι) hF t
    simp only [Z.fa, add_zero] at e a0
    have h4 : (ι m.1.1 - ι D.j0.1.1) * (c t - t ^ d) = 0 := by linear_combination h2 - e - h3
    have k := ι.injective (sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right a0))
    refine hn ?_
    rw [show m = D.j0 from Subtype.ext (Prod.ext k (by rw [k] at hF; linear_combination X_sub_C_j0_mul_X_pow_sub_eq D - hF))]
  have fib : ∀ t a b, (t, a) ∈ Q → (t, b) ∈ Q → JoinedIn Q (t, a) (t, b) := fun t a b ha hb => by
    obtain ⟨e, he⟩ := exists_path_ne_zero_norm_le ha.1 hb.1
    exact ⟨(Path.refl t).prod e, fun s => ⟨(he s).1, fun η h =>
      (he s).2.elim (fun k => ha.2 η (h.trans k)) fun k => hb.2 η (h.trans k)⟩⟩
  obtain ⟨⟨t, η⟩, hw, h0, rfl⟩ := hm v mv
  obtain ⟨⟨t', η'⟩, hw', h0', rfl⟩ := hm v' mv'
  have hQ : ∀ w ∈ Q, ‖w.1 - z‖ < δ := fun w h => (h.2 0 (by simp)).1.1
  obtain ⟨e, he⟩ := exists_path_ne_zero_norm_le h0 h0'
  let T : Path t t' := ⟨⟨fun s => z + e s, by fun_prop⟩, by simp, by simp⟩
  obtain ⟨r, r0, hr⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((isCompact_range T.continuous).eventually_forall_of_forall_eventually (x₀ := (0 : ℂ)) (P := ok) (by
      rintro _ ⟨s, rfl⟩
      have : T s - z = e s := add_sub_cancel_left _ _
      exact op _ (this ▸ (he s).1) (this ▸ (he s).2.elim (·.trans_lt (hQ _ hw)) (·.trans_lt (hQ _ hw')))))
  have mid : JoinedIn Q (t, r) (t', r) := ⟨T.prod (Path.refl _), fun s =>
    ⟨Complex.ofReal_ne_zero.2 r0.ne', fun η h => hr (by simpa [abs_of_pos r0] using h) _ ⟨s, rfl⟩⟩⟩
  obtain ⟨W, hW⟩ := ((fib _ _ _ hw mid.source_mem).trans mid).trans (fib _ _ _ mid.target_mem hw')
  have okc : ∀ a (s : ℝ), ok ((W a).2 * unitCirclePoint₂ s) (W a).1 := fun a s => (hW a).2 _ (by simp [xa_norm])
  have sf : ∀ a (s : ℝ), ∀ g ∈ D.SurfaceFormSet, fv ι g ((W a).1, c (W a).1 + (W a).2 * unitCirclePoint₂ s) ≠ 0 := by
    intro a s g hg
    by_cases k : g = g0
    · rw [k, fv_g2_sub, mul_add, hc _ (hQ _ (hW a)), add_sub_cancel_left]
      exact mul_ne_zero (sub_ne_zero_of_norm_sub_lt gb (hQ _ (hW a)) _ D.j0.2) (mul_ne_zero (hW a).1 (Complex.exp_ne_zero _))
    · exact (okc a s).2 g hg k
  have cc : Continuous fun w : unitInterval × unitInterval =>
      ((W w.1).1, c (W w.1).1 + (W w.1).2 * unitCirclePoint₂ w.2) := by
    have := continuous_polynomial_eval2_complex ι D.j0.1.2
    simp only [c]
    fun_prop (disch := exact fun w => sub_ne_zero_of_norm_sub_lt gb (hQ _ (hW _)) _ D.j0.2)
  let F : C(unitInterval × unitInterval, TubeAboutPowerCurve D ι) :=
    ⟨fun w => ⟨⟨_, sf w.1 w.2⟩, norm_sub_pow_lt_of_bx gb (okc _ _).1⟩, (cc.subtype_mk _).subtype_mk _⟩
  have hF : ∀ w, (F w).1.1 = ((W w.1).1, c (W w.1).1 + (W w.1).2 * unitCirclePoint₂ w.2) := fun _ => rfl
  exact fh _ F x y γ γ'
    (fun r => Subtype.ext (Subtype.ext (by simp [hF, unitCirclePoint_apply_zero, unitCirclePoint_apply_one]))) fun s =>
      ⟨Subtype.ext (Subtype.ext (by simp [hF, (hγ s).1])), Subtype.ext (Subtype.ext (by simp [hF, (hγ s).2]))⟩

end PadicSections.GrothendieckTeichmullerTheory.X
