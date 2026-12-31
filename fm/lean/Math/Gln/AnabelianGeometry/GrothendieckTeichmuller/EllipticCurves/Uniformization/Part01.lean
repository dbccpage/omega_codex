import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Cut
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory
namespace R

private theorem zz_I_cm_eq_mul (c : ℂ) (v : V) : zz Complex.I (cm c v) = c * zz Complex.I v := by
  have h : ∀ w : ℂ, Complex.I * (w.im : ℂ) + (w.re : ℂ) = w := fun w => by
    rw [add_comm, mul_comm]; exact Complex.re_add_im w
  exact h _

private theorem zz_I_dg_eq (t : ℝ) : zz Complex.I (dg t) = (Complex.I + 1) * t := by
  simp [zz, dg]; ring

private theorem zz_I_dg_ne_zero {t : ℝ} (ht : t ≠ 0) : zz Complex.I (dg t) ≠ 0 := by
  rw [zz_I_dg_eq]
  refine mul_ne_zero (fun h => ?_) (by exact_mod_cast ht)
  have := congrArg Complex.re h
  simp at this

private theorem cm_norm (c : ℂ) (t : ℝ) : ‖cm c (dg t)‖ ≤ ‖c‖ * (2 * |t|) := by
  have h1 : ‖c * zz Complex.I (dg t)‖ ≤ ‖c‖ * (2 * |t|) := by
    rw [norm_mul, zz_I_dg_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    calc ‖Complex.I + 1‖ ≤ ‖Complex.I‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = 2 := by simp; norm_num
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  fin_cases k
  · exact (Complex.abs_im_le_norm _).trans h1
  · exact (Complex.abs_re_le_norm _).trans h1

private theorem cm_cont {S : Type} [TopologicalSpace S] {c : S → ℂ} {t : S → ℝ}
    (hc : Continuous c) (ht : Continuous t) : Continuous fun s => cm (c s) (dg (t s)) := by
  have h : Continuous fun s => c s * zz Complex.I (dg (t s)) := by
    simp only [zz_I_dg_eq]; fun_prop
  refine continuous_pi fun k => ?_
  fin_cases k
  · exact Complex.continuous_im.comp h
  · exact Complex.continuous_re.comp h

private theorem v0_ap (k : Fin 2) : v0 k = 2 / 3 := by
  fin_cases k <;> rfl

private theorem small {h : V} (hh : ‖h‖ < 1 / 6) (k : Fin 2) : -(1 / 6) < h k ∧ h k < 1 / 6 :=
  abs_lt.1 ((norm_le_pi_norm h k).trans_lt hh)

private theorem not_lat {h : V} (hh : ‖h‖ < 1 / 6) : ¬ Lat 1 (v0 + h) := by
  intro H
  obtain ⟨m, hm⟩ := H 0
  obtain ⟨a, b⟩ := small hh 0
  rw [Pi.add_apply, v0_ap, one_mul] at hm
  have h1 : (0 : ℝ) < m := by linarith
  have h2 : (m : ℝ) < 1 := by linarith
  have h1' : (0 : ℤ) < m := by exact_mod_cast h1
  have h2' : m < (1 : ℤ) := by exact_mod_cast h2
  omega

private theorem not_pole {v : V} (hv : ¬ Lat 1 v) : ¬ Pole v := by
  intro H
  refine hv fun k => ?_
  obtain ⟨m, hm⟩ := H k
  fin_cases k
  · refine ⟨2 * m, ?_⟩
    simp at hm ⊢
    exact hm
  · refine ⟨2 * m + 1, ?_⟩
    simp at hm ⊢
    linarith

private theorem goodTuple_add_of_norm_lt {K : Type} (h : K → V) (hs : ∀ i, ‖h i‖ < 1 / 6) (hi : Function.Injective h) :
    IsAdmissibleTuple fun i => v0 + h i := by
  refine ⟨fun i => not_lat (hs i), fun i j hij => ⟨fun H => hij (hi (funext fun k => ?_)), fun H => ?_⟩⟩
  · obtain ⟨m, hm⟩ := H k
    obtain ⟨a, b⟩ := small (hs i) k
    obtain ⟨c, d⟩ := small (hs j) k
    simp only [Pi.sub_apply, Pi.add_apply] at hm
    push_cast at hm
    have h1 : (-1 : ℝ) < m := by linarith
    have h2 : (m : ℝ) < 1 := by linarith
    have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
    have h2' : m < (1 : ℤ) := by exact_mod_cast h2
    have : m = 0 := by omega
    subst this
    simp only [Int.cast_zero] at hm
    linarith
  · obtain ⟨m, hm⟩ := H 0
    obtain ⟨a, b⟩ := small (hs i) 0
    obtain ⟨c, d⟩ := small (hs j) 0
    simp only [Pi.add_apply, v0_ap] at hm
    push_cast at hm
    have h1 : (0 : ℝ) < m := by linarith
    have h2 : (m : ℝ) < 1 := by linarith
    have h1' : (0 : ℤ) < m := by exact_mod_cast h1
    have h2' : m < (1 : ℤ) := by exact_mod_cast h2
    omega

private theorem cm_inj {K : Type} (a : PlaneConfiguration K) {t : ℝ} (ht : t ≠ 0) :
    Function.Injective fun i => cm (a.1 i) (dg t) := fun i j H => by
  have := congrArg (zz Complex.I) H
  simp only [zz_I_cm_eq_mul] at this
  exact a.2 (mul_right_cancel₀ (zz_I_dg_ne_zero ht) this)

private theorem cm_zero (c : ℂ) : cm c (dg 0) = 0 := by
  have := cm_norm c 0
  simpa using this

theorem uniformizationStatement_of_baseFacts : BaseFacts → BU := by
  intro _ e K Z _ _ _ u
  haveI := Fintype.ofFinite K
  have hv0 : ¬ Lat 1 v0 := by simpa using not_lat (h := 0) (by simp)
  obtain ⟨U, r, hr, Uc, Un, hW⟩ := e.pillowcaseCoordinate₂.loc1 v0 hv0
  have hW' : ∀ h ∈ Metric.ball (0 : V) r, e.W I (v0 + h) = e.W I v0 + zz Complex.I h * U h := by
    intro h hh
    by_cases h0 : h = 0
    · subst h0; simp [zz]
    · simpa using hW h hh h0
  have uc : Continuous fun z => (u z).1 := continuous_subtype_val.comp u.continuous
  have uci : ∀ i, Continuous fun z => (u z).1 i := fun i => (continuous_apply i).comp uc
  obtain ⟨C, hC⟩ := (isCompact_range uc).isBounded.exists_pos_norm_le
  obtain ⟨C0, hC⟩ := hC
  have hCi : ∀ z i, ‖(u z).1 i‖ ≤ C := fun z i => (norm_le_pi_norm _ i).trans (hC _ ⟨z, rfl⟩)
  have hm : 0 < min r (1 / 6) := lt_min hr (by norm_num)
  filter_upwards [Ioo_mem_nhdsGT (div_pos hm (by positivity : 0 < 2 * C))] with ε hε
  obtain ⟨ε0, ε1⟩ := hε
  rw [lt_div_iff₀ (by positivity)] at ε1
  have hb : ∀ z i (t : ℝ), |t| ≤ ε → ‖cm ((u z).1 i) (dg t)‖ < min r (1 / 6) := fun z i t ht => by
    refine (cm_norm _ _).trans_lt (lt_of_le_of_lt ?_ ε1)
    calc ‖(u z).1 i‖ * (2 * |t|) ≤ C * (2 * ε) := by gcongr; exact hCi z i
      _ = ε * (2 * C) := by ring
  have hs : ∀ s : unitInterval, |(s : ℝ) * ε| ≤ ε := fun s => by
    rw [abs_of_nonneg (mul_nonneg s.2.1 ε0.le)]
    exact mul_le_of_le_one_left ε0.le s.2.2
  have hball : ∀ z i (s : unitInterval), cm ((u z).1 i) (dg (s * ε)) ∈ Metric.ball (0 : V) r :=
    fun z i s => mem_ball_zero_iff.2 ((hb z i _ (hs s)).trans_le (min_le_left _ _))
  have hok : ∀ z (t : ℝ), t ≠ 0 → |t| ≤ ε → IsAdmissibleTuple fun i => v0 + cm ((u z).1 i) (dg t) := fun z t t0 ht =>
    goodTuple_add_of_norm_lt _ (fun i => (hb z i t ht).trans_le (min_le_right _ _)) (cm_inj _ t0)
  have hne : ∀ s : unitInterval, s ≠ 0 → (s : ℝ) * ε ≠ 0 := fun s s0 =>
    mul_ne_zero (fun h => s0 (Subtype.ext h)) ε0.ne'
  have hWi : ∀ z (s : unitInterval), s ≠ 0 →
      Function.Injective fun i => e.W I (v0 + cm ((u z).1 i) (dg (s * ε))) := fun z s s0 i j H => by
    by_contra hij
    have o := hok z _ (hne s s0) (hs s)
    rcases (e.pillowcaseCoordinate₂.eq_iff I _ _ (not_pole (o.1 i)) (not_pole (o.1 j))).1 H with h | h
    · exact (o.2 i j hij).1 h
    · exact (o.2 i j hij).2 h
  let F : unitInterval × Z → K → ℂ := fun w i => (u w.2).1 i * U (cm ((u w.2).1 i) (dg (w.1 * ε)))
  have hF : ∀ (w : unitInterval × Z) i, e.W I (v0 + cm ((u w.2).1 i) (dg (w.1 * ε))) =
      zz Complex.I (dg (w.1 * ε)) * F w i + e.W I v0 := fun w i => by
    rw [hW' _ (hball _ _ _), zz_I_cm_eq_mul]; ring
  have U0 : U 0 ≠ 0 := Un 0 (Metric.mem_ball_self hr)
  have hF0 : ∀ (w : unitInterval × Z) i, w.1 = 0 → F w i = U 0 * (u w.2).1 i + 0 := fun w i h => by
    simp only [F, h, Set.Icc.coe_zero, zero_mul, cm_zero]; ring
  have Fi : ∀ w, Function.Injective (F w) := fun w i j H => by
    by_cases h : w.1 = 0
    · rw [hF0 w i h, hF0 w j h, add_zero, add_zero] at H
      exact (u w.2).2 (mul_left_cancel₀ U0 H)
    · refine hWi w.2 w.1 h ?_
      simp only [hF, H]
  have Fc : Continuous F := continuous_pi fun i => ((uci i).comp continuous_snd).mul
    (Uc.comp_continuous (cm_cont ((uci i).comp continuous_snd)
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)) fun w => hball _ _ _)
  have ac : Continuous fun z => ((I, fun i => v0 + cm ((u z).1 i) (dg ε)) : ℍ × (K → V)) :=
    continuous_const.prodMk (continuous_pi fun i => continuous_const.add (cm_cont (uci i) continuous_const))
  refine ⟨⟨fun z => ⟨(I, fun i => v0 + cm ((u z).1 i) (dg ε)), hok z ε ε0.ne' (abs_of_pos ε0).le⟩,
    ac.subtype_mk _⟩, mk.comp ⟨fun w => ⟨F w, Fi w⟩, Fc.subtype_mk _⟩, fun z => ⟨rfl, fun i => rfl⟩, fun w => ?_⟩
  by_cases h : w.1 = 0
  · refine ⟨u w.2, funext fun i => by simp only [h, if_true], ?_⟩
    exact (Quotient.sound (s := affineSetoid K) ⟨U 0, 0, U0, fun i => hF0 w i h⟩).symm
  · refine ⟨⟨_, hWi w.2 w.1 h⟩, funext fun i => by simp only [h, if_false], ?_⟩
    exact Quotient.sound (s := affineSetoid K) ⟨_, _, zz_I_dg_ne_zero (hne _ h), fun i => hF w i⟩

end R
end PadicSections.GrothendieckTeichmullerTheory
