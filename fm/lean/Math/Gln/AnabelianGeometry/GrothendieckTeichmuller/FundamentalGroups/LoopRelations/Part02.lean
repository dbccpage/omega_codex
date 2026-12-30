import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopRelations.Part01
noncomputable section
open Polynomial Filter Topology Set
namespace PadicSections.GrothendieckTeichmullerTheory.X

section
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} (D : ClosedPlaneData K d f) (ι : K →+* ℂ)
theorem fv_g0_sub (x : D.S) (z : ℂ × ℂ) : fv ι (D.g0 none - D.g0 (some x)) z = z.1 - ι x := by
  simp [fv, ClosedPlaneData.g0]
theorem fv_g1_sub (g : D.Gr) (z : ℂ × ℂ) : fv ι (D.g1 none - D.g1 (some g)) z = z.2 - g.1.eval₂ ι z.1 := by
  simp [fv, ClosedPlaneData.g1, sub_eq_add_neg]
theorem fv_g2_sub (l : D.Pl) (z : ℂ × ℂ) :
    fv ι (D.g2 none - D.g2 (some l)) z = (z.1 - ι l.1.1) * z.2 - l.1.2.eval₂ ι z.1 := by
  simp [fv, ClosedPlaneData.g2, sub_eq_add_neg]
theorem fv_om_eq_sub_pow (z : ℂ × ℂ) : fv ι (om K d) z = z.2 - z.1 ^ d := by
  simp [fv, om, sub_eq_add_neg]
theorem g0_sub_ne_om (x : D.S) : D.g0 none - D.g0 (some x) ≠ om K d := fun h => by
  simpa [ClosedPlaneData.g0, om] using congrArg (·.2.1) h
theorem g1_sub_eq_om_iff (g : D.Gr) : D.g1 none - D.g1 (some g) = om K d ↔ g.1 = X ^ d := by
  simp [ClosedPlaneData.g1, om, Prod.ext_iff]
theorem g2_sub_ne_om (l : D.Pl) : D.g2 none - D.g2 (some l) ≠ om K d := fun h => by
  simpa [ClosedPlaneData.g2, om] using congrArg (·.1) h
theorem finite_Fo : D.SurfaceFormSet.Finite := ((finite_range _).union (finite_range _)).union (finite_range _)
theorem continuous_polynomial_eval2_complex (p : K[X]) : Continuous fun t : ℂ => p.eval₂ ι t := by
  simpa only [eval_map] using (p.map ι).continuous
theorem continuous_fv₂ (g : SurfaceForm₂ K) : Continuous (fv ι g) := by
  have := continuous_polynomial_eval2_complex ι g.2.2
  unfold fv; fun_prop
theorem finite_setOf_bad : {z | Bad D ι z}.Finite := by
  have h : ∀ l ∈ (D.Pl : Set (K × K[X])), {z : ℂ | (z - ι l.1) * z ^ d = l.2.eval₂ ι z}.Finite := by
    intro l hl
    have hm : (X - C (ι l.1)) * X ^ d - l.2.map ι ≠ 0 := fun e => by
      have h1 := congrArg natDegree (sub_eq_zero.1 e)
      rw [(monic_X_sub_C _).natDegree_mul (monic_X_pow _), natDegree_X_sub_C, natDegree_X_pow,
        natDegree_map] at h1
      have := D.deg.2 l hl
      omega
    refine (finite_setOfPred_isRoot hm).subset fun z hz => ?_
    simpa [eval_map, sub_eq_zero] using hz
  refine ((D.S.finite_toSet.image ι).union (D.Pl.finite_toSet.biUnion h)).subset ?_
  rintro z (⟨x, hx, rfl⟩ | ⟨l, hl, e⟩)
  · exact Or.inl ⟨x, hx, rfl⟩
  · exact Or.inr (mem_biUnion hl e)
theorem not_bad_iff_fv_ne_zero (rt : SmallPolynomialsSplit) (hs : ∀ p : K[X], Irreducible p → p.natDegree ≤ d → p.natDegree = 1) (t : ℂ) :
    ¬ Bad D ι t ↔ ∀ g ∈ D.SurfaceFormSet, g ≠ om K d → fv ι g (t, t ^ d) ≠ 0 := by
  constructor
  · rintro h _ ((⟨x, rfl⟩ | ⟨g, rfl⟩) | ⟨l, rfl⟩) hg e
    · exact h (Or.inl ⟨x, x.2, sub_eq_zero.1 ((fv_g0_sub D ι x _).symm.trans e)⟩)
    · have hn : X ^ d ≠ g.1 := fun k => hg ((g1_sub_eq_om_iff D g).2 k.symm)
      obtain ⟨x, hx, e'⟩ := (rt K ι d hs (X ^ d - g.1) (sub_ne_zero.2 hn)
        ((natDegree_sub_le _ _).trans (max_le (by simp) (D.deg.1 _ g.2)))).2 t
        (by simpa using (fv_g1_sub D ι g _).symm.trans e)
      exact h (Or.inl ⟨x, D.gg _ D.mem.2.2.1 _ g.2 hn x hx, e'⟩)
    · exact h (Or.inr ⟨l, l.2, sub_eq_zero.1 ((fv_g2_sub D ι l _).symm.trans e)⟩)
  · rintro h (⟨x, hx, e⟩ | ⟨l, hl, e⟩)
    · exact h _ (Or.inl (Or.inl ⟨⟨x, hx⟩, rfl⟩)) (g0_sub_ne_om D _) (by rw [fv_g0_sub]; simp [e])
    · exact h _ (Or.inr ⟨⟨l, hl⟩, rfl⟩) (g2_sub_ne_om D _) (by rw [fv_g2_sub]; simp [e])

abbrev XIn : Type := {v : ℂ × ℂ // DiscMeetsSingleCurve D ι (om K d) v.1 (v.1 ^ d) ‖v.2‖}
variable {D ι}
theorem discMeetsSingleCurve_mono {g : SurfaceForm₂ K} {t c : ℂ} {r r' : ℝ} (h : DiscMeetsSingleCurve D ι g t c r) (h0 : 0 < r') (hr : r' ≤ r) :
    DiscMeetsSingleCurve D ι g t c r' :=
  ⟨h0, h.2.1, fun k hk hn p hp => h.2.2 k hk hn p (Metric.closedBall_subset_closedBall hr hp)⟩
theorem fv_ne_zero_of_xIn (v : XIn D ι) : ∀ g ∈ D.SurfaceFormSet, fv ι g (v.1.1, v.1.1 ^ d + v.1.2) ≠ 0 := fun g hg => by
  by_cases h : g = om K d
  · rw [h, fv_om_eq_sub_pow]; simpa using v.2.1
  · exact v.2.2.2 g hg h _ (by simp)
theorem norm_sub_pow_lt_of_xIn (v : XIn D ι) : ∀ g ∈ D.Gr, g ≠ X ^ d →
    ‖v.1.1 ^ d + v.1.2 - v.1.1 ^ d‖ < ‖g.eval₂ ι v.1.1 - v.1.1 ^ d‖ := fun g hg hn => by
  by_contra h
  refine v.2.2.2 _ (Or.inl (Or.inr ⟨⟨g, hg⟩, rfl⟩)) (fun k => hn ((g1_sub_eq_om_iff D _).1 k)) (g.eval₂ ι v.1.1)
    (by simpa [dist_eq_norm] using h) (by rw [fv_g1_sub]; simp)
variable (D ι)
def xj : C(XIn D ι, TubeAboutPowerCurve D ι) :=
  ⟨fun v => ⟨⟨(v.1.1, v.1.1 ^ d + v.1.2), fv_ne_zero_of_xIn v⟩, norm_sub_pow_lt_of_xIn v⟩, by fun_prop⟩
def rotationHomotopy : (ContinuousMap.id (XIn D ι)).Homotopy (ContinuousMap.id _) where
  toFun w := ⟨(w.2.1.1, w.2.1.2 * unitCirclePoint₂ w.1), by simpa [xa_norm] using w.2.2⟩
  continuous_toFun := by fun_prop
  map_zero_left v := by simp [unitCirclePoint_apply_zero]
  map_one_left v := by simp [unitCirclePoint_apply_one]
def xZ : Finset ℂ := (finite_setOf_bad D ι).toFinset
def xc : PlaneConfiguration (xZ D ι) := ⟨Subtype.val, Subtype.val_injective⟩
theorem not_mem_range_xc_iff_not_bad (t : ℂ) : t ∉ range (xc D ι).1 ↔ ¬ Bad D ι t := by simp [xc, xZ]
variable {D ι}
theorem exists_vertical_path_of_fst_eq (v w : XIn D ι) (h : v.1.1 = w.1.1) : ∃ p : Path v w, ∀ s, (p s).1.1 = v.1.1 := by
  have hv : v.1.2 ≠ 0 := norm_pos_iff.1 v.2.1
  have hw : w.1.2 ≠ 0 := norm_pos_iff.1 w.2.1
  have key : ∀ s : unitInterval, DiscMeetsSingleCurve D ι (om K d) v.1.1 (v.1.1 ^ d)
      ‖Complex.exp ((1 - (s : ℝ)) * Complex.log v.1.2 + (s : ℝ) * Complex.log w.1.2)‖ := fun s => by
    have h0 := norm_pos_iff.2 (Complex.exp_ne_zero
      ((1 - (s : ℝ)) * Complex.log v.1.2 + (s : ℝ) * Complex.log w.1.2))
    have e : ((1 - (s : ℝ)) * Complex.log v.1.2 + (s : ℝ) * Complex.log w.1.2 : ℂ).re =
        (1 - s) * Real.log ‖v.1.2‖ + s * Real.log ‖w.1.2‖ := by simp [Complex.log_re]
    have s0 := s.2.1
    have s1 := s.2.2
    rcases le_total (Real.log ‖v.1.2‖) (Real.log ‖w.1.2‖) with k | k
    · have hw' := w.2
      rw [← h] at hw'
      refine discMeetsSingleCurve_mono hw' h0 ?_
      rw [Complex.norm_exp, e, ← Real.le_log_iff_exp_le w.2.1]; nlinarith
    · refine discMeetsSingleCurve_mono v.2 h0 ?_
      rw [Complex.norm_exp, e, ← Real.le_log_iff_exp_le v.2.1]; nlinarith
  exact ⟨⟨⟨fun s => ⟨(v.1.1, _), key s⟩, by fun_prop⟩, Subtype.ext (by simp [Complex.exp_log hv]),
    Subtype.ext (by simp [Complex.exp_log hw, h])⟩, fun _ => rfl⟩
variable (D ι)
theorem exists_projection_and_section (rt : SmallPolynomialsSplit) (hs : ∀ p : K[X], Irreducible p → p.natDegree ≤ d → p.natDegree = 1) :
    ∃ (π : C(XIn D ι, PuncturedLine (xc D ι))) (σ : C(PuncturedLine (xc D ι), XIn D ι)), (∀ v, (π v).1 = v.1.1) ∧
      ∀ t, (σ t).1.1 = t.1 := by
  classical
  let T := (finite_Fo D).toFinset.erase (om K d)
  have hT : ∀ t : PuncturedLine (xc D ι), ∀ g ∈ T, 0 < ‖fv ι g (t.1, t.1 ^ d)‖ := fun t g hg =>
    norm_pos_iff.2 ((not_bad_iff_fv_ne_zero D ι rt hs _).1 ((not_mem_range_xc_iff_not_bad D ι _).1 t.2) g (by simpa using Finset.mem_of_mem_erase hg)
      (Finset.ne_of_mem_erase hg))
  let S : PuncturedLine (xc D ι) → ℝ := fun t => ∑ g ∈ T, ‖ι g.1 * t.1 + ι g.2.1‖ / ‖fv ι g (t.1, t.1 ^ d)‖
  have S0 : ∀ t, 0 ≤ S t := fun t => Finset.sum_nonneg fun _ _ => by positivity
  have Sc : Continuous S := continuous_finsetSum _ fun g hg =>
    Continuous.div (by fun_prop) ((continuous_fv₂ ι g).comp (by fun_prop)).norm fun t => (hT t g hg).ne'
  have key : ∀ t : PuncturedLine (xc D ι), DiscMeetsSingleCurve D ι (om K d) t.1 (t.1 ^ d) ‖(((1 + S t)⁻¹ : ℝ) : ℂ)‖ := fun t => by
    have h1 : 0 < 1 + S t := by linarith [S0 t]
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 h1).le]
    refine ⟨inv_pos.2 h1, by simp [fv_om_eq_sub_pow], fun g hg hn p hp e => ?_⟩
    have hg' : g ∈ T := Finset.mem_erase.2 ⟨hn, by simpa using hg⟩
    have h2 : ‖ι g.1 * t.1 + ι g.2.1‖ / ‖fv ι g (t.1, t.1 ^ d)‖ ≤ S t :=
      Finset.single_le_sum (f := fun g : SurfaceForm₂ K => ‖ι g.1 * t.1 + ι g.2.1‖ / ‖fv ι g (t.1, t.1 ^ d)‖)
        (fun _ _ => by positivity) hg'
    have h3 := hT t g hg'
    have h4 : fv ι g (t.1, t.1 ^ d) = (ι g.1 * t.1 + ι g.2.1) * (t.1 ^ d - p) := by
      simp only [fv] at e ⊢; linear_combination e
    have h5 : ‖t.1 ^ d - p‖ * (1 + S t) ≤ 1 := by
      rw [← le_div_iff₀ h1, one_div, ← dist_eq_norm, dist_comm]; exact hp
    have h6 := congrArg norm h4
    rw [norm_mul] at h6
    rw [div_le_iff₀ h3] at h2
    have h7 := norm_nonneg (ι g.1 * t.1 + ι g.2.1)
    nlinarith [mul_le_mul_of_nonneg_left h5 h7]
  refine ⟨⟨fun v => ⟨v.1.1, (not_mem_range_xc_iff_not_bad D ι _).2 ((not_bad_iff_fv_ne_zero D ι rt hs _).2 fun g hg hn =>
    v.2.2.2 g hg hn _ (Metric.mem_closedBall_self (norm_nonneg _)))⟩, by fun_prop⟩,
    ⟨fun t => ⟨(t.1, _), key t⟩, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  exact (continuous_subtype_val.prodMk (Complex.continuous_ofReal.comp
    ((continuous_const.add Sc).inv₀ fun t => (add_pos_of_pos_of_nonneg one_pos (S0 t)).ne'))).subtype_mk _
theorem surjOn_profinitePathMap_of_section (π : C(XIn D ι, PuncturedLine (xc D ι))) (σ : C(PuncturedLine (xc D ι), XIn D ι)) (hπ : ∀ v, (π v).1 = v.1.1)
    (hσ : ∀ t, (σ t).1.1 = t.1) (v w : XIn D ι) : SurjOn (profinitePathMap π) (P v w) (P (π v) (π w)) := by
  intro g hg
  obtain ⟨p, hp⟩ := exists_vertical_path_of_fst_eq v (σ (π v)) (by rw [hσ, hπ])
  obtain ⟨q, hq⟩ := exists_vertical_path_of_fst_eq w (σ (π w)) (by rw [hσ, hπ])
  have h1 : ∀ {u u' : XIn D ι} (r : Path u u'), (∀ s, (r s).1.1 = u.1.1) → profinitePathMap π (cls r) = 1 :=
    fun {u _} r hr => by
      rw [gmap_cls_eq_cls_map, cls_congr _ (Path.refl (π u)) fun s => Subtype.ext (by simp [hπ, hr]), cls_refl]
  have h2 : π.comp σ = ContinuousMap.id _ := by ext t; simp [hπ, hσ]
  refine ⟨_, P.mul (P.inv (cls_mem q)) (P.mul (P.map σ hg) (cls_mem p)), ?_⟩
  rw [map_mul, map_mul, map_inv, h1 p hp, h1 q hq, ← profinitePathMap_comp, h2, gmap_id_apply]; simp
end

end PadicSections.GrothendieckTeichmullerTheory.X
