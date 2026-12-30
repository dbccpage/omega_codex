import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopRelations.Part03
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Polynomial Filter Topology Set
namespace PadicSections.GrothendieckTeichmullerTheory.X

theorem isPathConnected_ball_diff_finite (c : ℂ) {r : ℝ} (hr : 0 < r) {F : Set ℂ} (hF : F.Finite) :
    IsPathConnected (Metric.ball c r \ F) := by
  let e := OpenPartialHomeomorph.univBall (E := ℂ) c r
  have hs : e.source = univ := OpenPartialHomeomorph.univBall_source c r
  have ht : e.target = Metric.ball c r := OpenPartialHomeomorph.univBall_target c hr
  have hi : Function.Injective e := injOn_univ.1 (hs ▸ e.injOn)
  have h := ((hF.preimage hi.injOn).countable.isPathConnected_compl_of_one_lt_rank (by simp)).image
    (OpenPartialHomeomorph.continuous_univBall c r)
  have hr : range e = Metric.ball c r := by rw [← ht, ← e.image_source_eq_target, hs, image_univ]
  rwa [← preimage_compl, image_preimage_eq_range_inter, hr] at h

section
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} (D : ClosedPlaneData K d f) (ι : K →+* ℂ)
theorem not_bad_of_typ {y : K × K} (h : D.IsGenericBasePoint y) : ¬ Bad D ι (ι y.1) := by
  have hS : y.1 ∉ D.S := fun k =>
    h.1 _ (Or.inl (Or.inl ⟨⟨_, k⟩, rfl⟩)) (by simp [fv, ClosedPlaneData.g0])
  rintro (⟨x, hx, e⟩ | ⟨l, hl, e⟩)
  · exact hS (ι.injective e ▸ hx)
  · rw [eval₂_hom, ← map_sub, ← map_pow, ← map_mul] at e
    have e := ι.injective e
    by_cases k : l.2.IsRoot l.1
    · obtain ⟨g, hg⟩ := dvd_iff_isRoot.2 k
      have hn : g ≠ X ^ d := fun k => by
        have := D.deg.2 l hl
        rw [hg, k, (monic_X_sub_C _).natDegree_mul (monic_X_pow _), natDegree_X_sub_C,
          natDegree_X_pow] at this
        omega
      refine hS (D.gg _ ((D.sl l hl).2.2 g hg) _ D.mem.2.2.1 hn _ ?_)
      have h0 : y.1 - l.1 ≠ 0 := sub_ne_zero.2 fun k => hS (k ▸ (D.sl l hl).1)
      rw [hg] at e
      simp only [eval_mul, eval_sub, eval_X, eval_C] at e
      simp [mul_left_cancel₀ h0 e]
    · exact (h.2 l hl k).1 _ D.mem.2.2.1 (by simpa using e.symm)

def k01_N : Set (ℂ × ℂ) := {z | (∀ g ∈ D.SurfaceFormSet, fv ι g z ≠ 0) ∧
  ∀ g ∈ D.Gr, g ≠ X ^ d → ‖z.2 - z.1 ^ d‖ < ‖g.eval₂ ι z.1 - z.1 ^ d‖}
theorem joined_of_joinedIn_coe (z w : TubeAboutPowerCurve D ι) (h : JoinedIn (k01_N D ι) z.1.1 w.1.1) : Joined z w := by
  obtain ⟨p, hp⟩ := h
  exact ⟨⟨⟨fun s => ⟨⟨p s, (hp s).1⟩, (hp s).2⟩, by fun_prop⟩, Subtype.ext (Subtype.ext p.source),
    Subtype.ext (Subtype.ext p.target)⟩⟩
theorem joined_of_fst_eq (z w : TubeAboutPowerCurve D ι) (h : z.1.1.1 = w.1.1.1) : Joined z w := by
  obtain ⟨⟨⟨t, p⟩, h1⟩, h2⟩ := z
  obtain ⟨⟨⟨t', q⟩, h3⟩, h4⟩ := w
  obtain rfl : t = t' := h
  have ev : ∀ᶠ r in 𝓝[>] (max ‖p - t ^ d‖ ‖q - t ^ d‖), ∀ g ∈ D.Gr, g ≠ X ^ d →
      r < ‖g.eval₂ ι t - t ^ d‖ := by
    simp only [eventually_all_finset, eventually_all]
    exact fun g hg hn => nhdsWithin_le_nhds (eventually_lt_nhds (max_lt (h2 g hg hn) (h4 g hg hn)))
  obtain ⟨r, r1, r2⟩ := (ev.and self_mem_nhdsWithin).exists
  obtain ⟨r2, r3⟩ := max_lt_iff.1 r2
  have hF : (⋃ g ∈ D.SurfaceFormSet, {u | fv ι g (t, u) = 0}).Finite := (finite_Fo D).biUnion fun g hg =>
    Set.Subsingleton.finite fun u hu v hv => by
      by_contra k
      have hu : fv ι g (t, u) = 0 := hu
      have hv : fv ι g (t, v) = 0 := hv
      refine h1 g hg (mul_left_cancel₀ (sub_ne_zero.2 k) ?_)
      simp only [fv] at hu hv ⊢
      linear_combination (p - v) * hu - (p - u) * hv
  have := ((isPathConnected_ball_diff_finite (t ^ d) ((norm_nonneg _).trans_lt r2) hF).joinedIn p
    ⟨mem_ball_iff_norm.2 r2, by simpa using h1⟩ q ⟨mem_ball_iff_norm.2 r3, by simpa using h3⟩).map
    (Continuous.prodMk_right t).continuousOn
  refine joined_of_joinedIn_coe D ι _ _ (this.mono ?_)
  rintro _ ⟨u, ⟨u1, u2⟩, rfl⟩
  exact ⟨by simpa using u2, fun g hg hn => (mem_ball_iff_norm.1 u1).trans (r1 g hg hn)⟩
theorem exists_joined_not_bad (z : TubeAboutPowerCurve D ι) : ∃ w : TubeAboutPowerCurve D ι, Joined z w ∧ ¬ Bad D ι w.1.1.1 := by
  have ev : ∀ᶠ t in 𝓝 z.1.1.1, (t, z.1.1.2) ∈ k01_N D ι := by
    refine Eventually.and ((eventually_all_finite (finite_Fo D)).2 fun g hg => ?_) ?_
    · exact ((continuous_fv₂ ι g).comp (Continuous.prodMk_left z.1.1.2)).continuousAt.eventually_ne (z.1.2 g hg)
    · simp only [eventually_all_finset, eventually_all]
      intro g hg hn
      have := continuous_polynomial_eval2_complex ι g
      exact ContinuousAt.eventually_lt (f := fun t : ℂ => ‖z.1.1.2 - t ^ d‖)
        (g := fun t : ℂ => ‖g.eval₂ ι t - t ^ d‖) (by fun_prop) (by fun_prop) (z.2 g hg hn)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 ev
  obtain ⟨t, t1, t2⟩ := (isPathConnected_ball_diff_finite z.1.1.1 hr (finite_setOf_bad D ι)).nonempty
  refine ⟨⟨⟨_, (h t t1).1⟩, (h t t1).2⟩, joined_of_joinedIn_coe D ι _ _ ?_, t2⟩
  refine (((Metric.isPathConnected_ball hr).joinedIn _ (Metric.mem_ball_self hr) t t1).map
    (Continuous.prodMk_left z.1.1.2).continuousOn).mono ?_
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu
theorem pathConnectedSpace_Nb (b : Base) (rt : SmallPolynomialsSplit)
    (hs : ∀ p : K[X], Irreducible p → p.natDegree ≤ d → p.natDegree = 1) :
    PathConnectedSpace (TubeAboutPowerCurve D ι) := by
  obtain ⟨-, σ, -, hσ⟩ := exists_projection_and_section D ι rt hs
  have pc := (b.cn _).2.2 (xc D ι)
  have key : ∀ z : TubeAboutPowerCurve D ι, ∃ t, Joined z (xj D ι (σ t)) := fun z => by
    obtain ⟨w, h1, h2⟩ := exists_joined_not_bad D ι z
    exact ⟨⟨_, (not_mem_range_xc_iff_not_bad D ι _).2 h2⟩, h1.trans (joined_of_fst_eq D ι _ _ (hσ ⟨_, (not_mem_range_xc_iff_not_bad D ι _).2 h2⟩).symm)⟩
  refine ⟨pc.nonempty.map fun t => xj D ι (σ t), fun z w => ?_⟩
  obtain ⟨t, h1⟩ := key z
  obtain ⟨u, h2⟩ := key w
  exact h1.trans (Joined.trans ⟨(PathConnectedSpace.somePath t u).map
    ((xj D ι).comp σ).continuous⟩ h2.symm)
end

section
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} {D : ClosedPlaneData K d f} {ι : K →+* ℂ} {y : K × K}
  {a : SurfaceSideData D ι y} {θ : ℝ} (n : TubeData a θ)
theorem k0_H (p : G (TubeAboutPowerCurve D ι)) (hp : p ∈ ProfiniteFundamentalGroup n.b) : a.Φ (n.ψ p) ∈ a.H :=
  ⟨_, mem_Pi.2 (P.mul (P.mul (P.inv n.hb.2) (P.map ⟨Subtype.val, continuous_subtype_val⟩
    (mem_Pi.1 hp))) n.hb.2), rfl⟩
theorem Pr_and_exists_eq_psi_of_Lo {u v p q} (h : n.Lo u v p q) : a.IsBasedLoopPair u v p q ∧ ∃ r ∈ ProfiniteFundamentalGroup n.b, p = n.ψ r := by
  obtain ⟨h1, -, -, γ, δ, h, π, hπ, rfl, rfl⟩ := h
  let vl : C(TubeAboutPowerCurve D ι, FormSurface ι D.SurfaceFormSet) := ⟨Subtype.val, continuous_subtype_val⟩
  have e : ∀ γ : C(unitInterval, TubeAboutPowerCurve D ι), n.ψ (π⁻¹ * curveClass₂ γ * π) =
      (profinitePathMap vl π * n.π)⁻¹ * curveClass₂ (vl.comp γ) * (profinitePathMap vl π * n.π) := fun γ => by
    rw [← profinitePathMap_clc_of_apply_eq vl γ _ fun _ => rfl, TubeData.ψ, map_mul, map_mul, map_inv]; group; rfl
  refine ⟨⟨vl.comp γ, vl.comp δ, h, _, P.mul (P.map vl hπ) n.hb.2, e γ, e δ⟩, _,
    mem_Pi.2 (P.mul (P.mul (P.inv hπ) (clc_mem_p γ rfl ?_)) hπ), rfl⟩
  exact Subtype.ext (Subtype.ext ((h 1).1.trans (h1.symm.trans (h 0).1.symm)))
theorem exists_up_norm_lt_of_inn (sq : SquarePathsHomotopic) {t g} (h : n.IsInnerLoop t g) {ε : ℝ} (hε : 0 < ε) :
    ∃ w, n.Up t w g ∧ ∀ s : unitInterval, ‖w s‖ < ε := by
  obtain ⟨w, ⟨p, ⟨h1, -, -, γ, δ, h, π, hπ, rfl, -⟩, rfl⟩, hl⟩ := h
  have ct : Continuous fun s : unitInterval => t s := by
    have : Continuous fun s => (γ s).1.1.1 := by fun_prop
    simpa only [fun s => (h s).1] using this
  have cw : Continuous fun s : unitInterval => w s := by
    have : Continuous fun s => (γ s).1.1.2 - (γ s).1.1.1 ^ d := by fun_prop
    simpa only [fun s => (h s).1, add_sub_cancel_left] using this
  have t01 : t 0 = t 1 := congrArg Prod.fst h1
  have w01 : w 0 = w 1 := by simpa [t01] using h1
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn cw.continuousOn
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 trivial)
  set c := ε / (ε + C) with hc
  have c0 : 0 < c := by positivity
  have c1 : c * (ε + C) = ε := by rw [hc]; field_simp
  have c2 : c ≤ 1 := by rw [hc, div_le_one (by positivity)]; linarith
  have key : ∀ s k : unitInterval,
      DiscMeetsSingleCurve D ι (om K d) (t s) (t s ^ d) ‖((1 - k * (1 - c) : ℝ) : ℂ) * w s‖ := fun s k => by
    have k0 := k.2.1
    have k1 := k.2.2
    have k2 : 0 < 1 - (k : ℝ) * (1 - c) := by nlinarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg k2.le]
    exact discMeetsSingleCurve_mono (hl s) (mul_pos k2 (hl s).1)
      (mul_le_of_le_one_left (norm_nonneg _) (by nlinarith))
  let F0 : C(unitInterval × unitInterval, XIn D ι) :=
    ⟨fun v => ⟨(t v.1, _), key v.1 v.2⟩, Continuous.subtype_mk ((ct.comp continuous_fst).prodMk
      (Continuous.mul (by fun_prop) (cw.comp continuous_fst))) _⟩
  let F := (xj D ι).comp F0
  let T : C(unitInterval, TubeAboutPowerCurve D ι) := F.comp ⟨fun s => (s, 1), by fun_prop⟩
  let l : C(unitInterval, TubeAboutPowerCurve D ι) := F.comp ⟨fun s => (0, s), by fun_prop⟩
  have hb : ∀ s, γ s = F (s, 0) := fun s => Subtype.ext (Subtype.ext (by
    rw [(h s).1]; simp [F, F0, xj]))
  have e := sq _ F γ l T l fun s => ⟨hb s, rfl, rfl, Subtype.ext (Subtype.ext (by
    simp [l, F, F0, xj, t01, w01]))⟩
  have hT : ∀ s, (T s).1.1 = (t s, t s ^ d + c * w s) := fun s => by simp [T, F, F0, xj]
  have e' : n.ψ (π⁻¹ * curveClass₂ γ * π) = n.ψ ((curveClass₂ l * π)⁻¹ * curveClass₂ T * (curveClass₂ l * π)) := by
    rw [eq_mul_inv_of_mul_eq e]; congr 1; group
  refine ⟨fun s => c * w s, ⟨_, ⟨by simp [t01, w01], by simp [t01, w01], rfl, T, T,
    fun s => ⟨hT s, hT s⟩, _, P.mul (clc_mem_p l (hb 0).symm rfl) hπ, e', e'⟩, rfl⟩, fun s => ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg c0.le]
  nlinarith [mul_le_mul_of_nonneg_left (hC s trivial) c0.le, mul_pos c0 hε]
end

theorem k0_holds₂ : K0 := fun L xc K _ ι d f h1 h2 h3 h4 h5 D y a ht => by
  obtain ⟨-, -, -, τ, υ, e, hτ, -, he, e0, e1, -⟩ := L.th K ι d f h1 h2 h3 h4 h5 D y a
  let vl : C(TubeAboutPowerCurve D ι, FormSurface ι D.SurfaceFormSet) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨pathConnectedSpace_Nb D ι L.lib.b L.rt h5, ?_, fun θ n => ?_⟩
  · obtain ⟨-, σ, -, hσ⟩ := exists_projection_and_section D ι L.rt h5
    have hl := (σ ⟨_, (not_mem_range_xc_iff_not_bad D ι _).2 (not_bad_of_typ D ι ht)⟩).2
    rw [hσ] at hl
    have pc := ((xc K ι d f h1 h2 h3 h4 h5).2 D y ht).2.1
    filter_upwards [Ioo_mem_nhdsGT hl.1] with θ hθ
    have hθ' := discMeetsSingleCurve_mono hl hθ.1 hθ.2.le
    let v : XIn D ι := ⟨(ι y.1, θ), by
      rw [Complex.norm_real, Real.norm_of_nonneg hθ.1.le]; exact hθ'⟩
    obtain ⟨π, hπ⟩ := xa_ne a.b (xj D ι v).1
    exact ⟨⟨xj D ι v, π, _, ht, hθ', ⟨rfl, hπ⟩,
      (vl.comp (xj D ι)).comp ((rotationHomotopy D ι).evalAt v).toContinuousMap, fun _ => rfl, rfl⟩⟩
  let j : C(TubeAboutPowerCurve D ι, PuncturedLineFamily τ) := ((PuncturedLineFamily.pr υ).comp e).comp vl
  have j1 : ∀ z, (j z).1.1.1 = z.1.1.1 := fun z => (he z.1).1
  have j2 : ∀ z, (j z).1.2 = z.1.1.2 := fun z => (he z.1).2.1
  have hm : ∀ (z : TubeAboutPowerCurve D ι) (s : ℝ), z.1.1.1 ^ d + (z.1.1.2 - z.1.1.1 ^ d) * unitCirclePoint₂ s ∉
      range (τ (j z).1.1).1 := by
    rintro z s ⟨g, hg⟩
    rw [hτ, j1] at hg
    have hn : ‖g.1.eval₂ ι z.1.1.1 - z.1.1.1 ^ d‖ = ‖z.1.1.2 - z.1.1.1 ^ d‖ := by
      rw [hg, add_sub_cancel_left, norm_mul, xa_norm, mul_one]
    by_cases k : g.1 = X ^ d
    · refine z.1.2 _ (Or.inl (Or.inr ⟨g, rfl⟩)) ?_
      rw [fv_g1_sub]
      rw [k] at hn ⊢
      simp only [eval₂_X_pow, sub_self, norm_zero] at hn ⊢
      exact norm_eq_zero.1 hn.symm
    · exact (z.2 g g.2 k).ne' hn
  let H : j.Homotopy j :=
    { toFun := fun w => ⟨((j w.2).1.1, w.2.1.1.1 ^ d + (w.2.1.1.2 - w.2.1.1.1 ^ d) * unitCirclePoint₂ w.1),
        hm w.2 w.1⟩
      continuous_toFun := Continuous.subtype_mk
        ((((PuncturedLineFamily.pr τ).comp j).continuous.comp continuous_snd).prodMk (by fun_prop)) _
      map_zero_left := fun z => Subtype.ext (Prod.ext rfl (by simp [unitCirclePoint_apply_zero, j2]))
      map_one_left := fun z => Subtype.ext (Prod.ext rfl (by simp [unitCirclePoint_apply_one, j2])) }
  have hrot := fun v w => (L.lib.ta.homotopy_holds _ _ _ _ H v w).2
  have orb : ∀ (δ : C(unitInterval, TubeAboutPowerCurve D ι)) (t η : ℂ), (∀ s, (δ s).1.1 = (t, t ^ d + η * unitCirclePoint₂ s)) →
      profinitePathMap j (curveClass₂ δ) = cls (H.evalAt (δ 0)) := fun δ t η h => by
    rw [xa_cls]
    refine profinitePathMap_clc_of_apply_eq _ _ _ fun s => Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · show _ = (j (δ 0)).1.1.1
      rw [j1, j1, h, h]
    · show _ = (δ 0).1.1.1 ^ d + ((δ 0).1.1.2 - (δ 0).1.1.1 ^ d) * unitCirclePoint₂ s
      rw [j2, h, h]; simp [unitCirclePoint_apply_zero]
  have hψ : ∀ p, (a.Φ (n.ψ p)).2.1 =
      (profinitePathMap a.f1 n.π)⁻¹ * profinitePathMap (PuncturedLineFamily.up τ) (profinitePathMap j p) * profinitePathMap a.f1 n.π := fun p => by
    show profinitePathMap a.f1 (n.π⁻¹ * profinitePathMap vl p * n.π) = _
    rw [map_mul, map_mul, map_inv, ← profinitePathMap_comp, ← profinitePathMap_comp, e1]; rfl
  let μ := (xj D ι).comp ((rotationHomotopy D ι).evalAt n.v0).toContinuousMap
  have μ0 : μ 0 = n.b := (congrArg (xj D ι) ((rotationHomotopy D ι).evalAt n.v0).source).trans (xj_v0_eq_b n)
  have μ1 : μ 1 = n.b := (congrArg (xj D ι) ((rotationHomotopy D ι).evalAt n.v0).target).trans (xj_v0_eq_b n)
  have em : n.m = a.Φ (n.ψ (curveClass₂ μ)) := by
    rw [m_eq_image_rotationHomotopy_class n, xa_cls, profinitePathMap_clc_of_apply_eq _ _ μ fun _ => rfl]
  have em2 : n.m.2.1 =
      (profinitePathMap a.f1 n.π)⁻¹ * profinitePathMap (PuncturedLineFamily.up τ) (cls (H.evalAt n.b)) * profinitePathMap a.f1 n.π := by
    rw [em, hψ, orb μ (ι y.1) θ fun _ => rfl, μ0]
  have th : ∀ p ∈ ProfiniteFundamentalGroup n.b, a.Φ (n.ψ p) ∈ a.SubgroupOfMeridian n.m := fun p hp => by
    refine ⟨k0_H n p hp, trivial, Subgroup.mem_centralizer_singleton_iff.2 ?_, trivial⟩
    have := congrArg (profinitePathMap (PuncturedLineFamily.up τ)) (hrot _ _ p (mem_Pi.1 hp))
    rw [map_mul, map_mul] at this
    rw [hψ, em2]
    simp only [mul_assoc, mul_inv_cancel_left]
    rw [← mul_assoc (profinitePathMap _ (profinitePathMap j p)), this, mul_assoc]
  refine ⟨?_, ?_, th, fun u v p q h => ?_, fun t g h ε hε => ?_, fun t η u p q h => ?_⟩
  · obtain ⟨γ, h, e⟩ := n.hm
    have : γ 0 = n.b.1 := Subtype.ext (by rw [h, n.hb.1]; simp [unitCirclePoint_apply_zero])
    exact ⟨_, ⟨γ, γ, fun s => ⟨h s, h s⟩, n.π, this ▸ n.hb.2, rfl, rfl⟩, e⟩
  · have := th _ (mem_Pi.2 (clc_mem_p μ μ0 μ1))
    rwa [← em] at this
  · obtain ⟨k, r, hr, rfl⟩ := Pr_and_exists_eq_psi_of_Lo n h
    exact ⟨k, th r hr⟩
  · obtain ⟨w, k1, k2⟩ := exists_up_norm_lt_of_inn n L.sq h hε
    obtain ⟨w', -, hl⟩ := h
    exact ⟨w, k1, fun s => ⟨k2 s, (not_bad_iff_fv_ne_zero D ι L.rt h5 _).2 fun g hg hn =>
      (hl s).2.2 g hg hn _ (Metric.mem_closedBall_self (norm_nonneg _))⟩⟩
  · obtain ⟨-, -, h0, γ, δ, h, π, hπ, -, rfl⟩ := h
    have : γ 0 = δ 0 := Subtype.ext (Subtype.ext ((h 0).1.trans (h0.trans (h 0).2.symm)))
    rw [this] at hπ
    constructor
    · show profinitePathMap a.f0 (n.π⁻¹ * profinitePathMap vl (π⁻¹ * curveClass₂ δ * π) * n.π) = 1
      have : profinitePathMap a.f0 (profinitePathMap vl (curveClass₂ δ)) = 1 := by
        rw [← profinitePathMap_comp, profinitePathMap_clc_of_apply_eq _ δ ((a.f0.comp vl).comp δ) fun _ => rfl]
        refine xa_const _ (a.f0 (δ 0).1) fun s => ?_
        rw [e0]
        refine congrArg (inc _) (Subtype.ext ((j1 _).trans (Eq.trans ?_ (j1 _).symm)))
        rw [(h s).2, (h 0).2]
      simp [this]
    · rw [hψ, em2, map_mul (profinitePathMap j), map_mul (profinitePathMap j), map_inv (profinitePathMap j),
        orb δ t η fun s => (h s).2, mul_assoc _ _ (profinitePathMap j π),
        ← hrot _ _ π hπ, inv_mul_cancel_left]

end PadicSections.GrothendieckTeichmullerTheory.X
