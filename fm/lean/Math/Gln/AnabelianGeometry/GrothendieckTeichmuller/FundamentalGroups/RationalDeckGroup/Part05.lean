import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Part03
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem pole_imp_Lat_one {v : V} (h : Pole v) : Lat 1 v := fun k => by
  obtain ⟨m, hm⟩ := h k
  fin_cases k
  · exact ⟨2 * m, by simp at hm ⊢; linarith⟩
  · exact ⟨2 * m + 1, by simp at hm ⊢; linarith⟩

theorem rot_zero_angle (h : V) : rot 0 h = h := by
  funext k; fin_cases k <;> simp [rot]

theorem exists_scaled_rotation_family {K : Type} (A : K → V) (u : K) (q h : V) (h0 : h ≠ 0)
    (hd : ∀ v, v ≠ q → ‖zz Complex.I (v - q)‖ ≤ ‖zz Complex.I h‖ → IsAdmissibleTuple (Function.update A u v)) :
    ∃ Φ : C(ℍ × Set.Ioc (0 : ℝ) 1 × ℝ, X K), ∀ z, (Φ z).1.1 = z.1 ∧
      (Φ z).1.2 = Function.update A u (q + z.2.1.1 • rot z.2.2 h) := by
  have hz : zz Complex.I h ≠ 0 := fun c => h0 (eq_zero_of_periodCoord_I_eq_zero c)
  have hn : ∀ (r : Set.Ioc (0 : ℝ) 1) θ, ‖zz Complex.I (q + r.1 • rot θ h - q)‖ =
      r.1 * ‖zz Complex.I h‖ := fun r θ => by
    rw [add_sub_cancel_left, zz_I_smul, zz_rot_eq_exp_mul]
    simp [abs_of_pos r.2.1]
  refine ⟨⟨fun z => ⟨(z.1, Function.update A u (q + z.2.1.1 • rot z.2.2 h)), hd _ (fun c => ?_) ?_⟩,
    ?_⟩, fun _ => ⟨rfl, rfl⟩⟩
  · have := hn z.2.1 z.2.2
    rw [c, sub_self] at this
    exact (mul_pos z.2.1.2.1 (norm_pos_iff.2 hz)).ne (by simpa [zz] using this)
  · rw [hn]; exact mul_le_of_le_one_left (norm_nonneg _) z.2.1.2.2
  · refine Continuous.subtype_mk (continuous_fst.prodMk (continuous_const.update u ?_)) _
    unfold rot
    fun_prop

def ValueConfigurationMap (e : El) (K : Type) : C(X K, PlaneConfiguration (Fin 3 ⊕ K)) :=
  ⟨fun x => ⟨tup e.W x, tup_injective _ e.pillowcaseCoordinate₂ x⟩, (continuous_tup _ e.pillowcaseCoordinate₂ K).subtype_mk _⟩

theorem Wm_eq_mk_valueConfigurationMap (e : El) {K : Type} [Finite K] (x : X K) : e.Wm K x = mk (ValueConfigurationMap e K x) := by
  obtain ⟨a, ha, h⟩ := e.cov.rep K x
  rw [h]; congr 1; exact Subtype.ext ha

theorem valueConfigurationMap_update (e : El) {K : Type} (x y : X K) (u : K) (v : V) (h1 : y.1.1 = x.1.1)
    (h2 : y.1.2 = Function.update x.1.2 u v) :
    (ValueConfigurationMap e K y).1 = Function.update (tup e.W x) (.inr u) (e.W x.1.1 v) := by
  funext i
  change tup e.W y i = _
  rcases i with k | i
  · simp [tup, h1]
  · by_cases h : i = u
    · simp [tup, h1, h2, h]
    · simp [tup, h1, h2, h]

theorem Lat_two_sub_or_add_of_eq_sign_smul_add (v : V) (s : ℤˣ) (t : Fin 2 → ℤ) (q : V) (hq : q = ((s : ℤ) : ℝ) • v + (2 : ℝ) • rv t) :
    (Lat 2 (q - v) ∨ Lat 2 (q + v)) ∧ (Lat 1 q → Lat 1 v) := by
  subst hq
  rcases Int.units_eq_one_or s with rfl | rfl
  · refine ⟨.inl fun k => ⟨t k, by simp [rv]⟩, fun c k => ?_⟩
    obtain ⟨m, hm⟩ := c k
    exact ⟨m - 2 * t k, by simp [rv] at hm ⊢; linarith⟩
  · refine ⟨.inr fun k => ⟨t k, by simp [rv]⟩, fun c k => ?_⟩
    obtain ⟨m, hm⟩ := c k
    exact ⟨2 * t k - m, by simp [rv] at hm ⊢; linarith⟩

theorem isClusterTwist_pair_small_loop (L : BaseFacts) (e : El) {K : Type} [Finite K] (x : X K) (hx : x.1.1 = I) (u j : K)
    (q : V) (hq : (Lat 2 (q - x.1.2 j) ∨ Lat 2 (q + x.1.2 j)) ∧ (Lat 1 q → Lat 1 (x.1.2 j))) :
    ∃ ε > 0, ∀ (z : ℂ) (a : PlaneConfiguration (Fin 3 ⊕ K)) (γ : Path a a), z ≠ 0 → ‖z‖ < ε →
      (∀ s, (γ s).1 = Function.update (tup e.W x) (.inr u)
        (e.W I (q + ComplexToPlane (z * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)))))) →
      IsClusterTwist {.inr u, .inr j} (mk a) (profinitePathMap mk (cls γ)) := by
  have hi := tup_injective _ e.pillowcaseCoordinate₂ x
  have hid : Tendsto (fun w : ℂ => w) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  suffices h : _ ∧ _ by
    obtain ⟨ε, h0, h⟩ := isClusterTwist_small_circle L {.inr u, .inr j} 0 (tup e.W x) (.inr u)
      (fun z => e.W I (q + ComplexToPlane z)) h.1 h.2
    exact ⟨ε, h0, fun z a γ a1 a2 a3 => h z a γ a1 a2 fun s => by convert a3 s⟩
  have nl : ¬ Lat 1 q := fun c => x.2.1 j (hq.2 c)
  have hc : e.W I q = tup e.W x (.inr j) := by
    simpa [tup, hx] using
      (e.pillowcaseCoordinate₂.eq_iff _ _ _ (fun c => nl (pole_imp_Lat_one c)) (fun c => x.2.1 j (pole_imp_Lat_one c))).2 hq.1
  have hz : Tendsto ComplexToPlane (𝓝[≠] 0) (𝓝 0) :=
    squeeze_zero_norm (fun z => (norm_le_norm_zz_I _).trans (le_of_eq (by rw [zz_complexToPlane])))
      (tendsto_zero_iff_norm_tendsto_zero.1 hid)
  obtain ⟨U, r, hr, uc, un, ue⟩ := e.pillowcaseCoordinate₂.loc1 q nl
  have hb := Metric.ball_mem_nhds (0 : V) hr
  have hl : Tendsto (fun w => (e.W I (q + ComplexToPlane w) - tup e.W x (.inr j)) / w) (𝓝[≠] 0) (𝓝 (U 0)) := by
    refine ((uc.continuousAt hb).tendsto.comp hz).congr' ?_
    filter_upwards [hz hb, self_mem_nhdsWithin] with w h1 h2
    have h2 : w ≠ 0 := h2
    have h3 : ComplexToPlane w ≠ 0 := fun e => h2 (by rw [← zz_complexToPlane w, e]; simp [zz])
    rw [ue _ h1 h3, zz_complexToPlane, hc]
    simp [h2]
  refine ⟨fun i k a b c => ⟨hi.ne c, ?_⟩, fun k hk => ?_⟩
  · simp only [Set.mem_insert_iff, a, b, false_or, Set.mem_singleton_iff, zero_add,
      ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact (c rfl).elim
  by_cases h : k = .inr j
  · subst h
    exact ⟨U 0, un 0 (Metric.mem_ball_self hr), by simpa using hl⟩
  · refine ⟨tup e.W x (.inr j) - tup e.W x k, sub_ne_zero.2 (hi.ne (Ne.symm h)), ?_⟩
    have := (hl.mul hid).add_const (tup e.W x (.inr j) - tup e.W x k)
    simp only [mul_zero, zero_add] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz : z ≠ 0 := hz
    simp [h, hk, hz]

theorem isClusterTwist_pair_of_circle (L : BaseFacts) (e : El) {K : Type} [Finite K] (y : X K) (u j : K) (hj : j ≠ u)
    (q : V) (hq : (Lat 2 (q - y.1.2 j) ∨ Lat 2 (q + y.1.2 j)) ∧ (Lat 1 q → Lat 1 (y.1.2 j)))
    (g : G (MM K)) (hg : e.IsHalfTurnCircle 2 u q y g) : IsClusterTwist {.inr u, .inr j} (e.Wm K y) g := by
  obtain ⟨hd, δ, hδ, rfl⟩ := hg
  have h0 : y.1.2 u - q ≠ 0 := fun c => by
    rw [← sub_eq_zero.1 c] at hq
    exact hq.1.elim (y.2.2 u j hj.symm).1 (y.2.2 u j hj.symm).2
  set h := y.1.2 u - q with hh
  have hz : 0 < ‖zz Complex.I h‖ := norm_pos_iff.2 fun c => h0 (eq_zero_of_periodCoord_I_eq_zero c)
  obtain ⟨Φ, hΦ⟩ := exists_scaled_rotation_family y.1.2 u q h h0 hd
  let x : X K := ⟨(I, y.1.2), y.2⟩
  obtain ⟨ε, e0, hε⟩ := isClusterTwist_pair_small_loop L e x rfl u j q hq
  obtain ⟨r, r0, r1, r2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r * ‖zz Complex.I h‖ < ε := by
    refine ⟨min 1 (ε / 2 / ‖zz Complex.I h‖), by positivity, min_le_left _ _, ?_⟩
    have := (le_div_iff₀ hz).1 (min_le_right 1 (ε / 2 / ‖zz Complex.I h‖))
    linarith
  let τ : Path (I : ℍ) y.1.1 := PathConnectedSpace.somePath _ _
  let ρ : C(unitInterval, Set.Ioc (0 : ℝ) 1) := ⟨fun t => ⟨r + t * (1 - r),
    by nlinarith [t.2.1], by nlinarith [t.2.2]⟩, by fun_prop⟩
  let F : C(unitInterval × unitInterval, X K) :=
    Φ.comp ⟨fun z => (τ z.1, ρ z.1, 2 * Real.pi * z.2), by fun_prop⟩
  have hF : ∀ t s, (F (t, s)).1.1 = τ t ∧ (F (t, s)).1.2 =
      Function.update y.1.2 u (q + (r + t * (1 - r)) • rot (2 * Real.pi * s) h) := fun t s => hΦ _
  have hc : ∀ t, F (t, 1) = F (t, 0) := fun t => Subtype.ext (Prod.ext
    ((hF t 1).1.trans (hF t 0).1.symm) (by rw [(hF t 1).2, (hF t 0).2]; simp [rot]))
  let γ : Path (ValueConfigurationMap e K (F (0, 0))) (ValueConfigurationMap e K (F (0, 0))) :=
    ⟨⟨fun s => ValueConfigurationMap e K (F (0, s)), by fun_prop⟩, rfl, congrArg (ValueConfigurationMap e K) (hc 0)⟩
  have h1 := hε (r * zz Complex.I h) _ γ
    (mul_ne_zero (by exact_mod_cast r0.ne') (norm_pos_iff.1 hz))
    (by simpa [abs_of_pos r0] using r2) (fun s => by
      refine (valueConfigurationMap_update e x (F (0, s)) u _ (by rw [(hF 0 s).1]; exact τ.source) (hF 0 s).2).trans ?_
      congr 3
      apply zz_injective₂
      rw [zz_complexToPlane, zz_I_smul, zz_rot_eq_exp_mul]
      push_cast
      rw [mul_right_comm (2 * (Real.pi : ℂ))]
      simp
      ring)
  rw [gmap_cls_eq_cls_map] at h1
  have hy : δ 0 = y := Subtype.ext (Prod.ext (hδ 0).1 (by rw [(hδ 0).2]; simp [rot_zero_angle, hh]))
  rw [El.w, curveClass₂, gmap_cls_eq_cls_map, ← hy]
  refine isClusterTwist_of_free_homotopy L.ta.homotopy_holds _ ((e.Wm K).comp F) (fun t => congrArg (e.Wm K) (hc t)) _
    (fun s => (Wm_eq_mk_valueConfigurationMap e _).symm) h1 _ fun s => congrArg (e.Wm K) (Subtype.ext (Prod.ext ?_ ?_))
  · exact (hδ s).1.trans ((hF 1 s).1.trans τ.target).symm
  · refine (hδ s).2.trans ((hF 1 s).2.trans ?_).symm
    simp

theorem exists_meridian_class (k1 : K1) (e : El) {K : Type} [Finite K] (x : X K) (u : K) (n : ℕ) (q : V) :
    ∃ m, e.IsMeridian n u q x m := by
  obtain ⟨he, hd, -⟩ := k1 e K x u
  have := pathConnectedSpace_of_embedding_codiscrete _ he hd
  have h := hd (zz Complex.I q)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨ε, e0, h⟩ := h
  obtain ⟨y, hy⟩ := @h (zz Complex.I q + (ε / 2 : ℝ)) (by simp [abs_of_pos e0, e0]) (by simp [e0.ne'])
  have hy : zz Complex.I (y.1.1.2 u - q) = (ε / 2 : ℝ) := by
    rw [zz_sub₂]; exact sub_eq_of_eq_add' hy
  have hD : ∀ v, v ≠ q → ‖zz Complex.I (v - q)‖ ≤ ‖zz Complex.I (y.1.1.2 u - q)‖ →
      IsAdmissibleTuple (Function.update y.1.1.2 u v) := fun v a b => by
    rw [hy, zz_sub₂, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at b
    obtain ⟨z, hz⟩ := @h (zz Complex.I v) (by rw [dist_eq_norm]; linarith) fun c => a (zz_injective₂ c)
    convert z.1.2
    funext i
    by_cases c : i = u
    · subst c; simpa using (zz_injective₂ hz).symm
    · rw [Function.update_of_ne c, y.2.2 i c, z.2.2 i c]
  obtain ⟨Φ, hΦ⟩ := exists_scaled_rotation_family y.1.1.2 u q _ (fun c => by
    rw [c] at hy
    have := congrArg Complex.re hy
    simp [zz] at this
    linarith) hD
  exact ⟨_, y, PathConnectedSpace.somePath _ _, _, ⟨hD,
    Φ.comp ⟨fun s => (y.1.1.1, ⟨1, one_pos, le_rfl⟩, n * Real.pi * s), by fun_prop⟩,
    fun s => ⟨(hΦ _).1, (hΦ _).2.trans (by simp)⟩, rfl⟩, rfl⟩

theorem C2_of_K0_K1_K2_RK (L : BaseFacts) (k0 : K0) (k1 : K1) (k2 : K2) (rk : ForgetTransportLiftCompatibility) : C2 := by
  intro e K _ x u j s t hj
  refine ⟨exists_meridian_class k1 e x u 2 _, ?_⟩
  rintro m ⟨y, p, g, hg, rfl⟩
  have h := isClusterTwist_pair_of_circle L e y.1 u j hj _ (Lat_two_sub_or_add_of_eq_sign_smul_add _ s t _ (by rw [y.2.2 j hj])) g hg
  have := isClusterTwist_conj_path h (P.inv (P.map (e.Wm K) (P.map (fb x u) (cls_mem p))))
  rwa [inv_inv] at this

end PadicSections.GrothendieckTeichmullerTheory.R
