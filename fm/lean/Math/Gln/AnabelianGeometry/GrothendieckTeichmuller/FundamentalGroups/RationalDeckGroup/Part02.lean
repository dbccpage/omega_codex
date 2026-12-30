import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Part04
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem coord_sub_intVector_ne_zero {K : Type} (y : X K) (u : K) (q : Fin 2 → ℤ) : y.1.2 u - rv q ≠ 0 := fun c =>
  y.2.1 u (by rw [sub_eq_zero.1 c]; exact lattice_one_intVector q)

theorem isPairTwist_of_half_circle (L : BaseFacts) (e : El) {K : Type} [Finite K] (y : X K) (u : K) (q : Fin 2 → ℤ) g w
    (h : e.IsHalfTurnCircle 1 u (rv q) y g) (hw : IsLatticeClassLabel (rv q) w) : IsPairTwist (.inr u) w (e.Wm K y) g := by
  obtain ⟨hd, γ, hγ, rfl⟩ := h
  have h0 := coord_sub_intVector_ne_zero y u q
  obtain ⟨Φ, hΦ⟩ := exists_rotation_family y.1.2 u (rv q) _ h0 hd
  have hy : γ 0 = y := Subtype.ext (Prod.ext (hγ 0).1 (by rw [(hγ 0).2]; simp [rot_zero_apply]))
  generalize y.1.2 u - rv q = h at *
  obtain ⟨ε, e0, hε⟩ := isPairTwist_small_loop L e (⟨(I, y.1.2), y.2⟩ : X K) rfl u q w hw
  obtain ⟨r, hr, r0, r1⟩ : ∃ r : ℝ, ‖zz Complex.I (r • h) ^ 2‖ < ε ∧ r ∈ Set.Ioc (0 : ℝ) 1 := by
    have c : Continuous fun r : ℝ => ‖zz Complex.I (r • h) ^ 2‖ := by unfold zz; fun_prop
    have : ∀ᶠ r in 𝓝 (0 : ℝ), ‖zz Complex.I (r • h) ^ 2‖ < ε :=
      c.continuousAt.eventually_lt continuousAt_const (by simpa [zz] using e0)
    exact ((this.filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT one_pos)).exists
  let σ : Path I y.1.1 := PathConnectedSpace.somePath _ _
  let ρ : C(unitInterval, Set.Ioc (0 : ℝ) 1) := ⟨fun t => ⟨max r t, lt_max_of_lt_left r0,
    max_le r1 t.2.2⟩, by fun_prop⟩
  let H : C(unitInterval × unitInterval, PlaneConfiguration (Fin 3 ⊕ K)) :=
    ⟨fun z => ValueConfiguration e K (Φ (σ z.1, ρ z.1, Real.pi * z.2)), by fun_prop⟩
  have hc : ∀ t, H (t, 1) = H (t, 0) := fun t => by
    refine valueConfiguration_reflect e y.1.2 _ _ u q _ (by rw [(hΦ _).1, (hΦ _).1]) (hΦ _).2 ?_
    rw [(hΦ _).2, ← smul_neg, ← rot_add_pi]
    simp
  let l : Path (H (0, 0)) (H (0, 0)) := ⟨⟨fun s => H (0, s), by fun_prop⟩, rfl, hc 0⟩
  have hl := hε _ _ l (pow_ne_zero _ fun c => smul_ne_zero r0.ne' h0 (eq_zero_of_periodCoord_I_eq_zero c)) hr fun s => by
    have e1 := hΦ (σ 0, ρ 0, Real.pi * s)
    have e2 : (ρ 0).1 = r := max_eq_left r0.le
    rw [e2] at e1
    refine (valueConfiguration_update e ⟨(I, y.1.2), y.2⟩ _ u _ (e1.1.trans σ.source) e1.2).trans ?_
    congr 1
    have e3 : zz Complex.I (r • h) ^ 2 * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) =
        zz Complex.I (r • rot (Real.pi * s) h) ^ 2 := by
      rw [zz_I_smul, zz_I_smul, zz_rot_eq_exp_mul, mul_pow, mul_pow, mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    rw [e3]
    rcases sqrtInPlane_sq_eq_or_eq_neg (r • rot (Real.pi * s) h) with c | c <;> rw [c]
    refine (pillowcase_even_at_intVector e.pillowcaseCoordinate₂ _ q _ ?_).symm
    have := (Φ (σ 0, ρ 0, Real.pi * s)).2.1 u
    rwa [e1.2, Function.update_self] at this
  rw [gmap_cls_eq_cls_map] at hl
  rw [← hy, El.w, curveClass₂, gmap_cls_eq_cls_map]
  refine isClusterTwist_of_free_homotopy L.ta.homotopy_holds _ (mk.comp H) (fun t => congrArg mk (hc t)) _ (fun _ => rfl) hl _
    fun s => ?_
  change e.Wm K (γ s) = mk (ValueConfiguration e K _)
  rw [Wm_eq_mk_valueConfiguration]
  congr 2
  refine Subtype.ext (Prod.ext ((hγ s).1.trans ((hΦ _).1.trans σ.target).symm) ?_)
  have e2 : (ρ 1).1 = 1 := max_eq_right r1
  rw [(hγ s).2, (hΦ _).2, e2]
  simp

theorem om_eq_oo_neg_one_of_Ci (e : El) {K : Type} [Finite K] (y : X K) (u : K) (q : Fin 2 → ℤ) g
    (h : e.IsHalfTurnCircle 1 u (rv q) y g) : e.om y u g = oo (-1) (zv q) := by
  obtain ⟨hd, γ, hγ, rfl⟩ := h
  have hy : γ 0 = y := Subtype.ext (Prod.ext (hγ 0).1 (by rw [(hγ 0).2]; simp [rot_zero_apply]))
  have hk : IsDeckRelated (γ 0) (γ 1) 1 (Function.update 1 u (-1)) (Function.update 0 u q) := by
    refine ⟨fun i j => by simp, by rw [one_smul, (hγ 0).1, (hγ 1).1], fun i => ?_⟩
    rw [hy, (hγ 1).2]
    funext k
    by_cases c : i = u
    · subst c
      fin_cases k <;> simp [rm, rot, rv, vecHead, vecTail] <;> ring
    · simp [rm, c]
  have := e.auxiliaryActionDatum K _ _ (⟨γ, rfl, rfl⟩ : Path (γ 0) (γ 1)) _ _ _ u hk
  rw [← hy]
  refine this.trans ?_
  unfold oo
  congr 1
  · simp
  · funext k; simp [zv]

theorem exists_half_circle_sq (e : El) {K : Type} [Finite K] (y : X K) (u : K) (q : Fin 2 → ℤ)
    (hd : ∀ v, v ≠ rv q → ‖zz Complex.I (v - rv q)‖ ≤ ‖zz Complex.I (y.1.2 u - rv q)‖ →
      IsAdmissibleTuple (Function.update y.1.2 u v)) :
    ∃ g, e.IsHalfTurnCircle 1 u (rv q) y g ∧ ∀ g', e.IsHalfTurnCircle 2 u (rv q) y g' → g' = g * g := by
  obtain ⟨Φ, hΦ⟩ := exists_rotation_family y.1.2 u (rv q) _ (coord_sub_intVector_ne_zero y u q) hd
  let o : Set.Ioc (0 : ℝ) 1 := ⟨1, one_pos, le_rfl⟩
  let γ : C(unitInterval, X K) := ⟨fun s => Φ (y.1.1, o, Real.pi * s), by fun_prop⟩
  refine ⟨_, ⟨hd, γ, fun s => ⟨(hΦ _).1, (hΦ _).2.trans (by simp [o])⟩, rfl⟩, ?_⟩
  rintro _ ⟨_, δ, hδ, rfl⟩
  have c : ∀ γ : C(unitInterval, X K), e.w (curveClass₂ γ) = curveClass₂ ((e.Wm K).comp γ) := fun γ => by
    rw [El.w, curveClass₂, gmap_cls_eq_cls_map]; rfl
  rw [c, c]
  refine curveClass_double_eq_mul_self (fun t => e.Wm K (Φ (y.1.1, o, Real.pi * t))) (fun t => ?_) _ _ (fun _ => rfl)
    fun s => congrArg (e.Wm K) (Subtype.ext (Prod.ext ((hδ s).1.trans (hΦ (_, _)).1.symm) ?_))
  · simp only [Wm_eq_mk_valueConfiguration]
    refine congrArg mk (valueConfiguration_reflect e y.1.2 _ _ u q _ (by rw [(hΦ _).1, (hΦ _).1]) (hΦ _).2 ?_)
    rw [(hΦ _).2, ← smul_neg, ← rot_add_pi, mul_add, mul_one]
  · rw [(hδ s).2, (hΦ _).2]
    simp [o, mul_assoc, mul_left_comm]

theorem C1_of_K0_K1_K2_RK (L : BaseFacts) (k0 : K0) (k1 : K1) (k2 : K2) (rk : ForgetTransportLiftCompatibility) : C1 := by
  intro e K _ x u q
  refine ⟨exists_isLatticeClassLabel K q, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, -⟩ := k1 e K x u
    have := pathConnectedSpace_of_embedding_codiscrete _ h1 h2
    have h3 := h2 (zz Complex.I (rv q))
    obtain ⟨ε, e0, hε⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h3)
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := (h3.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ e0))).exists
    obtain ⟨g, hg, -⟩ := exists_half_circle_sq e y.1 u q fun v hv hn => by
      rw [zz_sub₂, zz_sub₂, ← dist_eq_norm, ← dist_eq_norm] at hn
      obtain ⟨y', hy'⟩ := hε (hn.trans_lt hy) fun c => hv (zz_injective₂ c)
      convert y'.1.2
      funext i
      by_cases c : i = u
      · rw [c, Function.update_self, zz_injective₂ hy']
      · rw [Function.update_of_ne c, y.2.2 i c, y'.2.2 i c]
    exact ⟨_, y, PathConnectedSpace.somePath _ _, g, hg, rfl⟩
  · rintro _ w ⟨y, p, g, hg, rfl⟩ hw
    have hp : (profinitePathMap (fb x u) (cls p))⁻¹ ∈ P y.1 x := P.inv (P.map (fb x u) (cls_mem p))
    have hx := isPairTwist_of_half_circle L e y.1 u q g w hg hw
    have e1 : (e.w (profinitePathMap (fb x u) (cls p)))⁻¹ * g * e.w (profinitePathMap (fb x u) (cls p)) =
        e.w (profinitePathMap (fb x u) (cls p))⁻¹ * g * (e.w (profinitePathMap (fb x u) (cls p))⁻¹)⁻¹ := by
      simp [El.w]
    rw [e1]
    refine ⟨hw.imp And.left fun ⟨k, h, _⟩ => ⟨k, h⟩, isClusterTwist_conj_path hx (P.map _ hp), ?_⟩
    rw [(rk e K y.1 u).2.2.2 x _ hp g, om_eq_oo_neg_one_of_Ci e y.1 u q g hg]
    obtain ⟨b, γ, -, t, ht, rfl⟩ := hx
    exact mem_Pi.2 (P.mul (P.mul ht (P.map mk (cls_mem γ))) (P.inv ht))
  · rintro _ ⟨y, p, g', hg', rfl⟩
    obtain ⟨g, hg, h⟩ := exists_half_circle_sq e y.1 u q hg'.1
    exact ⟨_, ⟨y, p, g, hg, rfl⟩, by rw [h g' hg']; group⟩

end PadicSections.GrothendieckTeichmullerTheory.R
