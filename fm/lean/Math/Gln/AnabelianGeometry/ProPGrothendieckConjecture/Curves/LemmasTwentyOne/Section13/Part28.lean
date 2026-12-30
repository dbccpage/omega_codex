import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part29

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.W ProPGrothendieck.CurveTowers.U.M Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su cu DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.B (Lw mem_Lk_iff isOpen_Lk abv_p_eq_inv conj_mem_normal_closure_powers lt_cl)
open AbsoluteGrothendieck.L0 (Qb)
theorem mc_of (_ : CurveTowers.T.B.GenusOneAuxiliaryLemma) (lu : CurveTowers.T.K.SmoothLayersFormModPower) (rm : CurveTowers.T.K.SmallSizesGiveTotalInertia) (_ : M.LimitCurveAuxiliaryStatement) (db : M.EllipticAuxiliaryLemma) (dy : M.UnramifiedRootsLemma) : M.EllipticCircleLemma := by
  intro q
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((continuous_pow (q ^ 2)).continuousAt.eventually_lt_const (show (1 : ℝ) ^ q ^ 2 < 2 by simp))] with β β1 β2
  intro p hp Y T N md r S mk V t t' e cv ab ok eO l v ζ a α ϖ R X pq na vc hζ _ _ ⟨hU, ft, g0, hR⟩ sz ⟨dp, r1, r2, _, c1, i, c2⟩
  subst pq
  obtain ⟨⟨s, s1, s2⟩, z1, z2⟩ := sz 0 v (AbsoluteValue.ext fun x => congrArg v (show x = T.af (_ ^ 0) x by rw [pow_zero, tower_action_one]))
  have lk : ∀ k, TowerLevelSubgroup t t' a k = CurveTowers.T.B.CharacterLevelSubgroup₂ l.s k := fun k => Subgroup.ext fun d => by
    rw [mem_Lk_iff]
    exact ⟨fun o => ⟨hU.ge (level_antitone₂ a k.zero_le o), (ft ⟨d, _⟩).2 ▸ (mem_lv_iff_pow_dvd.1 o).2⟩, fun ⟨o, o'⟩ => mem_lv_iff_pow_dvd.2 ⟨(mem_lv_iff_pow_dvd.1 (hU.le o)).1, ((ft ⟨d, o⟩).2 ▸ o' :)⟩⟩
  have le : t.ker ⊓ t'.ker ≤ l.U.toSubgroup := hU ▸ ker_inf_ker_le_level a 0
  rw [← hU] at dp c1 c2 z2
  rw [lk] at s1 z2 c1 c2
  replace β1 : 1 < β := β1
  have p2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.2 hp.1.two_le
  have q2 : 2 ≤ p ^ 2 := hp.1.two_le.trans (Nat.le_self_pow two_ne_zero p)
  have r0 : 0 < ‖α * ϖ‖ := (inv_pos.2 (by linarith)).trans_le r1
  have r3 : (p : ℝ)⁻¹ ≤ ‖α * ϖ‖ ^ p ^ 2 := (inv_anti₀ (by positivity) (β2.le.trans p2)).trans ((inv_pow β _).symm.trans_le (pow_le_pow_left₀ (by positivity) r1 _))
  have r4 : (p : ℝ)⁻¹ < ‖α * ϖ‖ := r3.trans_lt (pow_lt_self_of_lt_one₀ r0 r2 q2)
  obtain ⟨α0, ϖ0⟩ := mul_ne_zero_iff.1 (norm_pos_iff.1 r0)
  have := tower_isGalois_fixedField_top T
  have ga : IsGalois (fx (Qb p) T.af l.U) T.KK := IsGalois.tower_top_intermediateField (extendScalars (tower_fixedField_top_le T l.U))
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  obtain ⟨a1, a2, -⟩ := ok.2.2 l.U le
  obtain ⟨y0, -, dx, -⟩ := w2_S ok le
  have x0 : e.D (e.x l.U) ≠ 0 := dx ▸ mul_ne_zero two_ne_zero y0
  have xL : e.D (e.x l.U) ∈ fx (Qb p) T.af l.U := by rw [dx, two_mul]; exact add_mem (coordinates_mem_fixed ok le).2 (coordinates_mem_fixed ok le).2
  obtain ⟨b1, b2, -⟩ := db p _ v e.D _ Y.odd na vc _ _ _ X ϖ _ a2 a1 inferInstance x0 dp
  rw [← dx, mul_div_cancel_right₀ _ x0] at b2
  have X0 := (b1 xL).2.2.2.1
  obtain ⟨D, hD⟩ : ∃ D, D = (e.D X)⁻¹ • e.D := ⟨_, rfl⟩
  rw [← hD]
  replace hD : ∀ b, D b = e.D b / e.D X := fun b => by rw [hD, div_eq_inv_mul]; rfl
  have D1 : D X = 1 := by rw [hD, div_self X0]
  have D0 : D (e.x l.U) ≠ 0 := hD _ ▸ div_ne_zero x0 X0
  have sm := (db p _ v D _ Y.odd na vc _ _ _ X ϖ _ a2 a1 inferInstance D0 dp).1 (hD _ ▸ div_mem xL ((b1 xL).2.2.2.2 _ (b1 xL).1.1).1)
  have vX : v X = 1 := by simpa using dp.2.1 0
  obtain ⟨⟨I, eI, -, iv⟩, -, ly, ku⟩ := lu p Y T v D ζ l.U X na vc hζ sm
  have i1 : DistinguishedElements T v ∩ l.U ⊆ CurveTowers.T.B.CharacterLevelSubgroup₂ l.s 1 := fun d o => c1 d o.2 (iv d (eI.ge o.1))
  have vs : ∀ (c : Qb p) x, v (c • x) = ‖c‖ * v x := fun c x => by rw [Algebra.smul_def, map_mul, vc]
  refine ⟨sm, fun ϱ e0 e1 => ⟨rm p Y T v e.D ζ ⟨_, isOpen_Lk l.cl.2.1 l.k⟩ s na vc hζ s1 l.N (mc_le l) (lt_cl _ _) ⟨fun _ m u => conj_mem_normal_closure_powers _ _ (Subgroup.map_subtype_le _ u.2) m⟩ fun y y1 y2 y3 => ?_,
    D1, vX, e0 ▸ r2, e0 ▸ r3, fun k => ⟨e1 k, ?_⟩, i1, ?_⟩⟩
  · by_cases y0 : y = 0
    · exact y0 ▸ zero_mem _
    refine z2 y ⟨y0, y2, fun W pl => (unramified_or_conjugatePlaces cv l g0 y1 pl).imp_right ?_⟩ (tower_mem_fixedField_iff₂.1 y1 _ (Subgroup.le_topologicalClosure _ ⟨_, Subgroup.subset_normalClosure (Set.mem_range_self 1), rfl⟩)) ?_
    · rintro (o | ⟨-, m, j, o⟩)
      exacts [⟨_, hR ▸ .inl rfl, o⟩, ⟨_, hR ▸ .inr ⟨m, j, rfl⟩, o⟩]
    have : v (α⁻¹ • (p * e.D y / y)) ≤ β / p := by
      rw [vs, mul_div_assoc, map_mul, abv_p_eq_inv vc, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 α0)]
      exact (mul_le_mul_of_nonneg_left (y3.trans s2) (by positivity)).trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (v.nonneg _) this 2) (by positivity)).trans ?_
    rw [show (β / p) ^ 2 * p = β ^ 2 / p by field_simp, div_le_one (by positivity)]
    exact (pow_le_pow_right₀ β1.le q2).trans (β2.le.trans p2)
  · rw [e0]
    have n0 : ∀ b, v (b - 1 - (α * ϖ) • X) < ‖α * ϖ‖ → b ≠ 0 := fun b o b0 => by
      have := (na _ ((α * ϖ) • X)).trans_lt (max_lt (o.trans r2) (by rwa [vs, vX, mul_one]))
      simp [b0] at this
    rcases eq_or_ne k 0 with rfl | k0
    · have o : v ((1 + (α * ϖ) • X) - 1 - (α * ϖ) • X) < ‖α * ϖ‖ := by rwa [add_sub_cancel_left, sub_self, map_zero]
      refine ⟨_, ⟨n0 _ o, fun d => ?_⟩, by rwa [pow_zero, pow_one]⟩
      rw [show ζ 0 = 1 by simpa using (hζ 0).1.pow_eq_one, one_pow, one_smul]
      exact tower_mem_fixedField_iff₂.1 (add_mem (one_mem _) (IntermediateField.smul_mem _ sm.1.1)) _ d.2
    obtain ⟨⟨y, ky⟩, k1⟩ := ku l.τ k l.cl.1
    obtain ⟨w, kw⟩ := exists_kummerRoot_of_continuous (T := T) hζ ⊤ (t.comp (⊤ : Subgroup _).subtype) (ab.2.1.comp continuous_subtype_val) (a + 1)
    have kw' : Km T ζ l.τ 1 w := ⟨kw.1, fun d => by rw [← rootOfUnity_succ_pow_appr hζ a, ← (ft d).1]; exact kw.2 ⟨d, trivial⟩⟩
    have vp : ∀ k ≠ 0, v (p ^ k * D X) < ‖α * ϖ‖ := fun k k0 => by
      rw [D1, mul_one, map_pow, abv_p_eq_inv vc]
      exact (pow_le_of_le_one (by positivity) (r4.trans r2).le k0).trans_lt r4
    obtain ⟨m, m1, m2⟩ := ((k1 _ y ky (vp k k0)).2.and ((ku l.τ 1 l.cl.1).2 _ w kw' (vp 1 one_ne_zero)).2).exists
    obtain ⟨x, kx⟩ := (ku l.τ m l.cl.1).1
    have y0 := ky.1
    have w0 := kw.1
    have w1 : v (α⁻¹ • (p * e.D w / w) - 1) < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by have := z1 w kw; nlinarith [sq_nonneg (v (α⁻¹ • (p * e.D w / w) - 1))])
    have w2 : v (p ^ 1 * D w / w - algebraMap _ _ (α * ϖ)) < ‖α * ϖ‖ := by
      refine lt_of_eq_of_lt ?_ (mul_lt_of_lt_one_right r0 (abv_div_sub_one_lt_one na w1 b2))
      rw [← vs, hD]
      congr 1
      have := (map_ne_zero (algebraMap (Qb p) T.KK)).2 α0
      have := (map_ne_zero (algebraMap (Qb p) T.KK)).2 ϖ0
      simp only [Algebra.smul_def, map_mul, map_inv₀]
      field_simp
    obtain ⟨h, h1, h2⟩ := dy p _ v D _ Y.odd na vc _ _ _ X ϖ _ a2 a1 inferInstance D0 dp (α * ϖ) k _ (pow_prime_pow_mem_fixedField₂ hζ ky) rfl r4 k0 (fun W pl => by
      obtain ⟨b, hb⟩ := exists_valuation_eq_of_fixed_by_stabilizer (V := W) _ (pow_ne_zero k hp.1.ne_zero) y0 (pow_prime_pow_mem_fixedField₂ hζ ky) fun σ o => by
        obtain ⟨d, j, c⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 l.U.toSubgroup l.U.isClosed σ.toRingEquiv fun z hz => σ.commutes ⟨z, tower_mem_fixedField_iff₂.2 hz⟩
        have := (ft ⟨d, j⟩).1
        rw [show t d = 1 from ((w2_st ab le_rfl pl).1 ⟨1, one_mem _, w2_m1.trans (SetLike.ext ((T.af d).surjective.forall.2 fun z => by rw [w2_mv, c]; exact o z))⟩).1, toAdd_one, eq_comm, mul_eq_zero] at this
        simpa [c] using mc_one hζ ky ⟨d, j⟩ (this.resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.1.ne_zero)))
      exact ⟨_, inv_mem b.2, by rw [← mul_pow, map_pow, map_mul, map_inv₀, hb, mul_inv_cancel₀ ((map_ne_zero _).2 y0), one_pow]⟩) (by
      refine lt_of_eq_of_lt (congrArg v ?_) ((na _ _).trans_lt (max_lt ((na _ _).trans_lt (max_lt ((v.map_neg _).trans_lt (m1 x kx)) (m2 x kx))) w2))
      rw [D1, D.leibniz_pow, ← pow_sub_one_mul (pow_ne_zero k hp.1.ne_zero) y]
      simp only [smul_eq_mul, nsmul_eq_mul]
      push_cast
      field_simp
      ring)
    rw [← mul_pow] at h2
    exact ⟨y * h, ⟨fun o => n0 _ h2 (by rw [o, zero_pow (pow_ne_zero k hp.1.ne_zero)]), fun d => by rw [map_mul, ky.2, tower_mem_fixedField_iff₂.1 h1 _ d.2, smul_mul_assoc]⟩, h2⟩
  rw [eO] at c2
  simp only [unramified_iff_cusp_generator_fixes cv] at c2
  obtain ⟨u, hu⟩ := mc_two (θ := ζ 1) na vc (by simpa only [pow_one] using (hζ 1).1) c2
  refine ⟨u, fun ε E ⟨⟨g1, g2, g3⟩, g4⟩ o => ?_⟩
  have ce : Continuous ε := (continuous_ofAdd.comp g2.1.domRestrict).congr fun d => congrArg ofAdd (o d).symm
  obtain ⟨⟨y, ky⟩, k1⟩ := (lu p Y T v D ζ ⟨_, isOpen_Lk l.cl.2.1 1⟩ X na vc hζ ((ly ⟨_, isOpen_Lk l.cl.2.1 1⟩ (Subgroup.map_subtype_le _)).2 i1)).2.2.2 ε 1 ce
  refine ⟨ce, (k1 1 y ky (by rw [D1, mul_one, pow_one, abv_p_eq_inv vc]; exact r4.trans r2)).2.mono fun n j z kz => ?_⟩
  rw [← sub_add_sub_cancel _ (p ^ 1 * D y / y)]
  refine (na _ _).trans_lt (max_lt (j z kz) ?_)
  obtain ⟨d, d1, -, d2⟩ := l.cl.2.2.2.2.2.2 0 (l.x 1 ^ i)
  have d3 : d.1 ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ l.s 1 := (mem_Lk_iff _ _ _).2 ⟨d.2, by simp [d2]⟩
  have := abv_div_sub_one_lt_one na (hu y ⟨ky.1, by simpa only [pow_one] using pow_prime_pow_mem_fixedField₂ hζ ky, fun W pl => (unramified_or_conjugatePlaces cv l g0 (tower_mem_fixedField_iff₂.2 fun d m => mc_one hζ ky ⟨d, g1 m⟩ ((o _).trans (g3 d m))) pl).imp_right fun o => ⟨_, rfl, o.resolve_right fun o => o.1 rfl⟩⟩ (by
    rw [← d1, ky.2 ⟨d, d3⟩, ← zpow_natCast, ← sub_add_cancel ((ε ⟨d, d3⟩).toAdd.appr 1 : ℤ) u, zpow_add₀ ((hζ 1).1.ne_zero (pow_ne_zero _ hp.1.ne_zero)), ((hζ 1).1.zpow_eq_one_iff_dvd _).2, one_mul]
    rw [Nat.cast_pow, ← PadicInt.pow_p_dvd_int_iff]
    have := dvd_sub ((pow_one _).dvd.trans (g4 (0, l.x 1 ^ i) (by rw [g0]; exact ⟨rfl, by simpa using pow_mem (l.x 1).2 i⟩))) (Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 (ε ⟨d, d3⟩).toAdd))
    convert this using 1
    rw [← d1, o]
    push_cast
    ring)) b2
  rw [← one_mul (v _), ← vX, ← map_mul, vX, hD]
  refine lt_of_eq_of_lt (congrArg v ?_) (this)
  have := (map_ne_zero (algebraMap (Qb p) T.KK)).2 ϖ0
  have : X ≠ 0 := fun o => by simp [o] at vX
  have := ky.1
  simp only [Algebra.smul_def]
  field_simp
end ProPGrothendieck.CurveTowers.U
