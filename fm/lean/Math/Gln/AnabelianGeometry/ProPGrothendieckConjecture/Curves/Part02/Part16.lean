import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part19

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
theorem val_inv_smul_div_sub_div_lt_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {ϖ : Qb p} (o : ϖ ≠ 0) (l : ‖ϖ‖ < 1) {a b f : F} (h : v (a - ϖ • b) ≤ ‖ϖ‖ ^ 2 * v f) :
    v (ϖ⁻¹ • a / f - b / f) < 1 := by
  rw [← sub_div, ← inv_smul_smul₀ o b, ← smul_sub, map_div₀, abv_smul_eq_norm_mul vc, norm_inv]
  refine (div_le_of_le_mul₀ (v.nonneg _) (norm_nonneg _) ?_).trans_lt l
  rwa [inv_mul_le_iff₀ (norm_pos_iff.2 o), ← mul_assoc, ← sq]
theorem c8_of (ds : G.ResidueDiscLemma) (fr : G.TowerFrameLemma) (_ : G.A1) (pt : O.DiscPointsLemma) (_ : O.SheetsOfOneRadius₂) (_ : O.PoleRemovalLemma) (_ : O.KummerRootsExist₂) (_ : O.DiscEquivariance) (c2 : C2) (c3 : C3) : C8 := by
  intro p hp Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z τ T₀ m oy lg ld t0 τ1 k j n k2 kj n1
  obtain ⟨i, rfl⟩ : ∃ i, j = k + (i + 1) := ⟨j - k - 1, by omega⟩
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  obtain ⟨l0, l1⟩ := norm_sub_one_pos_and_lt_one z1
  have w1 : ∀ k, ‖ζ k - 1‖ < 1 := fun k => AbsoluteGenusZero.norm_sub_one_lt_one_of_pow_prime_pow₅ k (by simp [(z k).1.pow_eq_one])
  have w2 : ‖ζ 1 - 1‖ ≤ ‖ζ k - 1‖ := monotone_nat_of_le_succ (f := fun k => ‖ζ k - 1‖) (fun k => by
    have := abv_pow_sub_pow_le_abv_sub (v := NormedField.toAbsoluteValue (Qb p)) (PadicAlgCl.isNonarchimedean p) (a := ζ (k + 1)) (b := 1) ((R.norm_eq_of_norm_sub_lt_norm₃ (b := 1) (by simpa using w1 (k + 1))).trans norm_one).le (norm_one (α := Qb p)).le p
    rwa [(z k).2, one_pow] at this) (by omega)
  have w0 := norm_pos_iff.1 (l0.trans_le w2)
  have w3 : ∀ n, ‖(ζ k - 1) ^ (n + 1)‖ < 1 := fun n => norm_pow (ζ k - 1) _ ▸ pow_lt_one₀ (norm_nonneg _) (w1 k) n.succ_ne_zero
  obtain ⟨η, η0, η1⟩ := exists_seq_pow_eq_neg_prime_mul z1 ((pow_lt_pow_right_of_lt_one₀ l0 l1 (by have := hp.out.two_le; have := Y.odd; omega)).trans_le ((pow_le_pow_left₀ l0.le w2 (n + 1)).trans_eq (norm_pow _ _).symm)) (w3 n)
  obtain ⟨c, hc⟩ : ∃ c, c = η (i + 1) ^ p / (ζ 1 - 1) ^ p := ⟨_, rfl⟩
  obtain ⟨c1, c4, c5⟩ := (η1 i).2.2.2 c hc
  have p1 := R.cl_p (p := p)
  refine ⟨c, le_of_pow_le_pow_left₀ (NeZero.ne (p ^ i)) (by positivity) (c5.trans_eq ?_), fun m' e E W s u lg' nc hE co wm uk => ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show (p : ℝ) ^ (k + 1) / p ^ (k + (i + 1)) * (p ^ i : ℕ) = 1 by push_cast; field, Real.rpow_one]
  obtain ⟨R, hR, rc, ra, lv⟩ := disc_ring_levels_kummer_logDeriv ds fr pt c2 c3 p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z τ T₀ m oy lg ld t0 τ1 W s co wm
  obtain ⟨-, k3⟩ := c3 p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z τ T₀ m oy lg ld t0 τ1 W s co wm
  have vp : v p < 1 := val_prime_eq_norm vc ▸ AbsoluteGenusZero.padicAlgCl_norm_prime_lt_one₂
  have rs : ∀ (c : Qb p) {x}, x ∈ R → c • x ∈ R := fun c x m => Algebra.smul_def c x ▸ mul_mem (rc c) m
  have gm : ∀ {l y G} {ε : Y.Q → ℕ} {c : Qb p}, y ∈ R → (∀ d ∈ CyclicTowerLevel τ l, T.af d y = ζ 1 ^ ε d • y) → c ≠ 0 → y ^ p = 1 + c • G → G ∈ R ∧ G ∈ fx (Qb p) T.af (CyclicTowerLevel τ l) := fun {l y G ε c} a b o h => by
    rw [← inv_smul_smul₀ o G, ← sub_eq_iff_eq_add'.2 h]
    exact ⟨rs _ (sub_mem (pow_mem a p) (one_mem _)), (fx _ _ _).smul_mem (sub_mem (pow_mem_fixedField_of_act_eq_smul z1.pow_eq_one b) (one_mem _))⟩
  have le : ∀ {a b}, v (a - b) < 1 → v b ≤ 1 → v a ≤ 1 := fun h k => by simpa using abv_add_le_of_le_of_le na h.le k
  have tr : ∀ {a b c}, v (a - b) < 1 → v (b - c) < 1 → v (a - c) < 1 := fun h k => by simpa using abv_add_lt_of_lt_of_lt na h k
  have pw : ∀ {a b} n, v (a - b) < 1 → v b ≤ 1 → v (a ^ n - b ^ n) < 1 := fun n h k => (abv_pow_sub_pow_le_abv_sub na (le h k) k n).trans_lt h
  have I : ∀ i u, IsLevelParameter T x ζ τ W (k + i) u → ∃ y ∈ R, ∃ G, (∀ d ∈ CyclicTowerLevel τ (k + i), T.af d y = ζ 1 ^ ((fun F d => F (T₀⁻¹ * d * T₀) - F d)^[n + 1] E d).appr 1 • y) ∧ y ^ p = 1 + η i ^ p • G ∧ v G ≤ 1 ∧
      v (th T D u G ^ p ^ (k + i) - (fun a => D a / m)^[n + 1] (m' / m)) < 1 := fun i => by
    induction i with
    | succ i ih =>
      intro u uk
      have uk' := isLevelParameter_pow_of_succ (l := k + i) z hR (by omega) uk
      obtain ⟨y, my, G, ey, hy, vG, q⟩ := ih _ uk'
      obtain ⟨s1, s2, s3, -⟩ := η1 i
      obtain ⟨G1, G2⟩ := gm my ey (pow_ne_zero p s2) hy
      obtain ⟨-, sm, -, rw, -, pf, -⟩ := lv _ _ _ uk rfl
      have sm' := (lv _ _ _ uk' rfl).2.1
      obtain ⟨b, mb, vb, b1, b2⟩ := exists_root_mod_p_level_succ na vc Y.odd sm' sm fixedField_level_le_succ G2 vG
      obtain ⟨a, ma, la, h⟩ := pf b mb
      obtain ⟨va, a1, a2⟩ := val_sub_pow_le_val_prime_of_nearly_regular_root na vc co.1 sm rc rw G1 (fixedField_level_le_succ G2) mb vb b1 ma la h
      obtain ⟨x1, x2⟩ := val_normalForm_quotient_sub_lt_one na vc s2 s3 s1 va a2
      have r1 : y / (1 + η i • a) ∈ R := div_eq_mul_inv y _ ▸ mul_mem my ((ra _ (rs _ ma)).2 x1)
      have r2 : ∀ d ∈ CyclicTowerLevel τ (k + (i + 1)), T.af d (y / (1 + η i • a)) = ζ 1 ^ ((fun F d => F (T₀⁻¹ * d * T₀) - F d)^[n + 1] E d).appr 1 • (y / (1 + η i • a)) := fun d o => by
        rw [map_div₀, ey d (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (k + i).le_succ) o), map_add, map_one, fieldAction_smul, (tower_mem_fixedField_iff T _ a).1 la d o, smul_div_assoc]
      rw [← hy, ← div_pow] at x2
      have o := pow_ne_zero p (η1 (i + 1)).2.1
      have r3 := (add_sub_cancel 1 ((y / (1 + η i • a)) ^ p)).symm
      rw [← smul_inv_smul₀ o (_ - _)] at r3
      refine ⟨_, r1, _, r2, r3, le x2 va, tr ?_ q⟩
      rw [← add_assoc, pow_succ', pow_mul]
      exact pw _ (tr (pw p (val_mul_deriv_div_sub_lt_one sm (gm r1 r2 o r3).2 mb (tr x2 (v.map_sub b a ▸ a1))) ((mul_deriv_div_mem_and_val_le sm mb).2.trans vb)) b2) ((mul_deriv_div_mem_and_val_le sm' G2).2.trans vG)
    | zero =>
      intro u uk
      obtain ⟨⟨f, rfl, f2, f3⟩, sm, -, -, un, -, ku⟩ := lv k u _ uk rfl
      obtain ⟨g1, g2⟩ := c2 p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z τ T₀ m oy lg ld t0 τ1 f k uk.1 f2
      have : ∀ l, ∃ φ, l ≠ 0 → φ ∈ fx (Qb p) T.af (CyclicTowerLevel τ l) ∧ IsLeadApproximation T v D ζ (e l) (φ * D (f l) / f l) 1 := fun l => by
        by_cases o : l = 0
        · exact ⟨0, (· o |>.elim)⟩
        obtain ⟨-, sm, -, -, -, -, ku⟩ := lv l _ _ (f3 l o) rfl
        obtain ⟨⟨y, a⟩, b⟩ := ku (e l) (l + 1) (nc.2 l).1
        refine ⟨_, fun _ => ⟨mul_mem (div_mem sm.1.1 (sm.2.2.2.2 _ sm.1.1).1) (mul_mem (pow_mem (_root_.natCast_mem _ p) (l + 1)) (b y a).1), ?_⟩⟩
        convert (b y a).2 1 (by rwa [pow_succ', mul_assoc, map_mul, ((k3 l o).2 _ (f3 l o)).2.2.1, mul_one]) using 1
        have := sm.2.2.2.1
        have := (f2 l).1.1
        field
      choose φ hφ using this
      have g3 := (g2 m' e φ (n + 1) lg' nc hφ).1
      obtain ⟨φ1, φ2⟩ := hφ k uk.1
      have u0 := (f2 k).1.1
      have u1 := (f2 k).2
      have d0 := sm.2.2.2.1
      have d1 : 1 ≤ v (D (f k)) := ((k3 k uk.1).2 _ uk).2.2.1.ge.trans ((v.map_mul _ _).trans_le (mul_le_of_le_one_left (v.nonneg _) ((integralElementsSubring₂ na).pow_mem vp.le k)))
      replace g1 := fun a b => (g1 a b).2 0 (by omega)
      simp only [pow_zero, pow_one, Nat.sub_zero] at g1
      generalize f k = u at *
      have mφ : ∀ n, (th T D u)^[n] (φ k) ∈ fx (Qb p) T.af (CyclicTowerLevel τ k) := fun n => Function.Iterate.rec (· ∈ fx (Qb p) T.af (CyclicTowerLevel τ k)) φ1 (fun _ b => (mul_deriv_div_mem_and_val_le sm b).1) n
      have J : ∀ n, ∃ y ∈ R, ∃ G, y⁻¹ ∈ R ∧ (∀ d ∈ CyclicTowerLevel τ k, T.af d y = ζ 1 ^ ((fun F d => F (T₀⁻¹ * d * T₀) - F d)^[n + 1] E d).appr 1 • y) ∧ y ^ p = 1 + (ζ k - 1) ^ (n + 1) • G ∧ v G ≤ 1 ∧ v (G - (th T D u)^[n] (φ k)) < 1 := fun n => by
        have r : ∀ y ∈ R, y⁻¹ ∈ R → T.af T₀ y / y ∈ R ∧ (T.af T₀ y / y)⁻¹ ∈ R := fun y a b => by
          rw [inv_div, div_eq_mul_inv, div_eq_mul_inv, ← map_inv₀]
          exact ⟨mul_mem ((ra y a).1 _) b, mul_mem a ((ra _ b).1 _)⟩
        induction n with
        | zero =>
          obtain ⟨⟨y, y0, a⟩, b⟩ := ku (e k) 1 (nc.2 k).1
          obtain ⟨g, mg, g0, r1, r2⟩ := un y y0 (pow_mem_fixedField_of_act_eq_smul z1.pow_eq_one (ε := fun d => (E d).appr 1) fun d o => hE ⟨d, o⟩ ▸ a ⟨d, o⟩)
          have km : Km T ζ (e k) 1 (g * y) := ⟨mul_ne_zero g0 y0, fun d => by rw [map_mul, a, (tower_mem_fixedField_iff T _ g).1 mg d d.2, mul_smul_comm]⟩
          generalize g * y = y at r1 r2 km
          have ey : ∀ d ∈ CyclicTowerLevel τ k, T.af d y = ζ 1 ^ (E d).appr 1 • y := fun d o => hE ⟨d, o⟩ ▸ km.2 ⟨d, o⟩
          have mf := pow_mem_fixedField_of_act_eq_smul z1.pow_eq_one ey
          have f0 := pow_ne_zero p km.1
          have q := val_inv_smul_div_sub_div_lt_one vc w0 (w1 k) (g1 _ mf)
          refine ⟨_, (r y r1 r2).1, _, (r y r1 r2).2, act_act_div_eq_pow_appr_smul_on_level (z 1).1.pow_eq_one T₀ ey, ?_, le q ((map_div₀ v _ _).trans_le (div_le_one_of_le₀ (mul_deriv_div_mem_and_val_le sm mf).2 (v.nonneg _))), tr q ?_⟩
          · rw [zero_add, pow_one, ← smul_div_assoc, smul_inv_smul₀ w0, div_pow, map_pow]; field
          obtain ⟨M, a1, a2⟩ := (φ2.2.and ((b y km).2 _ (by rw [pow_one, map_mul]; exact mul_lt_of_lt_one_left (v.pos d0) vp)).2).exists
          obtain ⟨w, a3⟩ := (ku (e k) M (nc.2 k).1).1
          have := abv_sub_lt_of_lt_of_lt na ((a1 w a3).trans_le d1) (a2 w a3)
          rw [← div_lt_one (v.pos d0), ← map_div₀, ← one_mul (v _), ← u1, ← map_mul, u1] at this
          refine lt_of_eq_of_lt (congrArg v ?_) this
          have := km.1
          rw [sub_sub_sub_cancel_left]
          rw [Function.iterate_zero_apply, th, D.leibniz_pow, ← pow_sub_one_mul hp.out.ne_zero y]
          simp only [smul_eq_mul, nsmul_eq_mul]
          field
        | succ n ih =>
          obtain ⟨y, r1, G, r2, ey, hy, vG, q⟩ := ih
          have G2 := (gm r1 ey (pow_ne_zero _ w0) hy).2
          have x1 : v ((ζ k - 1) ^ (n + 1) • G) < 1 := by rw [Algebra.smul_def, mul_comm]; exact val_mul_lt_of_le_one_of_lt vG (vc _ ▸ w3 n)
          have x2 : v (y ^ p) = 1 := (abv_eq_of_abv_sub_lt₂ na (by simpa [hy] using x1)).trans v.map_one
          have f0 := v.ne_zero_iff.1 (x2 ▸ one_ne_zero)
          have x3 := (mul_deriv_div_mem_and_val_le sm G2).2.trans vG
          have x4 := tr (val_inv_smul_div_sub_div_lt_one vc w0 (w1 k) ((g1 _ G2).trans (mul_le_mul_of_nonneg_left (vG.trans x2.ge) (sq_nonneg _)))) (c := th T D u G) (by
            rw [div_sub' f0, map_div₀, x2, div_one, hy, add_mul, one_mul, sub_add_cancel_left, v.map_neg, mul_comm]; exact val_mul_lt_of_le_one_of_lt x3 x1)
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (th T D u)]
          refine ⟨_, (r y r1 r2).1, _, (r y r1 r2).2, act_act_div_eq_pow_appr_smul_on_level (z 1).1.pow_eq_one T₀ ey, ?_, le x4 x3, tr x4 (val_mul_deriv_div_sub_lt_one sm G2 (mφ n) q)⟩
          rw [← smul_div_assoc, pow_succ _ (n + 1), mul_smul, smul_inv_smul₀ w0, div_pow, ← map_pow, one_add_div f0, hy, map_add, map_one, fieldAction_smul, smul_sub, add_add_sub_cancel]
      obtain ⟨y, r1, G, -, ey, hy, vG, q⟩ := J n
      have G2 := (gm r1 ey (pow_ne_zero _ w0) hy).2
      rw [Function.iterate_succ_apply'] at g3
      exact ⟨y, r1, G, ey, η0 ▸ hy, vG, tr (pw _ (val_mul_deriv_div_sub_lt_one sm G2 (mφ n) q) ((mul_deriv_div_mem_and_val_le sm (mφ n)).2.trans (le (v.map_sub G _ ▸ q) vG))) g3⟩
  obtain ⟨y, my, G, ey, hy, vG, q⟩ := I _ u uk
  obtain ⟨G1, G2⟩ := gm my ey (pow_ne_zero p (η1 _).2.1) hy
  obtain ⟨-, sm, d1, rw, -⟩ := lv _ _ _ uk rfl
  obtain ⟨-, -, -, q3, -, q5⟩ := (k3 _ uk.1).2 u uk
  obtain ⟨a, a1, a2, -, a3⟩ := q5 _ (hR.2 (rs c G1)) fun d o => (tower_mem_fixedField_iff T _ _).1 ((fx _ _ _).smul_mem G2) d o.2
  have vG' : v (c • G) ≤ ‖c‖ := abv_smul_eq_norm_mul vc c G ▸ mul_le_of_le_one_right (norm_nonneg c) vG
  have zs : ∀ {w}, IsDiscPoint₂ T x W w → ∀ (c : Qb p) {a}, a ∈ R → w (c • a) = c • w a := fun h c a b => by rw [Algebra.smul_def, (h.2.1 _ (hR.2 (rc c)) _ (hR.2 b)).2, h.1, Algebra.smul_def]; rfl
  refine ⟨y, Pi.single 0 1, a, ⟨hR.2 my, fun d o => ey d o.2, c1, fun n => ⟨(a2.2 ⟨n, rfl⟩).trans vG', by cases n <;> simp⟩, by simp, ?_, fun w A pc h => ?_⟩, ?_⟩
  · rwa [le_antisymm (adjoin_le_iff.2 (Set.union_subset (by rintro _ ⟨_ | n, rfl⟩ <;> simp) (subset_adjoin _ _))) (adjoin.mono _ _ _ Set.subset_union_right)]
  · have o : w 1 = 1 := by simpa [PadicComplex.coe_eq] using pc.1.1 1
    have r : ∀ n, w (y ^ n) = w y ^ n := fun n => by
      induction n with
      | zero => simpa
      | succ n e => rw [pow_succ, pow_succ, (pc.1.2.1 _ (hR.2 (pow_mem my n)) _ (hR.2 my)).2, e]
    rw [tsum_eq_single 0 fun n o => by simp [o]] at h
    rw [(a3 w pc).1.tsum_eq]
    refine val_pow_sub_self_sub_lt_one_of_one_add_smul_pow (v := NormedField.toAbsoluteValue ℂ_[p]) IsUltrametricDist.norm_add_le_max (PadicComplex.norm_extends p) z1 ?_
      ((mul_le_mul_of_nonneg_left ((((pt p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z W s co).2.2.2 w pc.1).1 _ (hR.2 (rs c G1))).trans vG') l0.le).trans_lt c4)
    rw [← zs pc.1 _ (rs c G1), smul_smul, hc, mul_div_cancel₀ _ (pow_ne_zero _ (norm_pos_iff.1 l0)), show 1 + w _ = w (y ^ p) by rw [hy, (pc.1.2.1 _ (hR.2 (one_mem R)) _ (hR.2 (rs _ G1))).1, o], r, h]
    simp [Algebra.smul_def, PadicComplex.coe_eq]
  have B1 : th T D u G ∈ R := by rw [th, mul_div_assoc]; exact mul_mem (hR.1 uk.2.2.1) (d1 G G1)
  have B2 := mul_deriv_div_mem_and_val_le sm G2
  obtain ⟨b, -, b2, b3, b4⟩ := q5 _ (hR.2 B1) fun d o => (tower_mem_fixedField_iff T _ _).1 B2.1 d o.2
  obtain ⟨w, pc, h⟩ := (q3 1).1 (by simp)
  have s1 := (b4 w pc).1.unique (hasSum_single 0 fun n o => by simp [h, o])
  have s2 := (a3 w pc).2.unique (hasSum_single 0 fun n o => by simp [h, o])
  rw [th, mul_div_assoc, (pc.1.2.1 _ uk.2.2.1 _ (hR.2 (d1 G G1))).2, h] at s1
  rw [D.map_smul, smul_div_assoc, zs pc.1 _ (d1 G G1), Algebra.smul_def] at s2
  rw [show a 1 / c = b 0 from (div_eq_iff (norm_pos_iff.1 (one_pos.trans c1))).2 ((algebraMap _ ℂ_[p]).injective (by simp [PadicComplex.coe_eq] at s1 s2; rw [map_mul, ← s1, ← s2, mul_comm])), map_pow]
  have := W.valuation.map_sub_lt (a0_lt co.1 q) (show W.valuation (th T D u G ^ p ^ (k + (i + 1)) - algebraMap _ _ (b 0) ^ p ^ (k + (i + 1))) < 1 by
    rw [← geom_sum₂_mul, map_mul]
    exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (sum_mem fun _ _ => mul_mem (pow_mem (rw _ B1 B2.1 (B2.2.trans vG)) _) (pow_mem (co.1.2.2.1 _ ((b2.2 ⟨0, rfl⟩).trans (B2.2.trans vG))) _)))).trans_lt (b3 (B2.2.trans vG)))
  rwa [sub_sub_sub_cancel_left] at this
end ProPGrothendieck.CurveTowers.C
