import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part41
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.X
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T Polynomial
open ProPGrothendieck.CurveTowers.T.L hiding LocalPoleRemovalLemma
open ProPGrothendieck.CurveTowers.O (regularAtPlacesSubring)
open ProPGrothendieck.CurveTowers.W (HasSameLeadingTerm₂ Sm_disc_coordinate val_eq_one_and_mem_of_valuation_sub_one_lt valuation_lt_one_iff_eq_const_add_parameter_mul valuation_lt_one_of_point_of_abv_lt_one cg_fr)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem maximum_principle_regularAtPlacesSubring {Y : L.Su p} {T : LocalGaloisTower (Qb p) Y.Q} {v w : AbsoluteValue T.KK ℝ} {D O W s} [Fintype (Y.Q ⧸ O)] (H : mgH T v O (PlaceLiesInLocalDisc p W) s) (dk : IsDiscParameter₂ v D (fx (Qb p) T.af ⊤) W s) (nw : IsNonarchimedean w) (h : ∀ a ∈ W.A, w a ≤ 1) {a} (m : a ∈ regularAtPlacesSubring (PlaceLiesInLocalDisc p W))
    (o : a ∈ fx (Qb p) T.af O) (l : v a ≤ 1) : w a ≤ 1 := by
  let f := ∏ q : Y.Q ⧸ O, (Polynomial.X - C (T.af q.out a))
  have mo : f.Monic := monic_prod_X_sub_C _ _
  have cf : ∀ i, w (f.coeff i) ≤ 1 := fun i => by
    obtain ⟨g, e⟩ : f ∈ lifts (integralElementsSubring₂ H.na ⊓ regularAtPlacesSubring (PlaceLiesInLocalDisc p W)).subtype := prod_mem (S := liftsRing _) fun q _ => sub_mem (X_mem_lifts _) (C_mem_lifts (integralElementsSubring₂ H.na ⊓ regularAtPlacesSubring (PlaceLiesInLocalDisc p W)).subtype ⟨_, (H.vi _ a o).trans_le l, af_mem_regularAtPlacesSubring H m _⟩)
    have k : f.coeff i ∈ integralElementsSubring₂ H.na ⊓ regularAtPlacesSubring (PlaceLiesInLocalDisc p W) := e ▸ (coeff_map (integralElementsSubring₂ H.na ⊓ regularAtPlacesSubring (PlaceLiesInLocalDisc p W)).subtype i).symm ▸ (g.coeff i).2
    refine h _ ((dk.2.2.1 _).2 ⟨(section12_lemma24 T _).2 fun d => (coeff_map (T.af d).toRingHom i).symm.trans (congrArg (coeff · i) ?_), k.1, k.2⟩)
    rw [Polynomial.map_prod]
    exact Fintype.prod_equiv (MulAction.toPerm d) _ _ fun q => by simp [action_smul_quotient_out o]
  have z : f.eval a = 0 := by
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ((1 : Y.Q) : Y.Q ⧸ O)) (by simp [action_quotient_out o])
  by_contra! c
  rw [eval_eq_sum_range, Finset.sum_range_succ, mo.coeff_natDegree, one_mul, add_eq_zero_iff_eq_neg, ← div_eq_one_iff_eq (neg_ne_zero.2 (pow_ne_zero _ (w.pos_iff.1 (one_pos.trans c)))), Finset.sum_div] at z
  refine (abv_sum_lt_one_of_forall_lt_one nw fun i j => ?_).ne (z ▸ w.map_one)
  rw [map_div₀, map_mul, w.map_neg, map_pow, map_pow, div_lt_one (by positivity)]
  exact (mul_le_of_le_one_left (by positivity) (cf i)).trans_lt (pow_lt_pow_right₀ c (Finset.mem_range.1 j))
theorem circleAuxiliaryStatement_of₂ (ft : CurveTowers.W.FT) : CircleAuxiliaryStatement₂ := by
  rintro p hp Y T v D s - na vc xL dx ζ - - W hζ - fu sm dk l m k e ξ C ⟨lU, -, -, lm, wm⟩ ld ⟨κ₀, h, hL, hW, mo⟩
  have ds : v (D s) = 1 := by rw [dx, v.map_one]
  let O : OpenSubgroup Y.Q := ⟨_, B.isOpen_Lk l.cl.1.2.1 k⟩
  rw [dx, div_one] at wm
  have vi : ∀ d, ∀ a ∈ fx (Qb p) T.af O, v (T.af d a) = v a := fun d a => valuation_af_eq_of_mem_fixed_layer ft na vc hζ (by rwa [lU]) dx lm ((dk.1.1 _ ((W.W.valuation_le_one_iff _).1 wm.le)).eq_of_not_lt fun o => (valuation_lt_one_of_point_of_abv_lt_one dk.1 o).ne wm)
    (norm_sub_one_pos_and_lt_one (show IsPrimitiveRoot (ζ 1) p by simpa using (hζ 1).1)).2 k ⟨d, lU.ge trivial⟩
  let T' : LocalGaloisTower (Qb p) (⟨Y.Q, Y.nn, Y.odd, Y.pro, Y.sf.1⟩ : L.Su p).Q := ⟨T.KK, T.af, T.lin, T.inj, s, sm.1.1, B.isAlgebraic_adjoin_branchedGaloisCover T (abv_eq_one_and_transcendental ⟨dk, vc⟩).2⟩
  have co : CurveTowers.T.L.IsUnbranchedDiscParameter₂ T' v D W s := ⟨dk, fun U d z o => fu.2 ⟨U, fun c => z.1.2 _ (isAlgebraic_algebraMap c), z.1.1⟩ d fun y => (o y).symm⟩
  have H := AW1_mgH_Sz_of_Co p _ T' v D s ζ O na vc sm dx vi hζ W s co
  obtain ⟨p1, -, p3, -⟩ := pt1_holds p _ T' v D s ζ O na vc sm dx vi hζ W s co
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  have := Fintype.ofFinite (Y.Q ⧸ O.toSubgroup)
  obtain ⟨s', sm'⟩ := ((K.lu_holds₂ p Y T v D ζ ⊤ s na vc hζ sm).2.2.1 O le_top).1
  have s0 := sm.2.2.2.1
  have up : ∀ {a}, a ∈ fx (Qb p) T.af ⊤ → a ∈ fx (Qb p) T.af O := fun m => (tower_mem_fixedField_iff T _ _).2 fun d _ => (tower_mem_fixedField_iff T _ _).1 m d trivial
  obtain ⟨δ, hδ⟩ : ∃ δ : Derivation (Qb p) T.KK T.KK, ∀ a, D a / D s = δ a := ⟨(D s)⁻¹ • D, fun a => by simp [div_eq_inv_mul]⟩
  have dR : ∀ a ∈ regularAtPlacesSubring (PlaceLiesInLocalDisc p W), δ a ∈ regularAtPlacesSubring (PlaceLiesInLocalDisc p W) := fun a m => hδ a ▸ (p3 _).1 (p1 a ((p3 a).2 m))
  have dL : ∀ a ∈ fx (Qb p) T.af O, δ a ∈ fx (Qb p) T.af O ∧ v (δ a) ≤ max 1 (v (D s')) * v a := fun a m => hδ a ▸ ⟨div_mem (sm'.2.2.2.2 a m).1 (up (sm.2.2.2.2 s sm.1.1).1), by
    rw [map_div₀, ds, div_one, mul_comm]; exact (sm'.2.2.2.2 a m).2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (v.nonneg a))⟩
  obtain ⟨B, b0, hB⟩ := exists_logDeriv_add_eq_sum_div H δ dR (le_max_left _ _) dL
  obtain ⟨κ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq κ₀ (pow_pos hp.1.pos C)
  obtain ⟨vh, hW'⟩ := val_eq_one_and_mem_of_valuation_sub_one_lt dk.1 hW
  obtain ⟨g, gA, vg⟩ := (dk.2.2.2.2.1 h hL).2 hW'
  have q0 := pow_ne_zero C hp.1.ne_zero
  have κ0 : κ ≠ 0 := fun o => (mo.trans_eq (by rw [o, zero_pow q0, norm_zero])).not_ge (v.nonneg _)
  have κ1 := norm_pos_iff.2 κ0
  have r : HasSameLeadingTerm₂ v ((κ⁻¹ • ξ / D s) ^ p ^ C) h := by
    have := (map_ne_zero (algebraMap (Qb p) T.KK)).2 κ0
    rw [HasSameLeadingTerm₂, vh, show _ - h = (κ ^ p ^ C)⁻¹ • (ξ ^ p ^ C - κ ^ p ^ C • (h * s ^ (0 : ℤ) * D s ^ p ^ C)) / D s ^ p ^ C by simp only [Algebra.smul_def, map_inv₀, map_pow, div_pow, mul_pow, inv_pow]; field_simp, map_div₀, map_pow, ds, one_pow, div_one, abv_smul_eq_norm_mul vc, norm_inv]
    exact (inv_mul_lt_one₀ (norm_pos_iff.2 (pow_ne_zero _ κ0))).2 mo
  have r1 : v (κ⁻¹ • ξ / D s) = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) q0).1 (v.map_pow _ _ ▸ (r.eq na).trans vh)
  have r2 : ‖κ‖ = v ξ := by rwa [map_div₀, ds, div_one, abv_smul_eq_norm_mul vc, norm_inv, inv_mul_eq_one₀ κ1.ne'] at r1
  refine ⟨κ, r2, fun ϖ w ϖ0 ϖ1 ⟨nw, wc, wA⟩ => ⟨ld.1, ?_⟩⟩
  have ρ0 := norm_pos_iff.2 ϖ0
  have wc' := fun c => (wc c).1
  have le : ∀ a ∈ regularAtPlacesSubring (PlaceLiesInLocalDisc p W), a ∈ fx (Qb p) T.af O → w a ≤ v a := fun a m o => by
    obtain rfl | a0 := eq_or_ne a 0
    · simp
    obtain ⟨N, π, -, i, -, j⟩ := sm'.2.1 {⟨a, o⟩}
    obtain ⟨n, j⟩ := (j a (i _ (Finset.mem_singleton_self _))).1 a0
    have := maximum_principle_regularAtPlacesSubring H dk nw wA (a := (π ^ n)⁻¹ • a) (Algebra.smul_def (π ^ n)⁻¹ a ▸ mul_mem (algebraMap_mem_regularAtPlacesSubring₂ H _) m) (smul_mem _ o) (by rw [abv_smul_eq_norm_mul vc, norm_inv, norm_zpow, ← j, inv_mul_cancel₀ (v.pos a0).ne'])
    rwa [abv_smul_eq_norm_mul wc', norm_inv, norm_zpow, ← j, inv_mul_le_one₀ (v.pos a0)] at this
  have wg : w (g - 1) < 1 := by
    obtain ⟨c, g', c1, m, e⟩ := (valuation_lt_one_iff_eq_const_add_parameter_mul vc dk (fun o => s0 (by rw [o, map_zero])) (sub_mem gA (one_mem _))).1 (by simpa using W.valuation.map_sub_lt hW (valuation_lt_one_of_point_of_abv_lt_one dk.1 vg))
    have := (wc 0).2
    rw [map_zero, sub_zero, norm_zero, max_eq_left ρ0.le] at this
    exact e ▸ et_alt nw (wc' c ▸ c1) (mul_comm g' s ▸ abv_mul_lt_one_of_le_one_of_lt_one (wA _ m) (this ▸ ϖ1))
  have ρ1 := (one_le_inv₀ ρ0).2 ϖ1.le
  have B0 : 0 ≤ B := zero_le_one.trans ((le_max_left _ _).trans b0)
  filter_upwards [ld.2, ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℚ_[p])) Padic.norm_p_lt_one).mul_const (B * ‖ϖ‖⁻¹)).eventually_lt_const (zero_mul (B * ‖ϖ‖⁻¹) ▸ κ1)] with m h1 h2 y km
  obtain ⟨η, e1, e2, e3, e4⟩ := hB y km.1 fun d o => ⟨_, pow_ne_zero _ ((hζ m).1.ne_zero (pow_ne_zero _ hp.1.ne_zero)), km.2 ⟨d, o⟩⟩
  replace e3 := e3 w _ nw ρ1 le fun c => inv_anti₀ ρ0 ((wc c).2 ▸ le_max_left _ _)
  have sz : ∀ u : AbsoluteValue T.KK ℝ, (∀ c : Qb p, u (algebraMap _ _ c) = ‖c‖) → u η ≤ B * ‖ϖ‖⁻¹ → u (κ⁻¹ • (p ^ m * η)) < 1 := fun u c o => by
    rw [abv_smul_eq_norm_mul c, norm_inv, inv_mul_lt_one₀ κ1, map_mul, map_pow, s0_nat c]
    exact (mul_le_mul_of_nonneg_left o (by positivity)).trans_lt h2
  have fy : y ^ p ^ m ∈ fx (Qb p) T.af O := (tower_mem_fixedField_iff T _ _).2 fun d o => (g2_kf hζ (isKummerRoot_pow hζ km _) ⟨d, o⟩).2 (by simp)
  obtain ⟨A, hA⟩ : ∃ A, A = κ⁻¹ • (p ^ m * (δ y / y - η)) := ⟨_, rfl⟩
  have AO : A ∈ fx (Qb p) T.af O := hA ▸ smul_mem _ (by rw [mul_sub, ← Nat.cast_pow, ← g2_dp δ km.1]; exact sub_mem (div_mem (dL _ fy).1 fy) (mul_mem (_root_.natCast_mem _ _) e1))
  have AR : A ∈ regularAtPlacesSubring (PlaceLiesInLocalDisc p W) := (hA.trans (Algebra.smul_def _ _)).symm ▸ mul_mem (algebraMap_mem_regularAtPlacesSubring₂ H _) (mul_mem (pow_mem (_root_.natCast_mem _ _) _) fun V z => by
    obtain ⟨f, -, S, u, r, N, a1, a2, f0, a3, a4, a5⟩ := e4 (V.valuation · = 1) (by simp) fun e i j => by_contra fun o => (V.valuation.map_sum_lt one_ne_zero fun q _ =>
      ((V.valuation_le_one_iff _).2 (i q V z)).lt_of_ne fun n => o ⟨q, n⟩).ne (j ▸ V.valuation.map_one)
    have iv : ∀ {u}, V.valuation u = 1 → u⁻¹ ∈ V := fun o => (V.valuation_le_one_iff _).1 (by rw [map_inv₀, o, inv_one])
    have : (f * y)⁻¹ ∈ V := (V.valuation_le_one_iff _).1 (by simpa [fun c => (a1 c).1] using (V.valuation_le_one_iff _).2 (a4 V z))
    rw [show δ y / y - η = δ (f * y) / (f * y) - ∑ c ∈ S, r c / u c by rw [derivation_mul_div_mul_eq_add δ f0 km.1, ← a5]; ring]
    simp only [div_eq_mul_inv]
    exact sub_mem (mul_mem (dR _ a3 V z) this) (sum_mem fun c i => mul_mem ((a2 c i).1 V z) (iv (a1 c).1)))
  have a1 : HasSameLeadingTerm₂ v A (κ⁻¹ • ξ / D s) := by
    rw [HasSameLeadingTerm₂, r1, show A - _ = κ⁻¹ • (p ^ m * D y / y - ξ) / D s - κ⁻¹ • (p ^ m * η) by simp only [hA, ← hδ, Algebra.smul_def]; ring]
    refine K.absoluteValue_sub_lt_of_lt₂ na ?_ (sz v vc (e2.trans (le_mul_of_one_le_right B0 ρ1)))
    rw [map_div₀, ds, div_one, abv_smul_eq_norm_mul vc, norm_inv, inv_mul_lt_one₀ κ1, r2]
    exact h1 y km
  have a2 : w (A ^ p ^ C - 1) < 1 := by
    have := (le _ (sub_mem (pow_mem AR _) ((dk.2.2.1 g).1 gA).2.2) (sub_mem (pow_mem AO _) (up ((dk.2.2.1 g).1 gA).1))).trans_lt (by simpa using et_alt na (((a1.pow na _).tr na r).trans_eq vh) vg)
    simpa using et_alt nw this wg
  have wA1 := abv_sub_le_of_le_of_le nw ((le A AR AO).trans ((a1.eq na).trans r1).le) w.map_one.le
  have a3 : w (A - 1) < 1 := by
    have := (cg_fr nw ((K.absoluteValue_prime_pos_le_half wc').2.trans_lt two_inv_lt_one) wA1 w.map_one.le C).2
    rw [sub_add_cancel, one_pow] at this
    exact (pow_lt_one_iff_of_nonneg (w.nonneg _) q0).1 (by simpa using K.absoluteValue_sub_lt_of_lt₂ nw a2 this)
  have := (map_ne_zero (algebraMap (Qb p) T.KK)).2 κ0
  rw [show _ - algebraMap _ _ κ = κ • (A - 1 + κ⁻¹ • (p ^ m * η)) by simp only [hA, ← hδ, dx, Algebra.smul_def, map_inv₀]; field_simp; ring, abv_smul_eq_norm_mul wc']
  exact mul_lt_of_lt_one_right κ1 (et_alt nw a3 (sz w wc' e3))
end ProPGrothendieck.CurveTowers.X
