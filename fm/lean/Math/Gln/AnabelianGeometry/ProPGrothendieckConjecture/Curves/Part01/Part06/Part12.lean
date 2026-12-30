import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SuccessiveApproximation

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField Finset ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R Multiplicative
open ProPGrothendieck.CurveTowers.C (c5_ad val_add_lt_of_lt c5_v1 c5_w1 inv_prime_lt_one₄ exists_teichmuller_valuation_sub_ge c5_le1 c5_pol norm_sub_le_rpow_of_norm_pow_sub_pow_le pow_prime_pow_add_of_compatible_roots norm_sub_add_mul_le_rpow_neg_min ultrametric_norm_add_le₃ norm_sub_le_of_norm_le_of_norm_le ultrametric_norm_add_lt₇ norm_mul_le_right_of_norm_le_one norm_pow_le_one_of_norm_le_one₃ norm_pow_sub_pow_le_norm_sub₇ norm_pow_sub_sub_pow_sub_pow_le norm_sub_sum_range_le_of_hasSum)
open AbsoluteGrothendieck.L0 (Qb)
theorem d5_of (_ : ProPGrothendieck.CurveTowers.A.P.LayersAreSmooth) (ku : ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerFormExists) (_ : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscs) (pt : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscPointsLemma) (_ : ProPGrothendieck.CurveTowers.A.P.SheetsOfOneRadius) (mx : ProPGrothendieck.CurveTowers.A.P.RemovalOfPoles) (ky : ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerRootsExist) (_ : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscEquivariance) (c2 : ProPGrothendieck.CurveTowers.A.P.C2) (c3 : ProPGrothendieck.CurveTowers.A.P.C3) (d2 : ProPGrothendieck.CurveTowers.A.P.D2) : ProPGrothendieck.CurveTowers.A.P.D5 := by
  intro p hp Y T v D x h1 na vc h4 h5 ζ O gd iv hz τ T₀ m oy lg ld t0 t1 W s co wm V m' e H e₀ N A B j u ϱ nc w1 w2 ⟨_, pn, ξ, h₀, hL, l0, wh, hξ⟩ uk hϱ
  obtain ⟨R, eR, r1, r2, r3, r4⟩ := exists_subring_stable_act_deriv_div pt p Y T v D x h1 na vc h4 h5 ζ O gd iv hz W s co
  have cs := parameter_series_in_coord_pow pt c3 p Y T v D x h1 na vc h4 h5 ζ O gd iv hz τ T₀ m oy lg ld t0 t1 W s co wm j u
  have cg := base_function_series_in_coord_pow pt c3 p Y T v D x h1 na vc h4 h5 ζ O gd iv hz τ T₀ m oy lg ld t0 t1 W s co wm j u
  replace d2 := d2 p Y T v D x h1 na vc h4 h5 ζ O gd iv hz τ T₀ m oy lg ld t0 t1
  obtain ⟨-, c3⟩ := c3 p Y T v D x h1 na vc h4 h5 ζ O gd iv hz τ T₀ m oy lg ld t0 t1 W s co wm
  replace c2 := c2 p Y T v D x h1 na vc h4 h5 ζ O gd iv hz τ T₀ m oy lg ld t0 t1
  have ax := fun O => exists_isOrdinaryFormApproximation mx ky p Y T v D x h1 na vc h4 h5 ζ O gd iv hz W s co
  replace ky := fun O l c n => (ky p Y T v D x h1 na vc h4 h5 ζ O gd iv hz n).1 l c
  obtain ⟨t, rt, kt, -⟩ := oy.2.2.2.1 ⊤ fun q => ⟨q, trivial, fun a _ => by simp⟩
  replace ku := fun k => ((ku p Y T v D ζ t x na vc hz rt iv (Set.ext_iff.1 kt) gd.1 h5) ⊤ _ x k ld.1 gd.1).2
  have dc := derivation_act_comm T D fun a m => (gd.1.2.2.2.2 a m).1
  have cτ : Continuous τ := ld.1.comp (continuous_id.subtype_mk fun _ => trivial)
  let Ω : ℕ → OpenSubgroup Y.Q := fun k => ⟨OrdinaryCyclicTowerLevel τ k, by
    convert (FreeQuotientUniqueCurveFinGen.a2_op k).preimage (continuous_toAdd.comp cτ) using 1
    exact Set.ext fun d => Ideal.mem_span_singleton⟩
  let Ω' : ℕ → OpenSubgroup Y.Q := fun k => ⟨OrdinaryCyclicTowerLevel τ k ⊓ V.toSubgroup, (Ω k).isOpen.inter V.isOpen⟩
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have p0 : (p : T.KK) ≠ 0 := NeZero.ne _
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have ip := inv_prime_lt_one₄ (p := p)
  have vq : ∀ k ≠ 0, v (p ^ k) ≤ (p : ℝ)⁻¹ := fun k o => by
    rw [map_pow, ← map_natCast (algebraMap (Qb p) _), vc, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]
    exact pow_le_of_le_one (by positivity) ip.le o
  have d1 : v (D s) = 1 := by simpa [lg.1] using a1_unit co.1 wm
  have d0 : D s ≠ 0 := fun o => by simp [o] at d1
  have m0 : m ≠ 0 := fun o => by simpa [o] using lg.1
  have s1 : 1 ≤ v s := by simpa [d1, h5] using (gd.1.2.2.2.2 s co.2.2.1).2
  have fU : ∀ {k U}, IsOrdinaryLevelParameter T x ζ τ W k U → ∀ d, T.af d (D U / U) = D U / U := fun {k U} h d => by
    rw [map_div₀, ← dc, show T.af d U = _ from h.2.1.2 ⟨d, trivial⟩, D.map_smul, Algebra.smul_def, Algebra.smul_def,
      mul_div_mul_left _ _ ((map_ne_zero _).2 (pow_ne_zero _ ((hz k).1.ne_zero (NeZero.ne _))))]
  have u0 : ∀ {k U}, IsOrdinaryLevelParameter T x ζ τ W k U → U ≠ 0 ∧ D U ≠ 0 := fun h => ⟨h.2.1.1, fun o => by simpa [o] using ((c3 _ h.1).2 _ h).2.2.1⟩
  have mR : ∀ {k U}, IsOrdinaryLevelParameter T x ζ τ W k U → ∀ a ∈ R, a * D s / (D U / U) ∈ R := fun h a o => by
    rw [div_div_eq_mul_div, mul_div_right_comm, mul_div_assoc]
    exact mul_mem (mul_mem o ((eR _).1 ((c3 _ h.1).2 _ h).2.1)) ((eR _).1 h.2.2.1)
  have te : ∀ U a, th T D U a = D a / (D U / U) := fun U a => by rw [th, div_div_eq_mul_div, mul_comm]
  have tR : ∀ {k U}, IsOrdinaryLevelParameter T x ζ τ W k U → ∀ a ∈ R, th T D U a ∈ R := fun h a o => by simpa only [te, div_mul_cancel₀ _ d0] using mR h _ (r3 a o)
  have tF : ∀ {k U}, IsOrdinaryLevelParameter T x ζ τ W k U → ∀ a ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ k ⊓ V.toSubgroup), th T D U a ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ k ⊓ V.toSubgroup) := fun h a o => (tower_mem_fixedField_iff T _ _).2 fun d i => by
    rw [te, map_div₀ (T.af d) (D a), fU h, ← dc, (tower_mem_fixedField_iff T _ _).1 o d i]
  let G : ℕ → T.KK × T.KK → Prop := fun k a => (Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k a.1 ∧ v a.1 = 1) ∧ (k ≠ 0 → a.2 ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ k ⊓ V.toSubgroup) ∧ IsLeadApproximation T v D ζ (e k) (a.2 * D a.1 / a.1) 1)
  have ex : ∀ {k U}, IsOrdinaryLevelParameter T x ζ τ W k U → ∃ φ ∈ R, G k (U, φ) := fun {k U} h => by
    obtain ⟨a, a1, a2, a3⟩ := ax (Ω' k) (e k) (nc.2.2.2.2 k).1 1 one_pos
    refine ⟨_, mR h a ((eR a).1 a1), ⟨h.2.1, ((c3 _ h.1).2 _ h).1⟩, fun _ => ⟨(tower_mem_fixedField_iff T _ _).2 fun d i => ?_, by rwa [mul_div_assoc, div_mul_cancel₀ _ (div_ne_zero (u0 h).2 (u0 h).1)]⟩⟩
    rw [map_div₀ (T.af d) (a * _), fU h, map_mul, ← dc, (tower_mem_fixedField_iff T _ _).1 a2 d i, (tower_mem_fixedField_top_iff T s).1 co.2.2.1]
  have up : ∀ {F : ℕ → _} {k a}, (∀ n, G n (F n)) → G k a → ∀ n, G n (Function.update F k a n) := fun {F k a} f g => (Function.forall_update_iff F G).2 ⟨g, fun n _ => f n⟩
  have : ∀ k, ∃ a, G k a := fun k => by
    obtain rfl | o := eq_or_ne k 0
    · exact ⟨1, ⟨⟨one_ne_zero, fun d => by simp [show ζ 0 = 1 by simpa using (hz 0).1.pow_eq_one]⟩, map_one v⟩, fun o => (o rfl).elim⟩
    · exact let ⟨_, h⟩ := (c3 k o).1; let ⟨_, _, g⟩ := ex h; ⟨_, g⟩
  choose F hF using this
  replace c2 := fun (F : ℕ → _) (f : ∀ n, G n (F n)) b o => And.intro (c2 V (fun k => (F k).1) b nc.1 o fun k => (f k).1) fun n => d2 (fun k => (F k).1) b V m' e (fun k => (F k).2) n o (fun k => (f k).1) nc fun k => (f k).2
  have vφ : ∀ {a : T.KK} {k}, v (a ^ p ^ k - m' / m) < 1 → v a ≤ 1 := fun h => c5_v1 na (NeZero.ne _) h.le (by simp [lg.1, nc.2.1])
  obtain ⟨φ, φR, gφ⟩ := ex uk
  obtain ⟨a1, a2⟩ := c2 _ (up hF gφ) j uk.1
  simp only [Function.update_self] at a1 a2
  have φF := (gφ.2 uk.1).1
  have v1 := (a1 _ φF).1.trans (vφ (a2 0).1)
  obtain ⟨-, -, -, b1, -, b2⟩ := (c3 j uk.1).2 u uk
  obtain ⟨c, fd, ig, c0, hc⟩ := b2 _ ((eR _).2 (tR uk _ φR)) fun d i => (tower_mem_fixedField_iff T _ _).1 (tF uk _ φF) d ⟨i.2, nc.1 i.1⟩
  have cn : ∀ n, ‖c n‖ ≤ 1 := fun n => (ig.2 ⟨n, rfl⟩).trans v1
  replace c0 := c5_w1 vc co.1 (NeZero.ne _) (a2 1).1 w1 (c0 v1)
  have c1 : ‖c 1‖ = 1 := by
    obtain ⟨o, po, o1⟩ := (b1 1).1 (by simp)
    obtain ⟨c', -, -, i, k⟩ := b2 _ ((eR _).2 (tR uk _ (tR uk _ φR))) fun d i => (tower_mem_fixedField_iff T _ _).1 (tF uk _ (tF uk _ φF)) d ⟨i.2, nc.1 i.1⟩
    have l1 := (k o po).1.unique (hasSum_single 0 fun n z => by simp [o1, z])
    have l2 := (hc o po).2.unique (hasSum_single 0 fun n z => by simp [o1, z])
    rw [th, mul_div_assoc, (r4 o po.1).mu ((eR u).1 uk.2.2.1) (by
      simpa only [div_mul_div_cancel₀ d0] using mul_mem (r3 _ (tR uk _ φR)) ((eR _).1 ((c3 j uk.1).2 u uk).2.1)), l2, o1] at l1
    simpa [PadicComplex.norm_extends, c5_w1 vc co.1 (NeZero.ne _) (a2 2).1 w2 (i ((a1 _ (tF uk _ φF)).1.trans v1))] using congrArg norm l1
  obtain ⟨κ₀, k0, k1⟩ := exists_between ip
  have k2 : 0 < κ₀ := lt_trans (by positivity) k0
  have mu : ∀ {k U}, IsOrdinaryLevelParameter T x ζ τ W k U → ∀ r > (p : ℝ)⁻¹, IsLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) (p ^ k * D U / U) r := fun h r o => (ku _ r).1 _ h.2.1 (by rw [h5, mul_one]; exact (vq _ h.1).trans_lt o)
  obtain ⟨o, po, o1⟩ := (b1 1).1 (by simp)
  have hR : ∀ {k U}, IsOrdinaryLevelParameter T x ζ τ W k U → ∀ a ∈ OrdinaryDiscRegularFunctions T x W, a * D s / (p ^ k * D U / U) ∈ R := fun {k U} h a g => by
    convert mul_mem ((r4 o po.1).cm ((p : Qb p) ^ k)⁻¹) (mR h a ((eR a).1 g)) using 1
    rw [map_inv₀, map_pow, map_natCast]
    field_simp
  have vU : ∀ {k U}, IsOrdinaryLevelParameter T x ζ τ W k U → v (p ^ k * D U / U) = 1 := fun h => by rw [map_div₀, ((c3 _ h.1).2 _ h).2.2.1, ((c3 _ h.1).2 _ h).1, div_one]
  have ml : ∀ {a} b, v a ≤ 1 → v (a * b) ≤ v b := fun b h => by rw [map_mul]; exact mul_le_of_le_one_left (v.nonneg _) h
  have p1' : ∀ {a} k, v a ≤ 1 → v (a ^ k) ≤ 1 := fun k h => by rw [map_pow]; exact pow_le_one₀ (v.nonneg _) h
  have lv : ∀ {a}, a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W → v a ≤ 1 := fun h => co.1.1 _ (a1_lr co.1 h).2
  obtain ⟨a₀, aR, -, l1⟩ := ax H e₀ l0.1 κ₀ k2
  have sR := hR uk a₀ aR
  obtain ⟨s₀, es⟩ : ∃ s₀, a₀ * D s / (p ^ j * D u / u) = s₀ := ⟨_, rfl⟩
  rw [es] at sR
  rw [div_eq_iff (v.ne_zero_iff.1 (by rw [vU uk]; exact one_ne_zero))] at es
  have vξ := c5_v1 na (NeZero.ne _) hξ.le (lv hL)
  have k3 : v (s₀ - ξ / m) < 1 := by
    rw [← mul_one (v _), ← vU uk, ← map_mul, vU uk]
    convert val_add_lt_of_lt na (ordinary_val_sub_lt_of_lead_of_lead na (ky H e₀ l0.1) ⟨l1.1, l1.2.mono fun _ h y o => (h y o).trans k1⟩ l0) ((ml _ vξ).trans_lt (ordinary_val_sub_lt_of_lead_of_lead na (ky ⊤ _ ld.1) ld (mu uk 1 ip))) using 2
    rw [es, mul_sub, div_mul_cancel₀ _ m0]
    ring
  have sv : v s₀ ≤ 1 := by simpa only [sub_add_cancel] using c5_ad na k3.le vξ
  have sm : ∀ a, v (s₀ * a) ≤ v a := fun a => ml a sv
  have k4 : ∀ k, v (s₀ ^ k - (ξ / m) ^ k) < 1 := fun k => by
    induction k with
    | zero => simp
    | succ k i =>
      convert val_add_lt_of_lt na ((sm _).trans_lt i) ((ml _ (p1' k vξ)).trans_lt k3) using 2
      ring
  have s0 : s ≠ 0 := by rintro rfl; simp at d0
  have wt : W.valuation (h₀ / s ^ (N * p ^ A)) = 1 := by rw [map_div₀, wh, map_pow, div_self (by simp [s0])]
  obtain ⟨υ, υL, hυ⟩ := gd.2.2 W co.1 _ (div_mem (a1_lr co.1 hL).1 (pow_mem co.2.2.1 _)) ((W.valuation_le_one_iff _).1 wt.le)
  replace wt : W.valuation υ = 1 := (W.valuation.map_eq_of_sub_lt (by rw [wt, Valuation.map_sub_swap]; exact a1_small co.1 hυ)).trans wt
  obtain ⟨υ', υL', hυ'⟩ := gd.2.2 W co.1 _ (inv_mem (a1_lr co.1 υL).1) ((W.valuation_le_one_iff _).1 (by simp [wt]))
  have zυ : ∀ z, IsOrdinaryPointOver T v x W z → ‖z υ‖ = 1 := fun z h => by
    have Z := r4 z h.1
    have a := (ml _ (lv υL)).trans_lt hυ'
    have b := mul_mem (r1 _ υL') (r1 _ υL)
    rw [mul_sub, mul_inv_cancel₀ (by rintro rfl; simp at wt), mul_comm] at a
    replace a := (Z.le (sub_mem (one_mem _) b)).trans_lt a
    rw [Z.sub (one_mem _) b, Z.mu (r1 _ υL') (r1 _ υL), show z 1 = 1 by simpa [PadicComplex.coe_eq] using Z.cs 1] at a
    refine ((Z.le (r1 _ υL)).trans (lv υL)).eq_or_lt.resolve_right fun l => ?_
    simpa using ultrametric_norm_add_lt₇ a ((norm_mul_le_right_of_norm_le_one ((Z.le (r1 _ υL')).trans (lv υL'))).trans_lt l)
  have k5 : v (s₀ ^ p ^ B - s ^ (N * p ^ A) * υ) < 1 := by
    convert val_add_lt_of_lt na (val_add_lt_of_lt na (k4 (p ^ B)) hξ) ((ml _ (p1' (N * p ^ A) (lv co.2.1))).trans_lt hυ) using 2
    rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero _ s0)]
    ring
  obtain ⟨ι, i1, g, hg, av⟩ := cs s co.2.1 uk rfl
  obtain ⟨ι', i1', g', hg', av'⟩ := cg υ υL uk
  have g0 : ¬ ‖g' 0‖ < 1 := fun l => by
    simpa [zυ o po] using ultrametric_norm_add_lt₇ ((av' o po 1).trans_lt (by simp [o1, ip])) ((PadicComplex.norm_extends ..).trans_lt l)
  obtain ⟨κ, j0, j1, j2, j2', j3⟩ : ∃ κ < (1 : ℝ), κ₀ ≤ κ ∧ ι ≤ κ ∧ ι' ≤ κ ∧ v (s₀ ^ p ^ B - s ^ (N * p ^ A) * υ) ≤ κ :=
    ⟨_, max_lt k1 (max_lt i1 (max_lt i1' k5)), by simp only [le_max_iff, le_refl, true_or, or_true, and_self]⟩
  obtain ⟨δ, δ0, rfl⟩ : ∃ δ > (0 : ℝ), (p : ℝ) ^ (-(δ * p ^ B)) = κ := ⟨_, div_pos (neg_pos.2 (Real.logb_neg p1 (k2.trans_le j1) j0)) (show (0 : ℝ) < p ^ B by positivity),
    by rw [div_mul_cancel₀ _ (by positivity), neg_neg, Real.rpow_logb (by positivity) p1.ne' (k2.trans_le j1)]⟩
  have j4 := k0.le.trans j1
  have δ1 : δ * p ^ B ≤ 1 := by rwa [← Real.rpow_neg_one, Real.rpow_le_rpow_left_iff p1, neg_le_neg_iff] at j4
  replace j1 := j1.trans (Real.rpow_le_rpow_of_exponent_le p1.le (neg_le_neg (le_mul_of_one_le_right δ0.le (one_le_pow₀ p1.le))))
  have n0 : N ≠ 0 := by rintro rfl; simp at pn
  refine ⟨_, fd, δ, δ0, fun K₁ hK K ε ϖ i b U β w l ν lt ro uU hβ hν hδ hw hl => ?_⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = ν / p ^ b / N / p ^ (b + A - B) := ⟨_, rfl⟩
  rw [← hμ]
  obtain ⟨k, eb⟩ : ∃ k, b = j + (i + (k + 1)) := ⟨b - j - i - 1, by omega⟩
  have e1 : b - j = i + (k + 1) := by omega
  have e2 : b - i = j + (k + 1) := by omega
  have q0 := sub_pos.2 p1
  have μ1 := (Real.rpow_lt_one_of_one_lt_of_neg p1 (neg_lt_zero.2 (show 0 < μ by rw [hμ, hν]; positivity)))
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (p : ℝ)⁻¹ by positivity) μ1
  obtain ⟨t, t1, t2, t3⟩ := hg b
  choose t' t4 t5 using hg' b
  choose c' f1 f2 using fun n => (ro.2.2.2 (c n) (hK (subset_adjoin _ _ ⟨n, rfl⟩))).2
  replace f2 : ∀ n, ‖c' n ^ p ^ (b - j) - c n‖ ≤ (p : ℝ)⁻¹ := fun n => (f2 n).trans (by rw [← one_div]; gcongr; exact cn n)
  have f3 := fun n => c5_le1 (NeZero.ne _) ((f2 n).trans ip.le) (cn n)
  have f4 : ∀ n, ‖c n‖ = 1 → ‖c' n‖ = 1 := fun n o => (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (p ^ (b - j)))).1 (by rw [← norm_pow, c2_eq (o ▸ (f2 n).trans_lt ip), o])
  have tP : ∀ t : ℕ → Qb p, (∀ n, t n ∈ K ∧ ‖t n‖ ≤ 1) → PowerSeries.trunc (M + 2) (.mk t) ∈ integralPolynomialsOverSubfield K := fun t h n => by
    simp only [PowerSeries.coeff_trunc, PowerSeries.coeff_mk]
    split_ifs
    exacts [h n, by simp]
  have tu : ∀ t : Qb p, PadicElementCondition t → t ≠ 0 → ‖t‖ = 1 := fun t ⟨a, b, c⟩ o => (c2_t1 ⟨a, b, c⟩).antisymm (by simpa [inv_le_one₀ (norm_pos_iff.2 o)] using c2_t1 (t := t⁻¹) ⟨a, b, by rw [inv_pow, c]⟩)
  obtain ⟨Ψ, P1, P2, P3, P4⟩ := exists_root_coprime_order_mod_p_on_disc ro.2.1 (tP c' fun n => ⟨f1 n, f3 n⟩) (L := ((PowerSeries.trunc (M + 2) (.mk t)).divX ^ (N * p ^ A) * PowerSeries.trunc (M + 2) (.mk t')) ^ p ^ (b - B - 1))
    (pow_mem (mul_mem (pow_mem (fun n => by rw [Polynomial.coeff_divX]; exact tP t (fun n => ⟨ro.2.1.2.2.1 _ (t1 n).1, c2_t1 (t1 n).1⟩) _) _) (tP t' fun n => ⟨ro.2.1.2.2.1 _ (t4 n), c2_t1 (t4 n)⟩)) _)
    (by simpa [PowerSeries.coeff_trunc] using f4 0 c0) (by simpa [PowerSeries.coeff_trunc] using f4 1 c1) (by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp only [Polynomial.eval_pow, Polynomial.eval_mul, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX]
      simp [PowerSeries.coeff_trunc, tu _ (t1 1).1 t3, tu _ (t4 0) fun e => g0 (lt_of_le_of_lt (by simpa [e, hp.out.ne_zero] using t5 0) i1')]) pn μ1
  refine ⟨Ψ, fun n => ⟨(P1 n).1, ?_⟩, P2, P3, κ₀, k2, fun a z ρ ⟨g1, _, g2⟩ pc rz => ?_⟩
  · rw [← Nat.cast_pow, ← Nat.cast_mul]
    exact exists_teichmuller_valuation_sub_ge ro.2.1 (P1 n).1 (P1 n).2
  have Z := r4 z pc.1
  obtain ⟨ψ, ψR, gψ⟩ := ex uU
  obtain ⟨a3, a4⟩ := c2 _ (up (up hF gφ) gψ) b uU.1
  replace a4 := And.intro (a4 0).1 ((a4 1).2 j (by omega) uk.1)
  simp only [Function.update_self, Function.update_of_ne (show j ≠ b by omega), Function.iterate_one, Function.iterate_zero, id] at a3 a4
  have a6 := fun a o => (a3 a o).1
  obtain ⟨a3, a5⟩ := a3 ψ (gψ.2 uU.1).1
  replace a3 := a3.trans (vφ a4.1)
  have n1 := (Z.le (tR uU ψ ψR)).trans a3
  have dR := sub_mem (r2 (T₀ ^ p ^ i) ψ ψR) ψR
  obtain ⟨U0, U1⟩ := u0 uU
  obtain ⟨h, eh⟩ : ∃ h, h = a * D s / (p ^ b * D U / U) := ⟨_, rfl⟩
  replace hR : h ∈ R := eh ▸ hR uU a g1
  have : (OrdinaryCyclicTowerLevel τ b).Normal := Subgroup.Normal.comap inferInstance _
  have x1 := (Z.le (sub_mem (sub_mem hR sR) dR)).trans (show _ ≤ (p : ℝ) ^ (-δ) by
    have := ordinary_val_lead_twisted_class_sub_le na (fun n => (hz n).1) dc iv (ky H e₀ l0.1) (ky (Ω' b) _ (nc.2.2.2.2 b).1) (ky (Ω b) w hw.1) (pow_mem (nc.1 t0) _) hl hw.2 (fun a o => by
      rw [show ((p ^ b : ℕ) : T.KK) * p * D a / a = th T D U a / a * ((p ^ b * D U / U) * p ^ 1) by rw [th, Nat.cast_pow]; field_simp]
      exact (ml _ (by rw [map_div₀]; exact div_le_one_of_le₀ (a6 a o) (v.nonneg _))).trans ((ml _ (vU uU).le).trans ((vq 1 one_ne_zero).trans k0.le)))
      (by rw [Nat.cast_pow]; exact (vq b uU.1).trans k0.le) l1 (gψ.2 uU.1).2 g2
    rw [mul_div_assoc, map_mul (T.af _), fU uU] at this
    rw [← one_mul (v _), ← vU uU, ← map_mul]
    convert c5_ad na (this.trans j1) ((sm _).trans ((ordinary_val_sub_lt_of_lead_of_lead na (ky ⊤ _ ld.1) (mu uk _ k0) (mu uU _ k0)).le.trans j1)) using 2
    rw [eh, es, Nat.cast_pow, mul_sub, mul_sub, mul_div_cancel₀ _ (by simp [p0, U0, U1])]
    ring)
  have x3 := (Z.le (sub_mem dR (show (ζ (b - i) - 1) • th T D U ψ ∈ R by rw [Algebra.smul_def]; exact mul_mem (Z.cm _) (tR uU ψ ψR)))).trans ((a5 i (by omega)).trans (mul_le_of_le_one_right (by positivity) (vφ a4.1)))
  rw [Z.sub (sub_mem hR sR) dR, Z.sub hR sR] at x1
  rw [Algebra.smul_def, Z.sub dR (mul_mem (Z.cm _) (tR uU ψ ψR)), Z.mu (Z.cm _) (tR uU ψ ψR), Z.cs, ← PadicComplex.norm_extends, e2] at x3
  have nz := fun n => SurfaceGroupOuterActions.C.norm_primitiveRoot_sub_one₂ ((hz (n + 1)).1.map_of_injective (algebraMap _ ℂ_[p]).injective)
  have x7 : ‖((ζ (j + (k + 1)) - 1 : Qb p) : ℂ_[p])‖ = (p : ℝ) ^ (-(ν / p ^ b)) := by
    rw [PadicComplex.coe_eq, map_sub, map_one, ← add_assoc, nz, hν, eb]
    congr 1
    field_simp
    ring
  have y1 := ((b1 _).2 ⟨z, pc, rfl⟩).le
  have u1 : ‖z u‖ ≤ 1 := by simpa using ultrametric_norm_add_le₃ y1 norm_one.le
  have y2 := norm_sub_le_of_norm_le_of_norm_le (norm_pow_le_one_of_norm_le_one₃ u1 (p ^ j)) norm_one.le
  have ρ1 := c5_le1 (NeZero.ne _) (le_trans rz ip.le) y1
  have rσ : ‖(ρ : ℂ_[p]) ^ p ^ b - (z u ^ p ^ j - 1)‖ ≤ (p : ℝ)⁻¹ := by
    convert norm_sub_le_of_norm_le_of_norm_le ((norm_pow_sub_pow_le_norm_sub₇ (norm_pow_le_one_of_norm_le_one₃ ρ1 _) y1 (p ^ j)).trans rz) ((norm_pow_sub_sub_pow_sub_pow_le u1 norm_one.le j).trans_eq (by simp)) using 2
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (by omega)]
    ring
  have mυ := mul_mem (pow_mem (r1 _ co.2.1) (N * p ^ A)) (r1 _ υL)
  replace j3 := (Z.le (sub_mem (pow_mem sR _) mυ)).trans j3
  rw [Z.sub (pow_mem sR _) mυ, Z.pow sR, Z.mu (pow_mem (r1 _ co.2.1) _) (r1 _ υL), Z.pow (r1 _ co.2.1)] at j3
  have zs := (Z.le (r1 _ co.2.1)).trans (lv co.2.1)
  have eq : p ^ (b + A - B) * N * p ^ B = p ^ b * (N * p ^ A) := by rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (by omega)]; ring
  rw [← eh]
  clear cs cg d2 c3 c2 a1 a2 b2 ku ax ky
  refine ⟨fun o => ?_, fun o => ?_⟩
  · have tl : ∀ {y : ℂ_[p]} {N}, ‖y‖ ≤ 1 → ‖(ρ : ℂ_[p]) ^ p ^ N - y‖ ≤ (p : ℝ)⁻¹ → ∀ n ≥ M + 2, ‖y ^ n‖ ≤ (p : ℝ)⁻¹ := fun {y N} a b n l => by
      have : ‖((ρ : ℂ_[p]) ^ p ^ N) ^ n‖ ≤ (p : ℝ)⁻¹ := by
        rw [← pow_mul, norm_pow]
        refine (pow_le_pow_of_le_one (norm_nonneg _) ρ1 (le_trans (show M ≤ n by omega) (Nat.le_mul_of_pos_left n (NeZero.pos _)))).trans (le_trans ?_ hM.le)
        exact pow_le_pow_left₀ (norm_nonneg _) ((PadicComplex.norm_extends ..).trans_le o) M
      simpa only [sub_sub_cancel] using norm_sub_le_of_norm_le_of_norm_le this ((norm_pow_sub_pow_le_norm_sub₇ (norm_pow_le_one_of_norm_le_one₃ ρ1 _) a n).trans b)
    rw [PadicComplex.norm_extends] at ρ1
    obtain ⟨Q1, Q2⟩ := P4 ρ o
    have Q3 := (norm_eval_le_one_and_norm_eval_sub_coeff_zero_le P1 ρ1).1
    obtain ⟨S1, S2⟩ := c5_pol j4 (fun n => c2_t1 (t1 n).1) (fun n => (t1 n).2.trans j2) ρ1 y2 (rσ.trans j4) (M + 2)
    obtain ⟨-, S3⟩ := c5_pol j4 (fun n => c2_t1 (t4 n)) (fun n => (t5 n).trans j2') ρ1 y2 (rσ.trans j4) (M + 2)
    have tm := (max_le le_rfl (norm_pow (α := ℂ_[p]) _ _ ▸ tl y2 rσ _ le_rfl)).trans j4
    replace S2 := norm_sub_le_of_norm_le_of_norm_le S2 (((av z pc).2 (M + 2)).trans tm)
    replace S3 := norm_sub_le_of_norm_le_of_norm_le S3 ((av' z pc (M + 2)).trans tm)
    rw [sub_sub_sub_cancel_right] at S2 S3
    obtain ⟨Λ, eΛ⟩ : ∃ Λ, Λ = (((PowerSeries.trunc (M + 2) (.mk t)).divX ^ (N * p ^ A) * PowerSeries.trunc (M + 2) (.mk t')) ^ p ^ (b - B - 1)).eval ρ := ⟨_, rfl⟩
    rw [← eΛ, ← PadicComplex.norm_extends] at Q1 Q2
    have eS : (Λ ^ p * (ρ ^ p ^ (b + A - B)) ^ N) ^ p ^ B = ((PowerSeries.trunc (M + 2) (.mk t)).eval ρ ^ p ^ b) ^ (N * p ^ A) * (PowerSeries.trunc (M + 2) (.mk t')).eval ρ ^ p ^ b := by
      have := congrArg (Polynomial.eval ρ) (Polynomial.divX_mul_X_add (PowerSeries.trunc (M + 2) (.mk t)))
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, PowerSeries.coeff_trunc, PowerSeries.coeff_mk, t2, ite_self, add_zero] at this
      rw [← this, eΛ, mul_pow, ← pow_mul ρ, ← pow_mul ρ, eq, Polynomial.eval_pow, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_add, show b - B - 1 + (B + 1) = b by omega]
      simp only [Polynomial.eval_pow, Polynomial.eval_mul]
      ring
    replace eS := congrArg (algebraMap _ ℂ_[p]) eS
    have Q4 : ‖(Λ : ℂ_[p]) ^ p‖ = 1 := by rw [norm_pow, Q1, one_pow]
    have x2 := norm_sub_le_rpow_of_norm_pow_sub_pow_le (N := B) ((norm_mul_le_right_of_norm_le_one Q4.le).trans (norm_pow_le_one_of_norm_le_one₃ (norm_pow_le_one_of_norm_le_one₃ ((PadicComplex.norm_extends p ρ).trans_le ρ1) (p ^ (b + A - B))) N)) ((Z.le sR).trans sv) δ1 (by
      convert norm_sub_le_of_norm_le_of_norm_le (ultrametric_norm_add_le₃ ((norm_mul_le_right_of_norm_le_one (norm_pow_le_one_of_norm_le_one₃ (norm_pow_le_one_of_norm_le_one₃ S1 (p ^ b)) (N * p ^ A))).trans S3) ((norm_mul_le_right_of_norm_le_one (zυ z pc).le).trans ((norm_pow_sub_pow_le_norm_sub₇ (norm_pow_le_one_of_norm_le_one₃ S1 _) zs (N * p ^ A)).trans S2))) j3 using 2
      simp only [PadicComplex.coe_eq, map_mul, map_pow] at eS ⊢
      rw [eS]
      ring)
    rw [mul_div_cancel_right₀ _ (by positivity)] at x2
    refine ⟨_, Q4, ?_⟩
    obtain ⟨x6, x4⟩ := c5_pol le_rfl f3 f2 ρ1 y1 rz (M + 2)
    have lp : (1 / (p - 1) : ℝ) ≤ 1 := (div_le_one q0).2 (by linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp.out.two_le])
    have x8 := (Z.le (sub_mem (pow_mem (tR uU ψ ψR) _) (tR uk φ φR))).trans a4.2
    rw [Z.sub (pow_mem (tR uU ψ ψR) _) (tR uk φ φR), Z.pow (tR uU ψ ψR), ← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub, map_one, nz 0, pow_zero, one_mul, neg_div] at x8
    replace x4 := norm_sub_le_rpow_of_norm_pow_sub_pow_le (N := b - j) n1 x6 lp (by
      convert ultrametric_norm_add_le₃ x8 ((norm_sub_le_of_norm_le_of_norm_le (norm_sub_sum_range_le_of_hasSum (hc z pc).1 (M + 2) fun n l => (norm_mul_le_right_of_norm_le_one ((PadicComplex.norm_extends ..).trans_le (cn n))).trans (tl y1 rz n l)) x4).trans
        (Real.rpow_neg_one (p : ℝ) ▸ Real.rpow_le_rpow_of_exponent_le p1.le (neg_le_neg lp))) using 2
      ring)
    replace x4 := norm_sub_le_of_norm_le_of_norm_le x4 (Q2.trans (Real.rpow_neg_one (p : ℝ) ▸ Real.rpow_le_rpow_of_exponent_le p1.le (neg_le_neg ((div_le_self (by positivity) (one_le_pow₀ p1.le)).trans lp))))
    rw [← PadicComplex.norm_extends] at hβ Q3
    replace hϱ := congrArg (algebraMap _ ℂ_[p]) hϱ
    have z1 : ∀ n, ‖algebraMap _ ℂ_[p] (ζ n)‖ ≤ 1 := fun n => (ProPGrothendieck.CurveTowers.O.norm_eq_one_of_pow_eq_one_of_ne_zero₂ (NeZero.ne (p ^ n)) (by rw [← map_pow, (hz n).1.pow_eq_one, map_one])).le
    simp only [PadicComplex.coe_eq, map_sub, map_pow, map_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, map_add, map_mul,
      sub_sub_sub_cancel_right] at hβ hϱ x1 x2 x3 x4 x7 Q3 Q4 ⊢
    have ϱ1 := c5_le1 n0 (a := algebraMap _ ℂ_[p] ϱ) (b := 0) (by rw [sub_zero, hϱ]; exact norm_sub_le_of_norm_le_of_norm_le (z1 j) norm_one.le) (by simp)
    have β1 := c5_le1 (NeZero.ne _) (hβ.trans ip.le) ϱ1
    replace hβ := (norm_pow_sub_pow_le_norm_sub₇ (norm_pow_le_one_of_norm_le_one₃ β1 _) ϱ1 N).trans hβ
    have x5 := norm_sub_le_rpow_of_norm_pow_sub_pow_le (N := k + 1) (norm_pow_le_one_of_norm_le_one₃ (norm_pow_le_one_of_norm_le_one₃ β1 (p ^ i)) N) (norm_sub_le_of_norm_le_of_norm_le (z1 (j + (k + 1))) norm_one.le) le_rfl (by
      rw [Real.rpow_neg_one]
      convert ultrametric_norm_add_le₃ hβ ((norm_pow_sub_sub_pow_sub_pow_le (z1 (j + (k + 1))) norm_one.le (k + 1)).trans_eq (by simp)) using 2
      rw [← map_pow _ (ζ _), pow_prime_pow_add_of_compatible_roots fun n => (hz n).2, hϱ, e1]
      ring)
    rw [e1] at x4
    have := norm_sub_add_mul_le_rpow_neg_min Y.odd uk.1 hν x1 x2 x3 x4 x5 ((norm_mul_le_right_of_norm_le_one Q4.le).trans (norm_pow_le_one_of_norm_le_one₃ Q3 N)) (eb ▸ x7)
    rw [← eb] at this
    convert this using 3
    ring
  have e3 : -μ * (p ^ (b + A - B) * N : ℕ) = -(ν / p ^ b) := by rw [hμ]; push_cast; field_simp
  have l2 : (p : ℝ) ^ (-δ) ≤ p ^ (-(ν / p ^ b)) := Real.rpow_le_rpow_of_exponent_le p1.le (neg_le_neg hδ)
  have l3 : (p : ℝ) ^ (-(ν / p ^ b)) < ‖(ρ : ℂ_[p]) ^ (p ^ (b + A - B) * N)‖ := by
    rw [← e3, Real.rpow_mul (by positivity), Real.rpow_natCast, norm_pow, PadicComplex.norm_extends]
    exact pow_lt_pow_left₀ (not_le.1 o) (by positivity) (mul_ne_zero (NeZero.ne _) n0)
  have l4 : (p : ℝ) ^ (-(ν / p ^ b)) ≤ 1 := l3.le.trans (norm_pow_le_one_of_norm_le_one₃ ρ1 _)
  rw [x7] at x3
  have l5 := ultrametric_norm_add_le₃ (x3.trans (pow_le_of_le_one (by positivity) l4 two_ne_zero)) (show ‖((ζ (j + (k + 1)) - 1 : Qb p) : ℂ_[p]) * z (th T D U ψ)‖ ≤ _ by rw [mul_comm]; exact (norm_mul_le_right_of_norm_le_one n1).trans_eq x7)
  refine not_le.1 fun n => l3.not_ge ?_
  rw [sub_add_cancel] at l5
  have l6 := norm_sub_le_of_norm_le_of_norm_le n (ultrametric_norm_add_le₃ (x1.trans l2) l5)
  simp only [sub_add_cancel, sub_sub_cancel] at l6
  have l7 : (p : ℝ) ^ (-(δ * p ^ B)) ≤ ((p : ℝ) ^ (-(ν / p ^ b))) ^ p ^ B := by
    rw [← neg_mul, Real.rpow_mul (by positivity), ← Nat.cast_pow p B, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) l2 _
  have l8 := norm_sub_le_of_norm_le_of_norm_le ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) l6 _)) (j3.trans l7)
  rw [sub_sub_cancel, norm_mul, zυ z pc, mul_one, norm_pow] at l8
  have l9 := ultrametric_norm_add_le₃ (rσ.trans (j4.trans (le_max_left _ _))) ((av z pc).1.trans (max_le_max j2 le_rfl))
  rw [sub_add_cancel] at l9
  refine le_of_pow_le_pow_left₀ (NeZero.ne (p ^ B)) (by positivity) ?_
  rw [← norm_pow, ← pow_mul, eq, pow_mul, norm_pow]
  rcases le_max_iff.1 l9 with a | a
  · exact (pow_le_of_le_one (norm_nonneg _) (norm_pow_le_one_of_norm_le_one₃ ρ1 _) (mul_ne_zero n0 (NeZero.ne _))).trans (a.trans l7)
  · exact (pow_le_pow_left₀ (norm_nonneg _) a _).trans l8
end ProPGrothendieck.CurveTowers.A.P
