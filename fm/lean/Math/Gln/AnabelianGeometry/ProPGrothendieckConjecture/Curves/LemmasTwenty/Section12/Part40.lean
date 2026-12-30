import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part27
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part54

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter PowerSeries IntermediateField ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SurfaceActionLimitTower.A
open ProPGrothendieck.CurveTowers.C (ssT bounded_series_comp_hasSum bounded_series_taylor_recentre iterate_derivative_ssT taylorSeries_add₂ taylorSeries_mul₃ hasSum_coeff_ssT_chain_rule norm_pow_pow_sub_pow_pow_le_norm_p_pow mem_of_fixed_inf_of_free_action_via_galois)
open ProPGrothendieck.CurveTowers.O (padicComplex_norm_prime_pos₂ padicComplex_norm_prime_lt_one₆ norm_sub_le_of_hasSum_tail sh_term regularAtPlacesSubring)
open AbsoluteGrothendieck.L0 (Qb)
theorem span_sub_action_eq_top (pt : LocalDiscPointsLemma) : AW fun p _ _ T v D _ U => ∀ W s, IsUnbranchedDiscParameter₂ T v D W s → (∀ d, ∀ a ∈ LocalDiscRegularFunctions T W, T.af d a ∈ LocalDiscRegularFunctions T W) ∧ (∀ a ∈ LocalDiscRegularFunctions T W, (∀ z, IsLocalDiscPoint T W z → z a ≠ 0) → a⁻¹ ∈ LocalDiscRegularFunctions T W) ∧
    ∀ B : Subring T.KK, (∀ a, a ∈ B ↔ a ∈ LocalDiscRegularFunctions T W ∧ a ∈ fx (Qb p) T.af U) → (∀ a ∈ B, ∀ d, T.af d a ∈ B) → ∀ d ∉ U, Ideal.span {b : B | ∃ y ∈ B, b.1 = y - T.af d y} = ⊤ := by
  intro p _ Y T v D x ζ O h2 h3 gd h5 iv hin hz W s co
  obtain ⟨-, -, p3, p4⟩ := pt p Y T v D x ζ O h2 h3 gd h5 iv hin hz W s co
  obtain ⟨t, -, al⟩ := T.alg
  have pn : ∀ {V}, PlaceLiesInLocalDisc p W V → IsLocalDiscPoint T W fun a => SurfaceActionLimitTower.A.vl (algebraMap _ ℂ_[p]) a V := fun {V} sz => ⟨fun c => placeValue_algebraMap₄ _ sz.1 c,
    fun a m b n => ⟨placeValue_add₃ _ t sz.1 ((p3 a).1 m V sz) ((p3 b).1 n V sz), placeValue_mul₅ _ t sz.1 ((p3 a).1 m V sz) ((p3 b).1 n V sz)⟩, fun a m l => by
      obtain ⟨c, e, k⟩ := sz.2 a m
      exact ((congrArg _ (placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e)).trans (PadicComplex.norm_extends p c)).trans_lt (k l)⟩
  refine ⟨fun d a ⟨c, c0, m⟩ => ⟨c, c0, section12_lemma23 T d c a ▸ m.map_of_comp_eq (RingHom.id _) (T.af d : T.KK →+* T.KK) (RingHom.ext fun b => ((section12_lemma24 T _).1 (co.1.mL b.2) d).symm)⟩,
    fun a m o => (p3 _).2 fun V h => by_contra fun n => o _ (pn h) ((placeValue_eq_of_valuation_sub_lt_one₃ _ h.1 (c := 0) (by simpa using (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (.inr n))).trans (map_zero _)), fun B hB st d n => ?_⟩
  obtain ⟨U₀, z₀, -⟩ := co.1.2.2.2.2.2.snd.choose_spec.2.2.1 0 (by simp)
  by_contra e
  obtain ⟨V, v1, v2⟩ := Ideal.image_subset_nonunits_valuationSubring _ e
  have k : ∀ {U}, PlaceLiesInLocalDisc p W U → ∃ b, V.valuation b < 1 ∧ ¬ U.valuation b < 1 := fun {U} h => by
    by_contra! o
    refine n ((p4 _ (pn h)).2.1 d fun b b1 b2 => ?_)
    have m := (hB b).2 ⟨b1, b2⟩
    obtain ⟨c, e⟩ := exists_valuation_sub_algebraMap_lt_one₅ T h.1 ((p3 b).1 b1 U h)
    rw [placeValue_eq_of_valuation_sub_lt_one₃ _ h.1 e, placeValue_eq_of_valuation_sub_lt_one₃ _ h.1 (c := c)]
    simpa using U.valuation.map_sub_lt e (o _ (v2 ⟨⟨_, sub_mem m (st b m d)⟩, Ideal.subset_span ⟨b, m, rfl⟩, rfl⟩))
  have le : ∀ {a}, a ∈ fx (Qb p) T.af ⊤ → (∀ U, PlaceLiesInLocalDisc p W U → a ∈ U) → a ∈ V := fun {a} m h => v1 ((hB a).2 ⟨(p3 a).2 h, section12_lemma16 T _ m⟩)
  have pl : IsPlaceTrivialOnConstants (Qb p) V := place_of_ne_top_of_isAlgClosed (by
    rintro rfl
    obtain ⟨b, b1, b2⟩ := k z₀
    exact ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 b1).elim (fun o => b2 (by simp [o])) (· trivial)) fun c => le (IntermediateField.algebraMap_mem _ c) fun U h => place_algebraMap_mem h.1 c
  refine (k (U := V) ⟨pl, fun b m => ?_⟩).elim fun _ o => o.2 o.1
  obtain ⟨c, e⟩ := exists_valuation_sub_algebraMap_lt_one₅ T pl (le (co.1.mL m) ((co.1.2.2.1 b).1 m).2.2)
  refine ⟨c, e, fun u => by_contra fun l => ?_⟩
  have w : ∀ U, PlaceLiesInLocalDisc p W U → ¬ U.valuation (b - algebraMap _ _ c) < 1 := fun U h o => let ⟨_, e, k⟩ := h.2 b m; l (place_residue_unique h.1 e o ▸ k u)
  exact ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 e).elim (fun o => w _ z₀ (by simp [o])) (· (le (inv_mem (sub_mem (co.1.mL m) (IntermediateField.algebraMap_mem _ c))) fun U h => by_contra fun o => w U h ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (.inr o))))
theorem virtuallySolubleAction_of (_ : AllLocalLayersSmooth) (_ : LocalKummerFormExists) (pt : LocalDiscPointsLemma) (sh : LocalSheetsOfOneRadius) (_ : LocalPoleRemovalLemma) (ky : LocalKummerRootsExist) (eq : LocalDiscEquivariance) (_ : C2) (c3 : C3) : LocalDiscAuxiliaryStatement := by
  intro p _ Y T v D x ζ O h2 h3 gd h5 iv hin hz ϱ τ T₀ m g1 g2 g3 g4 g5 ld t0 W s co wm P
  have pp : p.Prime := Fact.out
  obtain ⟨c1, c3⟩ := c3 p Y T v D x ζ O h2 h3 gd h5 iv hin hz ϱ τ T₀ m g1 g2 g3 g4 g5 ld t0 W s co wm
  obtain ⟨hA, iy, sp⟩ := span_sub_action_eq_top pt p Y T v D x ζ P.toOpenSubgroup h2 h3 gd h5 iv hin hz W s co
  have s0 : D s ≠ 0 := co.1.d0 gd.1.1 h5
  replace pt := fun O => pt p Y T v D x ζ O h2 h3 gd h5 iv hin hz W s co
  obtain ⟨p1, -, p3, p4⟩ := pt P.toOpenSubgroup
  obtain ⟨ρ, r0, sh⟩ := sh p Y T v D x ζ P.toOpenSubgroup h2 h3 gd h5 iv hin hz W s co
  replace ky := ky p Y T v D x ζ O h2 h3 gd h5 iv hin hz
  replace eq := eq p Y T v D x ζ P.toOpenSubgroup h2 h3 gd h5 iv hin hz
  have q0 := padicComplex_norm_prime_pos₂ (p := p)
  have q1 := padicComplex_norm_prime_lt_one₆ (p := p)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (mul_pos (pow_pos q0 2) r0) q1
  have j1 : ‖(p : ℂ_[p])‖ ^ j < ρ := hj.trans_le (mul_le_of_le_one_left r0.le (pow_le_one₀ q0.le q1.le))
  have w0 : ‖(p : ℂ_[p])‖ ≤ ‖ϱ 0‖ := (padicComplex_norm_prime₄.trans_le g2).trans (pow_le_of_le_one (norm_nonneg _) g1 (pow_ne_zero _ pp.ne_zero))
  have wk : ∀ k, ‖ϱ k‖ ≤ 1 ∧ ‖(p : ℂ_[p])‖ ≤ ‖ϱ k‖ := fun k => by
    induction k with
    | zero => exact ⟨g1, w0⟩
    | succ k i =>
      rw [← (g3 k).1, norm_pow] at i
      have := (pow_le_one_iff_of_nonneg (norm_nonneg _) pp.ne_zero).1 i.1
      exact ⟨this, i.2.trans (pow_le_of_le_one (norm_nonneg _) this pp.ne_zero)⟩
  let A := (regularAtPlacesSubring _).copy (LocalDiscRegularFunctions T W) (Set.ext p3)
  let B := A ⊓ (fx (Qb p) T.af P.toSubgroup).toSubring
  have fs := (section12_lemma24 T _).1 co.1.2.1.1
  have dc := section12_lemma6 T D fun a m => (gd.2.2.2.2 a m).1
  replace hA : ∀ d, ∀ a ∈ A, T.af d a ∈ A := hA
  have rc : ∀ c : Qb p, algebraMap _ T.KK c ∈ A := fun c => (p3 _).2 fun V h => SurfaceActionLimitTower.A.place_algebraMap_mem h.1 c
  have fB : ∀ a ∈ B, ∀ d ∈ P.toSubgroup, T.af d a = a := fun a m => (section12_lemma19 T _ _).1 m.2
  have hB : ∀ a ∈ B, ∀ d, T.af d a ∈ B := fun a m d => ⟨hA d a m.1, (section12_lemma19 T _ _).2 fun e o => by
    conv_rhs => rw [← fB a m _ (P.isNormal'.conj_mem' e o d)]
    simp only [← RingAut.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]⟩
  have sB : s ∈ B := ⟨⟨1, one_ne_zero, by rw [one_smul]; exact isIntegral_algebraMap (A := T.KK) (x := (⟨s, co.1.sA⟩ : W.A))⟩, section12_lemma16 T _ co.1.2.1.1⟩
  have it : ∀ d w, T.af d w = w → ∀ k a, T.af d ((D · / D w)^[k] a) = (D · / D w)^[k] (T.af d a) := fun d w o =>
    Function.Semiconj.iterate_right (f := T.af d) fun a => by rw [map_div₀, ← dc, ← dc, o]
  have dB : ∀ k, ∀ a ∈ B, (D · / D s)^[k] a ∈ B := fun k a m => ⟨Set.MapsTo.iterate p1 k m.1, (section12_lemma19 T _ _).2 fun d o => by rw [it d s (fs d), fB a m d o]⟩
  have ct : ∀ w z a n, coeff n (ssT (D · / D w) z a) = ty T D w z a n := fun _ _ _ _ => coeff_mk _ _
  have bs : ∀ {z}, IsLocalDiscPoint T W z → ∀ a ∈ B, Bd ρ (v a) (ssT (D · / D s) z a) := fun h a m n => ct _ _ _ _ ▸ (sh _ h).1 a m.1 m.2 n
  have tr : ∀ {z z' z''}, LiesOnSameLocalSheet T D W s P.toSubgroup z z' → LiesOnSameLocalSheet T D W s P.toSubgroup z' z'' → ‖z' s - z s‖ < ρ → ‖z'' s - z' s‖ < ρ → LiesOnSameLocalSheet T D W s P.toSubgroup z z'' := fun {z z' z''} h k l l' => ⟨h.1, k.2.1, fun a m m' => by
    obtain ⟨R, r1, r2⟩ := exists_between l'
    have := (bounded_series_taylor_recentre (bs h.1 a ⟨m, m'⟩) l r2 ((norm_nonneg _).trans r1.le) fun k => by
      simpa only [iterate_derivative_ssT, ct] using h.2.2 _ (dB k a ⟨m, m'⟩).1 (dB k a ⟨m, m'⟩).2).2 _ r1
    simp only [ct, sub_add_sub_cancel, sv, coeff_mk] at this
    exact (k.2.2 a m m').tsum_eq ▸ this⟩
  have n0 : ∀ z a, HasSum (fun n => ty T D s z a n * 0 ^ n) (z a) := fun z a => by simpa [ty] using hasSum_single (f := fun n => ty T D s z a n * 0 ^ n) 0 fun n o => by simp [o]
  have nc : ∀ {z y z'}, LiesOnSameLocalSheet T D W s P.toSubgroup z y → IsLocalDiscPoint T W z' → (∀ a ∈ B, z' a = y a) → LiesOnSameLocalSheet T D W s P.toSubgroup z z' := fun h k e => ⟨h.1, k, fun a m m' => by
    rw [e a ⟨m, m'⟩, e s sB]; exact h.2.2 a m m'⟩
  have rf : ∀ {z}, IsLocalDiscPoint T W z → LiesOnSameLocalSheet T D W s P.toSubgroup z z := fun h => ⟨h, h, fun a _ _ => by rw [sub_self]; exact n0 _ a⟩
  have z0 : ∀ {z z'}, LiesOnSameLocalSheet T D W s P.toSubgroup z z' → z' s = z s → ∀ a ∈ B, z' a = z a := fun h e a m => (h.2.2 a m.1 m.2).unique (by rw [e, sub_self]; exact n0 _ a)
  filter_upwards [eventually_ge_atTop (p ^ j + 2)] with n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right hn)
  filter_upwards [eventually_ge_atTop j, eventually_ge_atTop (n + 2)] with b hb hb' u N uk
  obtain ⟨κ, rfl⟩ := Nat.exists_eq_add_of_le' hb
  obtain ⟨u1, u2, -, u4, u5, u6⟩ := (c3 _ uk.1).2 u uk
  obtain ⟨ϖ, hϖ⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) (pow_pos pp.pos (κ + j))
  replace hϖ := (norm_pow _ _).symm.trans (congrArg norm hϖ)
  have l0 : 0 < ‖ϖ‖ := (norm_nonneg _).lt_of_ne fun e => by simp [← hϖ, ← e, pp.ne_zero] at q0
  have l1 : ‖ϖ‖ < 1 := (pow_lt_one_iff_of_nonneg l0.le (pow_ne_zero _ pp.ne_zero)).1 (hϖ ▸ q1)
  have el : ∀ i : ℕ, (p : ℝ) ^ (-(i / (p : ℝ) ^ (κ + j))) = ‖ϖ‖ ^ i := fun i => by
    rw [Real.rpow_neg p.cast_nonneg, ← Real.inv_rpow p.cast_nonneg, ← padicComplex_norm_prime₄, ← hϖ, ← Real.rpow_natCast, ← Real.rpow_mul l0.le, Nat.cast_pow,
      mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.2 pp.ne_zero)), Real.rpow_natCast]
  have lt : ∀ i, ‖ϖ‖ ^ (i + 1) < ‖ϖ‖ ^ i := fun i => pow_lt_pow_right_of_lt_one₀ l0 l1 i.lt_succ_self
  have ln : ‖ϖ‖ ^ n < 1 := pow_lt_one₀ l0.le l1 (by have := pow_pos pp.pos j; omega)
  have hu : ∀ a ∈ A, D a / D u ∈ A := fun a m => div_mul_div_cancel₀ s0 ▸ A.mul_mem (p1 a m) u2
  have n1 : ∀ {z a}, IsPointOverUnramifiedTower T v W z → a ∈ A → v a ≤ 1 → ‖z a‖ ≤ 1 := fun h m e => ((p4 _ h.1).1 _ m).trans e
  obtain ⟨w1, w2⟩ := wk (κ + j)
  have w3 := q0.trans_le w2
  have km := uk.2.1
  have um : u - 1 ∈ A := A.sub_mem uk.2.2.1 A.one_mem
  have ym : 1 + ϱ (κ + j) • (u - 1) ∈ A := A.add_mem A.one_mem (Algebra.smul_def (ϱ (κ + j)) (u - 1) ▸ A.mul_mem (rc _) um)
  have vy : v (1 + ϱ (κ + j) • (u - 1)) ≤ 1 := (h2 _ _).trans (max_le v.map_one.le (by
    rw [Algebra.smul_def, map_mul, h3, sub_eq_add_neg]
    exact mul_le_one₀ w1 (v.nonneg _) ((h2 _ _).trans (by simp [u1]))))
  have zy : ∀ {z}, IsLocalDiscPoint T W z → z (1 + ϱ (κ + j) • (u - 1)) = 1 + ϱ (κ + j) * (z u - 1) := fun {z} h => by
    have o : z 1 = 1 := by simpa [PadicComplex.coe_eq] using h.1 1
    have := (h.2.1 _ um _ A.one_mem).1
    rw [sub_add_cancel, o] at this
    rw [Algebra.smul_def, (h.2.1 _ A.one_mem _ (A.mul_mem (rc _) um)).1, (h.2.1 _ (rc _) _ um).2, h.1, o, this, add_sub_cancel_right]
  have fy : ∀ d, T.af d (1 + ϱ (κ + j) • (u - 1)) = 1 + ϱ (κ + j) • (u - 1) → T.af d u = u := fun d o => by
    rw [map_add, section12_lemma23, map_sub, map_one, add_right_inj] at o
    exact sub_left_inj.1 (smul_right_injective _ (norm_pos_iff.1 w3) o)
  have yi := iy _ ym fun z h e => by
    obtain ⟨d, k⟩ := (c1 z h).1
    have := (u4 _).2 ⟨z, ⟨h, fun a m f l => f d (hin d) ▸ k.2 a m f l⟩, rfl⟩
    rw [zy h, add_eq_zero_iff_neg_eq] at e
    replace e := congrArg norm e
    rw [norm_neg, norm_one, norm_mul, PadicComplex.norm_extends] at e
    exact ((mul_le_of_le_one_left (norm_nonneg _) w1).trans_lt this).ne' e
  generalize 1 + ϱ (κ + j) • (u - 1) = y₀ at km ym vy zy fy yi
  have ny : ∀ {z z' R}, IsPointOverUnramifiedTower T v W z → IsPointOverUnramifiedTower T v W z' → (‖z' y₀ - z y₀‖ ≤ ‖ϱ (κ + j)‖ * R ↔ ‖z' u - z u‖ ≤ R) := fun h k => by
    rw [zy h.1, zy k.1, add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right, norm_mul, PadicComplex.norm_extends, mul_le_mul_iff_right₀ w3]
  have cl : ∀ {z z'}, IsPointOverUnramifiedTower T v W z → IsPointOverUnramifiedTower T v W z' → ‖z' u - z u‖ ≤ ‖ϖ‖ ^ n → ‖z' s - z s‖ ≤ ‖(p : ℂ_[p])‖ ^ j := fun h h' l => by
    have := norm_pow_pow_sub_pow_pow_le_norm_p_pow (k := κ) (n1 h' ym vy) (n1 h ym vy) ((pow_le_pow_left₀ (norm_nonneg _) (((ny h h').2 l).trans (mul_le_of_le_one_left (by positivity) w1)) _).trans
      (by rw [← pow_mul, ← hϖ, pow_add, mul_comm]; exact pow_le_pow_of_le_one l0.le l1.le (by gcongr; omega))) j
    rw [zy h.1, zy h'.1, ← (u5 _ _ h' h).1, pow_succ] at this
    exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left w0 (norm_nonneg _)).trans this) q0
  have ex : ∀ {z c}, IsPointOverUnramifiedTower T v W z → ‖c - z u‖ < 1 → ∃ z', IsPointOverUnramifiedTower T v W z' ∧ z' u = c := fun {z c} h l => (u4 c).1 (by
    simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt l ((u4 _).2 ⟨z, h, rfl⟩)))
  have du : ∀ d, T.af d y₀ = algebraMap _ _ (ζ (κ + j) ^ (τ d).toAdd.appr (κ + j)) * y₀ := fun d => (km.2 ⟨d, trivial⟩).trans (Algebra.smul_def _ _)
  have fu : ∀ d ∈ CyclicTowerLevel₂ τ (κ + j), T.af d u = u := fun d o => fy d <| by
    rw [du, pow_appr_eq_pow_of_toZModPow_eq (a := 0) (hz _).1.pow_eq_one (by rw [Nat.cast_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow]; exact o), pow_zero, map_one, one_mul]
  let I : Subgroup Y.Q :=
    { carrier := LocalGroupSubset T v
      one_mem' := fun a _ => by simp
      mul_mem' := fun {d e} h h' a l => by simpa using abv_add_lt_of_lt_of_lt h2 ((iv d _).trans_lt (h' a l)) (h a l)
      inv_mem' := fun {d} h a l => by rw [← iv d, map_sub, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, v.map_sub]; exact h a l }
  let H := I ⊓ CyclicTowerLevel₂ τ (κ + j)
  have rep : ∀ a ∈ A, (∀ d ∈ H, T.af d a = a) → ∀ z, IsPointOverUnramifiedTower T v W z → ∀ R < 1, 0 ≤ R → Bd R (v a) (ssT (D · / D u) z a) ∧ ∀ z', IsPointOverUnramifiedTower T v W z' → ‖z' u - z u‖ < R → z' a = sv (ssT (D · / D u) z a) (z' u - z u) := by
    have e1 : ∀ a ∈ A, (∀ d ∈ H, T.af d a = a) → ∃ f : ℂ_[p]⟦X⟧, Bd 1 (v a) f ∧ ∀ z, IsPointOverUnramifiedTower T v W z → HasSum (fun n => coeff n f * (z u - 1) ^ n) (z a) ∧ HasSum (fun n => coeff n (PowerSeries.derivative (R := _) f) * (z u - 1) ^ n) (z (D a / D u)) := fun a m o => by
      obtain ⟨c, -, g, -, h⟩ := u6 a m o
      exact ⟨.mk fun n => c n, fun n => by simpa using g.2 ⟨n, rfl⟩, fun z k => by simpa [coeff_derivative, mul_comm] using h z k⟩
    have e2 : ∀ i, ∀ a ∈ A, (∀ d ∈ H, T.af d a = a) → ∀ (f : ℂ_[p]⟦X⟧) M, Bd 1 M f → (∀ z, IsPointOverUnramifiedTower T v W z → HasSum (fun n => coeff n f * (z u - 1) ^ n) (z a)) →
        ∀ z, IsPointOverUnramifiedTower T v W z → HasSum (fun n => coeff n ((PowerSeries.derivative (R := _))^[i] f) * (z u - 1) ^ n) (z ((D · / D u)^[i] a)) := fun i => by
      induction i with
      | zero => exact fun _ _ _ _ _ _ h => h
      | succ i ih =>
        intro a m o f M b h
        obtain ⟨g, g1, g2⟩ := e1 a m o
        obtain rfl : f = g := mp_ident b g1 one_pos one_pos fun t l => by
          obtain ⟨z, k, e⟩ := (u4 (t + 1)).1 (by simpa using l)
          simpa [e, sv] using (h z k).tsum_eq.trans (g2 z k).1.tsum_eq.symm
        refine ih _ (hu a m) (fun d w => (it d u (fu d w.2) 1 a).trans (by rw [o d w]; rfl)) _ M (fun n => ?_) fun z k => (g2 z k).2
        rw [coeff_derivative, one_pow, mul_one, norm_mul, ← Nat.cast_succ]
        exact (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans (by simpa using b (n + 1))
    intro a m o z h R r1 r2
    obtain ⟨f, f1, f2⟩ := e1 a m o
    have := bounded_series_taylor_recentre f1 ((u4 _).2 ⟨z, h, rfl⟩) r1 r2 fun i => e2 i a m o f _ f1 (fun z k => (f2 z k).1) z h
    exact ⟨this.1, fun z' k l => (f2 z' k).1.unique (by simpa only [sub_add_sub_cancel, ssT] using this.2 _ l)⟩
  have gb : ∀ {z}, IsPointOverUnramifiedTower T v W z → ∀ a ∈ B, Bd (‖ϖ‖ ^ n) (v a) (ssT (D · / D u) z a) ∧ ∀ z', IsPointOverUnramifiedTower T v W z' → ‖z' u - z u‖ < ‖ϖ‖ ^ n →
      HasSum (fun i => ty T D s z a i * (z' s - z s) ^ i) (sv (ssT (D · / D u) z a) (z' u - z u)) := fun {z} h a m => by
    obtain ⟨R, r1, r2⟩ := exists_between ln
    obtain ⟨b1, b2⟩ := rep s sB.1 (fun d _ => fs d) z h R r2 ((pow_pos l0 n).trans r1).le
    have e : ∀ z', IsPointOverUnramifiedTower T v W z' → ‖z' u - z u‖ ≤ ‖ϖ‖ ^ n → sv (ssT (D · / D u) z s - C (z s)) (z' u - z u) = z' s - z s := fun z' k l => by
      rw [seriesValue_sub l (overconvergent_of_bound b1 r1) (overconvergent_C _), mp_C, ← b2 z' k (l.trans_lt r1)]
    obtain ⟨R', r3, M, b3⟩ := boundedBeyondRadius_sub (pow_pos l0 n).le (overconvergent_of_bound b1 r1) (overconvergent_C (z s))
    have := bounded_series_comp_hasSum (bs h.1 a m) (mp_max b3 (norm_pow ϖ n ▸ r3) fun t l => by
      rw [norm_pow, ← add_sub_cancel_right t (z u)] at l
      obtain ⟨z', k, o⟩ := ex h (l.trans_lt ln)
      rw [← add_sub_cancel_right t (z u), ← o, e z' k (o ▸ l)]
      exact cl h k (o ▸ l)) j1 (norm_nonneg _) (hasSum_coeff_ssT_chain_rule D hu h.1.2.1 p1 sB.1 s0 m.1)
    rw [norm_pow] at this
    exact ⟨this.1, fun z' k l => by simpa only [ct, e z' k l.le] using this.2 _ l⟩
  have two : ∀ {z c}, IsPointOverUnramifiedTower T v W z → ‖c - z u‖ < ‖ϖ‖ ^ n → ∃ z', IsPointOverUnramifiedTower T v W z' ∧ LiesOnSameLocalSheet T D W s P.toSubgroup z z' ∧ z' u = c := fun {z c} h l => by
    obtain ⟨z₁, k, rfl⟩ := ex h (l.trans ln)
    obtain ⟨z₂, nb, e⟩ := (sh z h.1).2 _ ((cl h k l.le).trans_lt j1)
    rw [add_sub_cancel] at e
    obtain ⟨d, o, w⟩ := (((pt ⟨H ⊔ P.toSubgroup, Subgroup.isOpen_mono le_sup_right P.isOpen⟩).2.2.2 z₁ k.1).2.2 z₂ nb.2.1).2 fun a m m' => by
      have f := (section12_lemma19 T _ _).1 m'
      have mB : a ∈ B := ⟨m, (section12_lemma19 T _ _).2 fun d o => f d (Subgroup.mem_sup_right o)⟩
      rw [(rep a m (fun d o => f d (Subgroup.mem_sup_left o)) z h _ ln (by positivity)).2 z₁ k l]
      exact (e ▸ nb.2.2 a m mB.2).unique ((gb h a mB).2 z₁ k l)
    obtain ⟨i, i1, q, q1, rfl⟩ := (Subgroup.mul_normal H P.toSubgroup).le o
    have k' := ((c1 z₁ k.1).2 k i).2 i1.1
    exact ⟨_, k', nc nb k'.1 fun a m => by rw [w a m.1, map_mul, RingAut.mul_apply, fB a m q q1]; rfl, congrArg z₁ (fu i i1.2)⟩
  have lr : ∀ {z z'}, IsPointOverUnramifiedTower T v W z → IsPointOverUnramifiedTower T v W z' → ‖z' u - z u‖ ≤ ‖ϖ‖ ^ (n + 2) → ‖z' s - z s‖ ≤ ‖(p : ℂ_[p])‖ ^ j := fun h k l => cl h k (l.trans ((lt _).trans (lt _)).le)
  refine ⟨fun z z' => IsPointOverUnramifiedTower T v W z ∧ IsPointOverUnramifiedTower T v W z' ∧ ‖z' u - z u‖ ≤ ‖ϖ‖ ^ (n + 2) ∧ LiesOnSameLocalSheet T D W s P.toSubgroup z z', fun z h => ?_⟩
  rw [el]
  refine ⟨fun z' k e => ⟨h, k, by simp [e u uk.2.2.1], nc (rf h.1) k.1 fun a m => (e a m.1).symm⟩, fun c l => ?_, fun d o => ⟨fun r => (p4 z h.1).2.1 d fun a m m' => z0 r.2.2.2 (congrArg z (fs d)) a ⟨m, m'⟩, fun w => ?_⟩,
    fun a m o => ?_, fun z' ⟨_, k, l, nb⟩ => ⟨k, ⟨k, h, (norm_sub_rev _ _).trans_le l, ?_⟩, fun z'' ⟨_, k', l', nb'⟩ => ⟨h, k', ?_, tr nb nb' ((lr h k l).trans_lt j1) ((lr k k' l').trans_lt j1)⟩, l, fun d o => ?_, fun σ zg kd y y' ky₁ ky₂ mv mv' => ?_⟩⟩
  · obtain ⟨z', k, nb, e⟩ := two h (l.trans_lt ((lt _).trans (lt _)))
    exact ⟨z', ⟨h, k, e ▸ l, nb⟩, e⟩
  · have k := ((c1 z h.1).2 h d).2 o.1
    exact ⟨h, k, by simp [fu d o.2], nc (rf h.1) k.1 fun a m => congrArg z (fB a m d w)⟩
  · have r1 := (pow_pos l0 (n + 1)).le
    have gm : ∀ a ∈ A, (∀ d ∈ H, T.af d a = a) → a ∈ A ∧ MpB (‖ϖ‖ ^ (n + 1)) (ssT (D · / D u) z a) ∧ ∀ z', IsPointOverUnramifiedTower T v W z' → LiesOnSameLocalSheet T D W s P.toSubgroup z z' → ‖z' u - z u‖ ≤ ‖ϖ‖ ^ (n + 1) →
        z' a = sv (ssT (D · / D u) z a) (z' u - z u) := fun a m o => have := rep a m o z h _ ln (by positivity); ⟨m, overconvergent_of_bound this.1 (lt n), fun z' k _ l => this.2 z' k (l.trans_lt (lt n))⟩
    let S : Subsemiring T.KK :=
      { carrier := {a | a ∈ A ∧ MpB (‖ϖ‖ ^ (n + 1)) (ssT (D · / D u) z a) ∧ ∀ z', IsPointOverUnramifiedTower T v W z' → LiesOnSameLocalSheet T D W s P.toSubgroup z z' → ‖z' u - z u‖ ≤ ‖ϖ‖ ^ (n + 1) → z' a = sv (ssT (D · / D u) z a) (z' u - z u)}
        one_mem' := gm 1 (one_mem _) fun _ _ => map_one _
        zero_mem' := gm 0 (zero_mem _) fun _ _ => map_zero _
        mul_mem' := fun a b => ⟨mul_mem a.1 b.1, taylorSeries_mul₃ D hu h.1.2.1 a.1 b.1 ▸ ⟨boundedBeyondRadius_mul r1 a.2.1 b.2.1, fun z' k nb l => by rw [seriesValue_mul₂ l a.2.1 b.2.1, ← a.2.2 z' k nb l, ← b.2.2 z' k nb l, (k.1.2.1 _ a.1 _ b.1).2]⟩⟩
        add_mem' := fun a b => ⟨add_mem a.1 b.1, taylorSeries_add₂ D hu h.1.2.1 a.1 b.1 ▸ ⟨boundedBeyondRadius_add r1 a.2.1 b.2.1, fun z' k nb l => by rw [seriesValue_add l a.2.1 b.2.1, ← a.2.2 z' k nb l, ← b.2.2 z' k nb l, (k.1.2.1 _ a.1 _ b.1).1]⟩⟩ }
    have : P.toSubgroup.FiniteIndex := @Subgroup.finiteIndex_of_finite_quotient _ _ _ (Subgroup.quotient_finite_of_isOpen _ P.isOpen)
    obtain ⟨-, ⟨R, r2, M, b⟩, g⟩ := mem_of_fixed_inf_of_free_action_via_galois T.af H P.toSubgroup A B S hA (fun a m => ⟨m.1, ⟨m.1, overconvergent_of_bound (gb h a m).1 (lt n), fun z' k nb l => (nb.2.2 a m.1 m.2).unique ((gb h a m).2 z' k (l.trans_lt (lt n)))⟩, hB a m, fB a m⟩)
      gm (sp B (fun _ => Iff.rfl) hB) a ⟨m, o⟩
    refine ⟨fun i => coeff i (ssT (D · / D u) z a), ?_, fun i => ?_, fun z' ⟨_, k, l, nb⟩ => g z' k nb (l.trans (lt _).le) ▸ (mp_summable b (l.trans_lt ((lt _).trans r2))).hasSum⟩
    · simp [ssT, th, mul_div_assoc, (h.1.2.1 _ uk.2.2.1 _ (hu a m)).2, mul_comm]
    rw [show -(((n + 2 : ℕ) : ℝ) / p ^ (κ + j) - 1 / p ^ (κ + j)) * i = -(((n + 1) * i : ℕ) / p ^ (κ + j)) by push_cast; ring, el, pow_mul, ← norm_pow]
    refine mp_max b (norm_pow ϖ _ ▸ r2) (fun t l => ?_) i
    rw [norm_pow, ← add_sub_cancel_right t (z u)] at l
    obtain ⟨z', k, nb, e⟩ := two h (l.trans_lt (lt n))
    rw [← add_sub_cancel_right t (z u), ← e, ← g z' k nb (e ▸ l)]
    exact (p4 _ k.1).1 a m
  · have l' := (lr h k l).trans_lt j1
    obtain ⟨y, nb', e⟩ := (sh z' k.1).2 (z s - z' s) ((norm_sub_rev _ _).trans_lt l')
    rw [add_sub_cancel] at e
    exact nc nb' h.1 fun a m => (z0 (tr nb nb' l' (by rwa [e, norm_sub_rev])) e a m).symm
  · simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le l' l)
  · have a1 := ((c1 z h.1).2 h d).2 o
    have a2 := ((c1 z' k.1).2 k d).2 o
    refine ⟨a1, a2, (ny a1 a2).1 ?_, a1.1, a2.1, fun a m m' => ?_⟩
    · simp only [Function.comp_apply, du]
      rw [(h.1.2.1 _ (rc _) _ ym).2, (k.1.2.1 _ (rc _) _ ym).2, k.1.1, ← h.1.1, ← mul_sub, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (n1 h (rc _) (le_of_eq ?_))).trans ((ny h k).2 l)
      have := iv d y₀
      rwa [du, map_mul, mul_eq_right₀ (v.ne_zero km.1)] at this
    · simpa only [ty, Function.comp_apply, it d s (fs d), fs] using nb.2.2 _ (hB a ⟨m, m'⟩ d).1 (hB a ⟨m, m'⟩ d).2
  obtain ⟨γ, g1, g2⟩ := id mv
  obtain ⟨e, nb'⟩ := (((eq N W s γ σ zg co g1).2 W s z co kd.1 h.1).2 y mv ky₁.1.1).2.2 z' y' k.1 mv'
  replace nb' := nb' ρ (sh z h.1).1 ((lr h k l).trans_lt j1) nb
  obtain ⟨γ', g1', g2'⟩ := mv'
  obtain rfl : γ = γ' := AlgEquiv.ext fun c => (algebraMap _ T.KK).injective ((g1 c).symm.trans (g1' c))
  refine ⟨ky₁, ky₂, (ny ky₁ ky₂).1 ?_, nb'⟩
  have u0 : σ y₀ ≠ 0 := (map_ne_zero _).2 km.1
  have m1 : σ y₀ ∈ A := kd.1.le ⟨_, ym, rfl⟩
  have m2 : y₀ * σ y₀⁻¹ ∈ B := ⟨A.mul_mem ym (kd.1.le ⟨_, yi, rfl⟩), (section12_lemma19 T _ _).2 fun d _ => by
    have := (map_ne_zero (algebraMap _ T.KK)).2 ((hz (κ + j)).1.ne_zero (pow_ne_zero _ pp.ne_zero))
    rw [map_mul, ← RingAut.mul_apply _ σ, ← (zg.2.1 d).eq, RingAut.mul_apply, map_inv₀ (T.af d), du]
    simp only [map_inv₀, map_mul, map_pow, (ky _).2 N σ zg]
    field_simp⟩
  have v1 := (zg.2.2 y₀).trans_le vy
  have v2 : v (y₀ * σ y₀⁻¹) = 1 := by rw [map_mul, zg.2.2, ← map_mul, mul_inv_cancel₀ km.1, map_one]
  have e' : y₀ = σ y₀ * (y₀ * σ y₀⁻¹) := by rw [map_inv₀]; field_simp
  generalize y₀ * σ y₀⁻¹ = w at m2 v2 e'
  have b1 : ‖y' w - y w‖ ≤ ‖(p : ℂ_[p])‖ ^ 2 := by
    have b : ‖y' s - y s‖ / ρ ≤ ‖(p : ℂ_[p])‖ ^ 2 := (div_le_iff₀ r0).2 ((e.trans_le (lr h k l)).trans hj.le)
    simpa [ty] using norm_sub_le_of_hasSum_tail (nb'.2.2 w m2.1 m2.2) fun i => (sh_term r0 ((sh y ky₁.1).1 w m2.1 m2.2 _)).trans (by
      rw [v2, one_mul]; exact (pow_le_of_le_one (by positivity) (b.trans (pow_le_one₀ q0.le q1.le)) i.succ_ne_zero).trans b)
  have b2 : ‖y' (σ y₀) - y (σ y₀)‖ ≤ ‖ϱ (κ + j)‖ * ‖ϖ‖ ^ (n + 2) := by
    rw [g2 _ ym, g2' _ ym]
    exact ((congrArg norm (map_sub (galoisExtendCompletion γ) _ _).symm).trans (galoisExtendCompletion_norm γ _)).trans_le ((ny h k).2 l)
  rw [e', (ky₁.1.2.1 _ m1 _ m2.1).2, (ky₂.1.2.1 _ m1 _ m2.1).2, show ∀ a b c d : ℂ_[p], a * b - c * d = (a - c) * b + c * (b - d) from fun _ _ _ _ => by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
  · exact (mul_le_of_le_one_right (norm_nonneg _) (n1 ky₂ m2.1 v2.le)).trans b2
  · exact (mul_le_of_le_one_left (norm_nonneg _) (n1 ky₁ m1 v1)).trans (b1.trans ((sq _).trans_le (mul_le_mul w2 (hϖ ▸ pow_le_pow_of_le_one l0.le l1.le (hb'.trans (Nat.lt_pow_self pp.one_lt).le)) q0.le w3.le)))
end ProPGrothendieck.CurveTowers.T.L
