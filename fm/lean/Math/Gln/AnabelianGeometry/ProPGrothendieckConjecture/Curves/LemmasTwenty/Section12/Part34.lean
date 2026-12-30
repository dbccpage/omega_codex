import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part38
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.SurfaceActionLimitTower.A
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.O (mxE regularAtPlacesSubring mxE_aeval valueAtPlace_prod valuation_algebraMap_eq_one_of_ne_zero valuation_eq_one_of_value_ne_zero₇ valueAtPlace_sub norm_coeff_quotient_mul_pow_le exists_ringHom_taylor_series logDeriv_mul_eq_add_of_ne_zero derivation_zpow_div derivation_pow_div logDeriv_finset_prod_eq_sum abvBallAddSubgroup)
variable {p : ℕ} [Fact p.Prime] {Y : ProPGrothendieck.CurveTowers.T.L.Su p} (T : LocalGaloisTower (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ)
structure mxH (O : Subgroup Y.Q) (P : ValuationSubring T.KK → Prop) (t : T.KK) : Prop where
  na : IsNonarchimedean v
  vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖
  vi : ∀ d a, v (T.af d a) = v a
  pl : ∀ {V}, P V → IsPlaceTrivialOnConstants (Qb p) V
  res : ∀ {V a}, P V → a ∈ V → ∃ c : Qb p, mxE V a c
  tM : ∀ d, T.af d t = t
  t1 : ∀ c : Qb p, ‖c‖ < 1 → v (t - algebraMap _ _ c) = 1
  t2 : ∀ {V}, P V → ∃ c : Qb p, ‖c‖ < 1 ∧ mxE V t c
  cj : ∀ {V V'} {c : Qb p}, P V → P V' → mxE V t c → mxE V' t c → ∃ d, ∀ z, T.af d z ∈ V ↔ z ∈ V'
  mv : ∀ {V}, P V → ∀ d, ∃ V', P V' ∧ ∀ z, T.af d z ∈ V ↔ z ∈ V'
  ur : ∀ {V} {c : Qb p}, P V → mxE V t c → ∀ w, V.valuation w < 1 → V.valuation w ≤ V.valuation (t - algebraMap _ _ c)
  dv : ∀ {V y} {c : Qb p}, P V → mxE V t c → y ≠ 0 → ∃ n : ℤ, V.valuation y = V.valuation (t - algebraMap _ _ c) ^ n
  fn : ∀ {y}, y ≠ 0 → {c : Qb p | ∃ V, P V ∧ mxE V t c ∧ V.valuation y ≠ 1}.Finite
  sp : ∀ {V d}, P V → d ∉ O → ∃ b ∈ regularAtPlacesSubring P, b ∈ fx (Qb p) T.af O ∧ ¬ V.valuation (T.af d b - b) < 1
  bd : ∀ {V a} {c : Qb p}, P V → a ∈ regularAtPlacesSubring P → mxE V a c → ‖c‖ ≤ v a
  ne : ∃ V, P V
theorem exists_valuation_eq_sub_algebraMap_zpow {F : Type} [Field F] [Algebra (Qb p) F] {t y : F} (al : Algebra.IsAlgebraic (Qb p)⟮t⟯ F) (y0 : y ≠ 0) : ∃ S : Set (Qb p), S.Finite ∧ ∀ (V : ValuationSubring F) (c : Qb p), IsPlaceTrivialOnConstants (Qb p) V → mxE V t c → t - algebraMap _ _ c ≠ 0 →
    (∀ w, V.valuation w < 1 → V.valuation w ≤ V.valuation (t - algebraMap _ _ c)) → ∃ n : ℤ, V.valuation y = V.valuation (t - algebraMap _ _ c) ^ n ∧ (c ∉ S → n = 0) := by
  have al : Algebra.IsAlgebraic (Algebra.adjoin (Qb p) {t}) F := isAlgebraic_adjoin_iff_top.1 al
  have k : ∀ y : F, ∃ f : Polynomial (Qb p), f ≠ 0 ∧ ∀ (V : ValuationSubring F) (c : Qb p), IsPlaceTrivialOnConstants (Qb p) V → mxE V t c → V.valuation ((t - algebraMap _ _ c) ^ f.rootMultiplicity c * y) ≤ 1 := fun y => by
    obtain ⟨⟨b, m⟩, b0, i⟩ := (al.1 y).exists_integral_multiple
    obtain ⟨f, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval (Qb p) t).le m
    have f0 : f ≠ 0 := by rintro rfl; exact b0 (Subtype.ext (map_zero _))
    refine ⟨f, f0, fun V c pl e => ?_⟩
    have j : V.valuation (Polynomial.aeval t f * y) ≤ 1 := (V.valuation_le_one_iff _).2 (mem_valuationSubring_of_isIntegral₆ i V fun r => ((Algebra.adjoin_singleton_eq_range_aeval (Qb p) t).le r.2).elim fun q o => show r.1 ∈ V from (show Polynomial.aeval t q = r.1 from o) ▸ place_aeval_mem pl (mem_place_of_valuation_sub_lt_one₃ pl e) q)
    rw [← f.pow_mul_divByMonic_rootMultiplicity_eq c, map_mul (Polynomial.aeval t), mul_right_comm, map_mul V.valuation, valuation_eq_one_of_value_ne_zero₇ pl (mxE_aeval pl e _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero c f0), mul_one] at j
    simpa only [map_pow (Polynomial.aeval t), map_sub, Polynomial.aeval_X, Polynomial.aeval_C] using j
  obtain ⟨f, f0, hf⟩ := k y
  obtain ⟨g, g0, hg⟩ := k y⁻¹
  refine ⟨_, (Polynomial.finite_setOf_isRoot f0).union (Polynomial.finite_setOf_isRoot g0), fun V c pl e t0 u => ?_⟩
  replace hf := hf V c pl e
  replace hg := hg V c pl e
  have q0 := zero_lt_iff.2 ((map_ne_zero V.valuation).2 t0)
  rw [map_mul, map_inv₀, mul_inv_le_iff₀ (zero_lt_iff.2 ((map_ne_zero V.valuation).2 y0)), one_mul, map_pow] at hg
  have r : ∀ (N : ℕ) w, V.valuation w ≤ 1 → V.valuation (t - algebraMap _ _ c) ^ N ≤ V.valuation w → ∃ n ≤ N, V.valuation w = V.valuation (t - algebraMap _ _ c) ^ n := fun N => by
    induction N with
    | zero => exact fun w a b => ⟨0, le_rfl, le_antisymm (by simpa using a) b⟩
    | succ N i =>
      refine fun w a b => a.eq_or_lt.elim (fun o => ⟨0, by omega, by simpa using o⟩) fun o => ?_
      obtain ⟨n, n1, n2⟩ := i (w / (t - algebraMap _ _ c)) (by rw [map_div₀]; exact div_le_one_of_le₀ (u w o) zero_le) (by rwa [map_div₀, le_div_iff₀ q0, ← pow_succ])
      exact ⟨n + 1, by omega, by rw [pow_succ, ← n2, map_div₀, div_mul_cancel₀ _ q0.ne']⟩
  obtain ⟨n, n1, n2⟩ := r (f.rootMultiplicity c + g.rootMultiplicity c) _ hf (by rw [map_mul, map_pow, pow_add]; gcongr)
  refine ⟨n - f.rootMultiplicity c, by rw [zpow_sub₀ q0.ne', zpow_natCast, zpow_natCast, ← n2, map_mul, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ q0.ne')], fun o => ?_⟩
  have := Polynomial.rootMultiplicity_eq_zero (not_or.1 o).1
  have := Polynomial.rootMultiplicity_eq_zero (not_or.1 o).2
  omega
theorem derivation_ne_zero_of_unbranched (pt : ProPGrothendieck.CurveTowers.T.L.LocalDiscPointsLemma) : ProPGrothendieck.CurveTowers.T.L.AW fun p _ _ T v D _ O => ∀ W s, IsUnbranchedDiscParameter₂ T v D W s → D s ≠ 0 ∧ ∃ t, mxH T v O (PlaceLiesInLocalDisc p W) t := by
  intro p _ Y T v D x ζ O na vc gd dx vi hin z W t co
  obtain ⟨-, -, p3, p4⟩ := pt p Y T v D x ζ O na vc gd dx vi hin z W t co
  obtain ⟨-, un, -, -, -, ms, φ, -, -, h2, h3⟩ := id co.1
  obtain ⟨vt, ht⟩ := abv_eq_one_and_transcendental ⟨co.1, vc⟩
  have al := tower_isAlgebraic_adjoin_transcendental T ht
  have ur : ∀ {V} {c : Qb p}, PlaceLiesInLocalDisc p W V → mxE V t c → ∀ w, V.valuation w < 1 → V.valuation w ≤ V.valuation (t - algebraMap _ _ c) := fun {V c} sz e =>
    valuation_le_parameter_of_trivial_stabilizer T sz.1 (fun d => co.2 V d sz) e (h3 V c sz e).1.2.2
  have aV : ∀ {V a}, PlaceLiesInLocalDisc p W V → a ∈ W.A → a ∈ V := fun sz m => (sz.2 _ m).elim fun _ e => mem_place_of_valuation_sub_lt_one₃ sz.1 e.1
  have t1 : ∀ c : Qb p, ‖c‖ < 1 → v (t - algebraMap _ _ c) = 1 := fun c l => (abv_eq_of_abv_sub_lt₂ na (by simpa [vt, vc] using l)).trans vt
  have t2 : ∀ {V}, PlaceLiesInLocalDisc p W V → ∃ c : Qb p, ‖c‖ < 1 ∧ mxE V t c := fun sz => (sz.2 _ ms).imp fun _ e => ⟨e.2 un.2.1, e.1⟩
  have t0 : ∀ {V} {c : Qb p}, PlaceLiesInLocalDisc p W V → mxE V t c → t - algebraMap _ _ c ≠ 0 := fun sz e => by
    obtain ⟨d, l, e'⟩ := t2 sz
    rw [place_residue_unique sz.1 e e', ← v.ne_zero_iff, t1 d l]; exact one_ne_zero
  have dv : ∀ {V y} {c : Qb p}, PlaceLiesInLocalDisc p W V → mxE V t c → y ≠ 0 → ∃ n : ℤ, V.valuation y = V.valuation (t - algebraMap _ _ c) ^ n := fun sz e y0 =>
    (exists_valuation_eq_sub_algebraMap_zpow al y0).elim fun _ h => (h.2 _ _ sz.1 e (t0 sz e) (ur sz e)).imp fun _ h => h.1
  have pn : ∀ {V}, PlaceLiesInLocalDisc p W V → IsLocalDiscPoint T W fun a => SurfaceActionLimitTower.A.vl (algebraMap _ ℂ_[p]) a V := fun {V} sz => ⟨fun c => placeValue_algebraMap₄ _ sz.1 c,
    fun a m b n => ⟨placeValue_add₃ _ t sz.1 ((p3 a).1 m V sz) ((p3 b).1 n V sz), placeValue_mul₅ _ t sz.1 ((p3 a).1 m V sz) ((p3 b).1 n V sz)⟩, fun a m l => by
      obtain ⟨c, e, k⟩ := sz.2 a m
      exact ((congrArg _ (placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e)).trans (PadicComplex.norm_extends p c)).trans_lt (k l)⟩
  have mv : ∀ {V}, PlaceLiesInLocalDisc p W V → ∀ d, ∃ V', PlaceLiesInLocalDisc p W V' ∧ ∀ z, T.af d z ∈ V ↔ z ∈ V' := fun {V} sz d => by
    refine ⟨V.comap (T.af d : T.KK →+* T.KK), ⟨place_of_ne_top_of_isAlgClosed (fun o => sz.1.1 (top_unique fun a _ => by simpa using o.ge (show (T.af d).symm a ∈ _ from trivial))) fun c => ?_, fun a m => (sz.2 a m).imp fun c e => ⟨?_, e.2⟩⟩, fun _ => .rfl⟩
    · exact show T.af d _ ∈ V from (T.lin.1 d c).symm ▸ place_algebraMap_mem sz.1 c
    · refine (valuation_map_lt_one_iff_of_mem_iff₂ (e := (T.af d : T.KK →+* T.KK)) (V := V) (fun _ => .rfl) _).1 ?_
      rw [RingHom.coe_coe, (section12_lemma24 T _).1 (sub_mem (co.1.mL m) (IntermediateField.algebraMap_mem _ c))]; exact e.1
  refine ⟨co.1.d0 gd.1.1 dx, t, na, vc, vi, fun h => h.1, fun h m => place_exists_residue t h.1 m, (section12_lemma24 T _).1 un.1, t1, t2,
    fun {V V' c} sz sz' e e' => ?_, mv, ur, dv, fun y0 => ?_, fun {V d} sz n => ?_, fun {V a c} sz m e => ?_, (h2 0 (by simp)).imp fun _ h => h.1⟩
  · have u0 := t0 sz e
    have k : ∀ n : ℕ, ∀ b ∈ W.A, V.valuation b = V.valuation (t - algebraMap _ _ c) ^ n → V'.valuation b = V'.valuation (t - algebraMap _ _ c) ^ n := fun n => by
      induction n with
      | zero =>
        intro b m o
        obtain ⟨β, -, b1, b2⟩ := (h3 V c sz e).2 ⟨b, m⟩
        have b3 : mxE V' b β := by
          rw [mxE, ← div_mul_cancel₀ (b - _) u0, map_mul]
          exact (mul_le_of_le_one_left' ((V'.valuation_le_one_iff _).2 (aV sz' b2))).trans_lt e'
        refine ((V'.valuation_le_one_iff _).2 (aV sz' m)).eq_of_not_lt fun l => ?_
        obtain rfl := place_residue_unique sz'.1 (c := 0) (by simpa using l) b3
        simp [o] at b1
      | succ n i =>
        intro b m o
        obtain ⟨β, -, b1, b2⟩ := (h3 V c sz e).2 ⟨b, m⟩
        obtain rfl := place_residue_unique sz.1 (c := 0) (by simpa [o] using pow_lt_one₀ zero_le e n.succ_ne_zero) b1
        rw [map_zero, sub_zero] at b2
        rw [pow_succ, ← i _ b2 (by rw [map_div₀, o, pow_succ, mul_div_cancel_right₀ _ ((map_ne_zero _).2 u0)]), ← map_mul, div_mul_cancel₀ _ u0]
    have k' : ∀ b ∈ W.A, b ≠ 0 → ∃ n : ℕ, V.valuation b = V.valuation (t - algebraMap _ _ c) ^ n ∧ V'.valuation b = V'.valuation (t - algebraMap _ _ c) ^ n := fun b m b0 => by
      obtain ⟨n, h⟩ := dv sz e b0
      lift n to ℕ using (zpow_le_one_iff_right_of_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 u0)) e).1 (h ▸ (V.valuation_le_one_iff _).2 (aV sz m))
      rw [zpow_natCast] at h
      exact ⟨n, h, k n b m h⟩
    refine (section12_lemma4 T ⊤ V' V fun a m => ?_).imp fun _ h => h.2
    obtain rfl | a0 := eq_or_ne a 0
    · simp
    obtain ⟨b, b1, b0, b2⟩ := (co.1.2.2.2.2.1 a m).1
    rw [mul_comm] at b2
    obtain ⟨i, i1, i2⟩ := k' _ b1 b0
    obtain ⟨j, j1, j2⟩ := k' _ b2 (mul_ne_zero b0 a0)
    have q : ∀ U : ValuationSubring T.KK, 0 < U.valuation (t - algebraMap _ _ c) := fun U => zero_lt_iff.2 ((map_ne_zero _).2 u0)
    rw [← mul_div_cancel_left₀ a b0, ← V.valuation_le_one_iff, ← V'.valuation_le_one_iff, map_div₀, map_div₀, i1, i2, j1, j2, div_le_one₀ (pow_pos (q _) _), div_le_one₀ (pow_pos (q _) _),
      pow_le_pow_iff_right_of_lt_one₀ (q _) e, pow_le_pow_iff_right_of_lt_one₀ (q _) e']
  · obtain ⟨S, f, h⟩ := exists_valuation_eq_sub_algebraMap_zpow al y0
    refine f.subset fun c ⟨V, sz, e, n⟩ => by_contra fun o => n ?_
    obtain ⟨k, k1, k2⟩ := h V c sz.1 e (t0 sz e) (ur sz e)
    rw [k1, k2 o, zpow_zero]
  · by_contra! o
    refine n ((p4 _ (pn sz)).2.1 d fun a m m' => ?_)
    obtain ⟨c, e⟩ := place_exists_residue t sz.1 ((p3 a).1 m V sz)
    rw [placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e, placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 (c := c)]
    simpa using V.valuation.map_add_lt (o a ((p3 a).1 m) m') e
  · have := (p4 _ (pn sz)).1 a ((p3 a).2 m)
    rwa [placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e, ← PadicComplex.coe_eq, PadicComplex.norm_extends] at this
end ProPGrothendieck.CurveTowers.T.L
