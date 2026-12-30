import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.SurfaceActionLimitTower.A
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.O (mxE regularAtPlacesSubring mxE_aeval valueAtPlace_prod valuation_algebraMap_eq_one_of_ne_zero valuation_eq_one_of_value_ne_zero₇ valueAtPlace_sub norm_coeff_quotient_mul_pow_le exists_ringHom_taylor_series logDeriv_mul_eq_add_of_ne_zero derivation_zpow_div derivation_pow_div logDeriv_finset_prod_eq_sum abvBallAddSubgroup)
variable {p : ℕ} [Fact p.Prime] {Y : ProPGrothendieck.CurveTowers.A.P.Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ)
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
theorem exists_finset_valuation_eq_zpow_sub_algebraMap {t y : T.KK} (m : t ∈ fx (Qb p) T.af ⊤) (y0 : y ≠ 0) : ∃ S : Set (Qb p), S.Finite ∧ ∀ (V : ValuationSubring T.KK) (c : Qb p), IsPlaceTrivialOnConstants (Qb p) V → mxE V t c → t - algebraMap _ _ c ≠ 0 →
    (∀ w, V.valuation w < 1 → V.valuation w ≤ V.valuation (t - algebraMap _ _ c)) → ∃ n : ℤ, V.valuation y = V.valuation (t - algebraMap _ _ c) ^ n ∧ (c ∉ S → n = 0) := by
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_fixes T.lin.2 y
  have my := (tower_mem_fixedField_iff T N.toSubgroup y).2 hN
  let _ : Algebra (fx (Qb p) T.af ⊤) (fx (Qb p) T.af N.toSubgroup) := (inclusion (tower_fixedField_top_le T _)).toRingHom.toAlgebra
  have : IsScalarTower (Qb p) (fx (Qb p) T.af ⊤) (fx (Qb p) T.af N.toSubgroup) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (fx (Qb p) T.af ⊤) (fx (Qb p) T.af N.toSubgroup) := (tower_finrank_level_eq_index T _ N.isOpen).1
  obtain ⟨_, _, _, _, -⟩ := exists_genus_of_finite_extension (L := fx (Qb p) T.af N.toSubgroup) T.curveCondition.choose_spec
  let t' : fx (Qb p) T.af N.toSubgroup := ⟨t, tower_fixedField_top_le T _ m⟩
  refine ⟨_, (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_finite (k := Qb p) (⟨y, my⟩ : fx (Qb p) T.af N.toSubgroup)).biUnion (t := fun U => {c : Qb p | mxE U.1 t' c}) fun U _ =>
    Set.Subsingleton.finite fun _ a _ b => place_residue_unique (place_of_ne_top_of_isAlgClosed U.2.2 U.2.1) a b, fun V c pl e t0 u => ?_⟩
  obtain ⟨U, hU⟩ := (level_places_extend_and_restrict T _ N.isOpen).2 ⟨V, place_algebraMap_mem pl, pl.1⟩
  have e' : mxE U.1 t' c := (valuation_map_lt_one_iff_of_comap_eq₂ _ hU _).1 e
  have := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_spec U (t := t' - algebraMap _ _ c) (f := ⟨y, my⟩) ⟨fun o => t0 (congrArg Subtype.val o), e', fun w l => (valuation_map_le_iff_of_comap_eq _ hU _ _).1 (u _ ((valuation_map_lt_one_iff_of_comap_eq₂ _ hU _).2 l))⟩ fun o => y0 (congrArg Subtype.val o)
  rw [← map_zpow₀, ← (valuation_comap_isEquiv_of_comap_eq _ hU).eq_iff, Valuation.comap_apply, Valuation.comap_apply, map_zpow₀, map_zpow₀] at this
  exact ⟨_, this, fun o => by_contra fun n => o (Set.mem_biUnion n e')⟩
theorem deriv_parameter_ne_zero_and_exists_coord (ds : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscs) (pt : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscPointsLemma) : ProPGrothendieck.CurveTowers.A.P.AW fun p _ _ T v D x _ O => ∀ W s, IsUnbranchedDiscParameter T v x W s → D s ≠ 0 ∧ ∃ t, mxH T v O (PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W) t := by
  intro p _ Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z W s co
  obtain ⟨-, -, p3, p4⟩ := pt p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z W s co
  obtain ⟨A, t, φ, hA, un, φs, h1, h2, h3⟩ := (ds p Y T v D x auxiliaryFullCondition na vc mx dx ⊤ gd).2 W co.1
  replace hA : ∀ {a}, a ∈ A ↔ a ∈ ModelLocalRing (fx _ T.af ⊤) x W := Set.ext_iff.1 hA _
  have al := k0_alg T mx (k0_tr T (dx ▸ one_ne_zero))
  have ur : ∀ {V} {c : Qb p}, PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V → mxE V t.1 c → ∀ w, V.valuation w < 1 → V.valuation w ≤ V.valuation (t - algebraMap _ _ c) := fun {V c} sz e w l => by
    let P : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (Qb p) T.KK := ⟨V, place_algebraMap_mem sz.1, sz.1.1⟩
    obtain ⟨U, hU⟩ := (level_places_extend_and_restrict T ⊤ isOpen_univ).2 P
    obtain ⟨_, _, _, _, -⟩ := T.curveCondition
    obtain ⟨u, hu⟩ := AbsoluteGrothendieck.ResiduesAndForms.C.Res.exists_isUnif_thm U
    obtain ⟨-, a, b⟩ := k0_unif T P (fun d => co.3 V d sz) U u hU hu
    exact (b w l).trans ((h3 V c sz e).1.2.2 _ u.2 a)
  have aW : ∀ {a}, a ∈ A → v a ≤ 1 := fun m => co.1.1 _ (a0_W co.1 (hA.1 m))
  have aV : ∀ {V a}, PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V → a ∈ A → a ∈ V := fun sz m => (sz.2 _ (hA.1 m)).elim fun _ e => mem_place_of_valuation_sub_lt_one₃ sz.1 e.1
  have vt : v t = 1 := le_antisymm (aW t.2) (by simpa [φs] using (h1 t).2.1.2 ⟨1, rfl⟩)
  have t1 : ∀ c : Qb p, ‖c‖ < 1 → v (t - algebraMap _ _ c) = 1 := fun c l => (abv_eq_of_abv_sub_lt₂ na (by simpa [vt, vc] using l)).trans vt
  have t2 : ∀ {V}, PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V → ∃ c : Qb p, ‖c‖ < 1 ∧ mxE V t.1 c := fun sz => (sz.2 _ (hA.1 t.2)).imp fun _ e => ⟨e.2 un.2.1, e.1⟩
  have t0 : ∀ {V} {c : Qb p}, PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V → mxE V t.1 c → t.1 - algebraMap _ _ c ≠ 0 := fun sz e => by
    obtain ⟨d, l, e'⟩ := t2 sz
    rw [place_residue_unique sz.1 e e', ← v.ne_zero_iff, t1 d l]; exact one_ne_zero
  have dv : ∀ {V y} {c : Qb p}, PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V → mxE V t.1 c → y ≠ 0 → ∃ n : ℤ, V.valuation y = V.valuation (t - algebraMap _ _ c) ^ n := fun sz e y0 =>
    (exists_finset_valuation_eq_zpow_sub_algebraMap T un.1 y0).elim fun _ h => (h.2 _ _ sz.1 e (t0 sz e) (ur sz e)).imp fun _ h => h.1
  have pn : ∀ {V}, PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V → IsOrdinaryDiscPoint T x W fun a => SurfaceActionLimitTower.A.vl (algebraMap _ ℂ_[p]) a V := fun {V} sz => ⟨fun c => placeValue_algebraMap₄ _ sz.1 c,
    fun a m b n => ⟨placeValue_add₃ _ x sz.1 ((p3 a).1 m V sz) ((p3 b).1 n V sz), placeValue_mul₅ _ x sz.1 ((p3 a).1 m V sz) ((p3 b).1 n V sz)⟩, fun a m l => by
      obtain ⟨c, e, k⟩ := sz.2 a m
      exact ((congrArg _ (placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e)).trans (PadicComplex.norm_extends p c)).trans_lt (k l)⟩
  have mv : ∀ {V}, PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V → ∀ d, ∃ V', PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V' ∧ ∀ z, T.af d z ∈ V ↔ z ∈ V' := fun {V} sz d => by
    refine ⟨V.comap (T.af d : T.KK →+* T.KK), ⟨place_of_ne_top_of_isAlgClosed (fun o => sz.1.1 (top_unique fun a _ => by simpa using o.ge (show (T.af d).symm a ∈ _ from trivial))) fun c => ?_, fun a m => (sz.2 a m).imp fun c e => ⟨?_, e.2⟩⟩, fun _ => .rfl⟩
    · exact show T.af d _ ∈ V from (T.lin.1 d c).symm ▸ place_algebraMap_mem sz.1 c
    · refine (valuation_map_lt_one_iff_of_mem_iff₂ (e := (T.af d : T.KK →+* T.KK)) (V := V) (fun _ => .rfl) _).1 ?_
      rw [RingHom.coe_coe, (tower_mem_fixedField_top_iff T _).1 (sub_mem (a0_L m) (IntermediateField.algebraMap_mem _ c))]; exact e.1
  have sm := gd.1.2.2.2.2
  simp only [dx, v.map_one, mul_one] at sm
  have b' : ∀ a ∈ ModelLocalRing (fx _ T.af ⊤) x W, ∃ b ∈ W, b * D t = D a := fun a n => let ⟨a', i, _⟩ := (h1 ⟨a, hA.2 n⟩).2.2.2; ⟨a', a0_W co.1 (hA.1 a'.2), i⟩
  have vx : v x = 1 := le_antisymm gd.1.1.2.1 (by simpa [(Fact.out : p.Prime).ne_zero] using gd.1.1.2.2 0 (zero_mem _))
  have d1 : v (D t) = 1 := le_antisymm ((sm _ un.1).2.trans vt.le) (by
    obtain ⟨y, m, e⟩ : ∃ y ∈ W, y = x ∨ y = x⁻¹ := (W.mem_or_inv_mem x).elim (fun m => ⟨_, m, .inl rfl⟩) fun m => ⟨_, m, .inr rfl⟩
    obtain ⟨b, w, i⟩ := b' y (a0_lr m e ⟨by rcases e with rfl | rfl; exacts [mx, inv_mem mx], isIntegral_algebraMap (A := T.KK) (x := (⟨_, Subring.subset_closure (.inl rfl)⟩ : Subring.closure _))⟩)
    refine le_trans ?_ (st_mul (co.1.1 _ w) le_rfl)
    rw [i]
    rcases e with rfl | rfl <;> simp [D.leibniz_inv, dx, vx])
  refine ⟨fun o => by simpa [o] using a1_par co.1 gd dx co.2.2 un (v.ne_zero_iff.1 (vt ▸ one_ne_zero)) d1 b', t, na, vc, vi, fun h => h.1, fun h m => place_exists_residue x h.1 m, (tower_mem_fixedField_top_iff T _).1 un.1, t1, t2,
    fun {V V' c} sz sz' e e' => ?_, mv, ur, dv, fun y0 => ?_, fun {V d} sz n => ?_, fun {V a c} sz m e => ?_, (h2 0 (by simp)).imp fun _ h => h.1⟩
  · have u0 := t0 sz e
    have k : ∀ n : ℕ, ∀ b ∈ A, V.valuation b = V.valuation (t - algebraMap _ _ c) ^ n → V'.valuation b = V'.valuation (t - algebraMap _ _ c) ^ n := fun n => by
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
    have k' : ∀ b ∈ A, b ≠ 0 → ∃ n : ℕ, V.valuation b = V.valuation (t - algebraMap _ _ c) ^ n ∧ V'.valuation b = V'.valuation (t - algebraMap _ _ c) ^ n := fun b m b0 => by
      obtain ⟨n, h⟩ := dv sz e b0
      lift n to ℕ using (zpow_le_one_iff_right_of_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 u0)) e).1 (h ▸ (V.valuation_le_one_iff _).2 (aV sz m))
      rw [zpow_natCast] at h
      exact ⟨n, h, k n b m h⟩
    refine (exists_conj_valuationSubring_of_eq_on_fixedField T ⊤ V' V fun a m => ?_).imp fun _ h => h.2
    obtain rfl | a0 := eq_or_ne a 0
    · simp
    obtain ⟨b, b1, b0, b2⟩ := a0_fr (W := W) mx m (al.1 a)
    obtain ⟨i, i1, i2⟩ := k' _ (hA.2 b1) b0
    obtain ⟨j, j1, j2⟩ := k' _ (hA.2 b2) (mul_ne_zero b0 a0)
    have q : ∀ U : ValuationSubring T.KK, 0 < U.valuation (t - algebraMap _ _ c) := fun U => zero_lt_iff.2 ((map_ne_zero _).2 u0)
    rw [← mul_div_cancel_left₀ a b0, ← V.valuation_le_one_iff, ← V'.valuation_le_one_iff, map_div₀, map_div₀, i1, i2, j1, j2, div_le_one₀ (pow_pos (q _) _), div_le_one₀ (pow_pos (q _) _),
      pow_le_pow_iff_right_of_lt_one₀ (q _) e, pow_le_pow_iff_right_of_lt_one₀ (q _) e']
  · obtain ⟨S, f, h⟩ := exists_finset_valuation_eq_zpow_sub_algebraMap T un.1 y0
    refine f.subset fun c ⟨V, sz, e, n⟩ => by_contra fun o => n ?_
    obtain ⟨k, k1, k2⟩ := h V c sz.1 e (t0 sz e) (ur sz e)
    rw [k1, k2 o, zpow_zero]
  · by_contra! o
    refine n ((p4 _ (pn sz)).2.1 d fun a m m' => ?_)
    obtain ⟨c, e⟩ := place_exists_residue x sz.1 ((p3 a).1 m V sz)
    rw [placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e, placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 (c := c)]
    simpa using V.valuation.map_add_lt (o a ((p3 a).1 m) m') e
  · have := (p4 _ (pn sz)).1 a ((p3 a).2 m)
    rwa [placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e, ← PadicComplex.coe_eq, PadicComplex.norm_extends] at this
end ProPGrothendieck.CurveTowers.A.P
