import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
  (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖)
theorem logDeriv_pow_prime_eq {y : T.KK} (y0 : y ≠ 0) : D (y ^ p) / y ^ p = p * D y / y := by
  rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, ← pow_sub_one_mul hp.out.ne_zero y, mul_left_comm, mul_div_mul_left _ _ (pow_ne_zero _ y0)]
include vc in
theorem a5_p : v p < 1 := by
  rw [← map_natCast (algebraMap (Qb p) _), vc, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']
  exact Padic.norm_p_lt_one
include na vc
theorem fixed_by_inertia_or_reducesToRegularForm (s0 : S0) (nd : F.KummerNormalForm) (a1 : A1) (hF : T.IsFreeOnPlacesWithGenus Y.g) (hx : x ∈ fx (Qb p) T.af ⊤) (hD : D x = 1) (O : OpenSubgroup Y.Q) (oy : IsTowerFrame T v D x O) {y : T.KK} (y0 : y ≠ 0)
    (m : y ^ p ∈ fx (Qb p) T.af O) : (∀ d ∈ O, d ∈ AuxiliaryGroupSubset T v → T.af d y = y) ∨
      ¬ v (p * D y / y) < 1 ∧ ∃ g ∈ fx (Qb p) T.af O, g ≠ 0 ∧ ReducesToRegularForm v D (fx _ T.af O) (p * D (y / g) / (y / g)) := by
  have p0 := hp.out.ne_zero
  have : NeZero p := ⟨p0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  have sm := oy.1.1
  obtain ⟨g, hg, G, hG, η, e1, vG, hη⟩ := nd p T.KK v D _ Y.odd na vc x ζ sm hζ (y ^ p) m (pow_ne_zero _ y0)
  have g0 : g ≠ 0 := fun h => pow_ne_zero p y0 (by rw [e1, h, zero_pow p0, zero_mul])
  have e2 : (y / g) ^ p = 1 + η ^ p • G := by rw [div_pow, e1, mul_div_cancel_left₀ _ (pow_ne_zero _ g0)]
  have w0 := div_ne_zero y0 g0
  rcases hη with rfl | ⟨h1, h2, h3⟩
  · refine .inl fun d o i => ?_
    have dg := (tower_mem_fixedField_iff T _ _).1 hg d o
    have := a5_et na (hζ.map_of_injective (algebraMap (Qb p) T.KK).injective) (by rw [← map_one (algebraMap (Qb p) T.KK), ← map_sub, vc]; exact (norm_sub_one_pos_and_lt_one hζ).2) vG
      (e2.trans (by simp [Algebra.smul_def])) (T.af d).toRingHom (T.lin.1 d ζ) ((tower_mem_fixedField_iff T _ _).1 (by rw [div_pow]; exact div_mem m (pow_mem hg p)) d o) i
    change T.af d _ = _ at this
    rwa [map_div₀, dg, div_left_inj' g0] at this
  have r := (a1 p Y T v D x hF na vc hx hD O oy.1 ζ η G _ hζ hG vG e2).1 h1 h2 h3
  have vD : v (D G) = 1 := by rw [(((s0 p T.KK v D _ Y.odd na vc x sm).2 G hG).2.1 vG).1 h3, hD, map_one]
  have vη : v (η ^ p • G) ≤ ‖η‖ ^ p := by
    rw [abv_smul_eq_norm_mul vc, norm_pow]
    exact mul_le_of_le_one_right (by positivity) vG
  have η1 : ‖η‖ = 1 := h2.eq_of_not_lt fun h => (oy.2 G hG vG ⟨(sm.2.2.2.2 G hG).1, fun W s pt un => by
    have := W.mul_mem _ _ (r.2 W s pt un) (W.add_mem _ _ W.one_mem (pt.2.1 _ (vη.trans_lt (pow_lt_one₀ (norm_nonneg _) h p0))))
    rwa [← e2, div_right_comm, div_mul_cancel₀ _ (pow_ne_zero _ w0)] at this⟩).ne vD
  have e3 : p * D (y / g) / (y / g) = algebraMap _ _ (η ^ p) * (D G / (y / g) ^ p) := by
    rw [← logDeriv_pow_prime_eq w0, ← mul_div_assoc, ← Algebra.smul_def, ← D.map_smul]
    nth_rewrite 1 [e2]
    simp
  refine .inr ⟨fun h => ?_, g, hg, g0, e3 ▸ ⟨mul_mem (IntermediateField.algebraMap_mem _ _) r.1, fun W s pt un => ?_⟩⟩
  · have k := abv_sub_lt_of_lt_of_lt na h ((kummerBound_le sm hg g0 p).trans_lt (by rw [hD, mul_one]; exact a5_p vc))
    have e4 : p * D y / y - p * D g / g = p * D (y / g) / (y / g) := by
      rw [D.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
    rw [e4, e3, map_mul, vc, norm_pow, η1, one_pow, one_mul, map_div₀, vD, div_lt_one (v.pos (pow_ne_zero _ w0)), e2] at k
    exact k.not_ge (abv_add_le_of_le_of_le na (map_one v).le (by simpa [η1] using vη))
  · rw [mul_div_assoc]
    exact W.mul_mem _ _ (pt.2.2.1 _ (by simp [η1])) (r.2 W s pt un)
theorem a5_st (s0 : S0) (nd : F.KummerNormalForm) (st : ST) {V : Subgroup Y.Q} {d : Y.Q} (hV : IsOpen (V : Set Y.Q)) (h : d ∉ V) (hn : d ∈ Subgroup.normalizer (V : Set Y.Q)) (hd : d ^ p ∈ V)
    (hs : IsSmoothWithCoordinate v D (fx _ T.af (Subgroup.zpowers d ⊔ V)) x) : (∃ ζ G y, IsPrimitiveRoot ζ p ∧ G ∈ fx (Qb p) T.af (Subgroup.zpowers d ⊔ V) ∧ v G ≤ 1 ∧ y ^ p = 1 + (ζ - 1 : Qb p) ^ p • G ∧
      (fx (Qb p) T.af (Subgroup.zpowers d ⊔ V))⟮y⟯.restrictScalars (Qb p) = fx _ T.af V) ∨ ∀ a ∈ fx (Qb p) T.af V, a ≠ 0 → v (T.af d a - a) < v a := by
  obtain ⟨ζ, hζ, y, hy, y0, e⟩ := kummer_exists_primitiveRoot_eigenvector_af T hV hn hd h
  have hL : ∀ z, z ∈ fx _ T.af (Subgroup.zpowers d ⊔ V) ↔ T.af d z = z ∧ z ∈ fx _ T.af V := fun z => by
    rw [tower_mem_fixedField_iff T, tower_mem_fixedField_iff T]
    refine ⟨fun h => ⟨h d (Subgroup.mem_sup_left (Subgroup.mem_zpowers d)), fun c hc => h c (Subgroup.mem_sup_right hc)⟩, fun h c hc => ?_⟩
    exact (sup_le (Subgroup.zpowers_le.2 h.1) h.2 : _ ≤ (MulAction.stabilizer (RingAut T.KK) z).comap T.af) hc
  obtain ⟨g, hg, G, hG, η, e1, vG, hη⟩ := nd p T.KK v D _ Y.odd na vc x ζ hs hζ (y ^ p)
    ((hL _).2 ⟨by rw [map_pow, e, _root_.smul_pow, hζ.pow_eq_one, one_smul], pow_mem hy p⟩) (pow_ne_zero _ y0)
  have g0 : g ≠ 0 := fun h => pow_ne_zero p y0 (by rw [e1, h, zero_pow hp.out.ne_zero, zero_mul])
  have e2 : (y / g) ^ p = 1 + η ^ p • G := by rw [div_pow, e1, mul_div_cancel_left₀ _ (pow_ne_zero _ g0)]
  have e3 : T.af d (y / g) = ζ • (y / g) := by rw [map_div₀, e, ((hL g).1 hg).1, smul_div_assoc]
  have e4 := adjoin_eigenvector_eq_fixedField T hV hn hd hζ (div_mem hy ((hL g).1 hg).2) (div_ne_zero y0 g0) e3
  let σ : T.KK ≃ₐ[fx _ T.af (Subgroup.zpowers d ⊔ V)] T.KK := AlgEquiv.ofRingEquiv (f := T.af d) fun m => ((hL _).1 m.2).1
  rcases hη with rfl | ⟨h1, h2, h3⟩
  · exact .inl ⟨ζ, G, _, hζ, hG, vG, e2, e4⟩
  · have η0 : 0 < ‖η‖ := (norm_nonneg _).trans_lt h1
    obtain ⟨-, -, -, a2⟩ := st p T.KK v D _ Y.odd na vc ζ η G (y / g) (η⁻¹ • (y / g - 1)) σ _ _
      ⟨hζ, h1, h2, ((s0 p T.KK v D _ Y.odd na vc x hs).2 G hG).2.2 h3, e2, by rw [smul_inv_smul₀ (norm_pos_iff.1 η0), add_sub_cancel], e3⟩ e4.symm rfl
    exact .inr fun a ha a0 => lt_of_mul_lt_mul_right (a := ‖η‖) ((a2 a ha).2.1.trans_lt (by rw [mul_comm (v a)]; exact mul_lt_mul_of_pos_right h1 (v.pos a0))) η0.le
theorem exists_mem_abv_act_mul_eq {V : Subgroup Y.Q} (hV : IsOpen (V : Set Y.Q)) {d : Y.Q} (h : ∀ a ∈ fx (Qb p) T.af V, v (T.af d a) = v a) : ∃ c ∈ V, ∀ a, v (T.af (d * c) a) = v a := by
  have := tower_isGalois_fixedField_top T
  obtain ⟨R, r1, -⟩ := exists_valuationSubring_of_isNonarchimedean v na
  obtain ⟨τ, t1, t2⟩ := SenTheoryCharts.exists_fixing_smul_valuationSubring_eq (extendScalars (tower_fixedField_top_le T V)) R (R.comap (T.af d).toRingHom) fun a ha => by
    rw [ValuationSubring.mem_comap, r1, r1]
    exact (congrArg (· ≤ 1) (h a ha)).to_iff.symm
  obtain ⟨c, hc, e⟩ := ((towerGaloisCorrespondence_holds _ _ T).2.1 V hV).2.2 τ.toRingEquiv t1
  have k : ∀ a, v (T.af (d * c) a) ≤ 1 ↔ v a ≤ 1 := fun a => by
    rw [← r1, ← r1, ← ValuationSubring.smul_mem_pointwise_smul_iff (g := τ) (x := a), t2, map_mul, ← e]
    rfl
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  refine ⟨c, hc, a5_iso (T.af (d * c)).toRingHom (c := p) (Nat.cast_ne_zero.2 hp.out.ne_zero) (a5_p vc) (map_natCast _ p) fun a => ?_⟩
  by_cases a0 : a = 0
  · simp [a0]
  have := (k a⁻¹).not
  rwa [map_inv₀, map_inv₀, map_inv₀, not_le, not_le, one_lt_inv₀ (v.pos a0), one_lt_inv₀ (v.pos ((map_ne_zero _).2 a0))] at this
omit na vc in
theorem a5_ind (R : Subgroup Y.Q → Prop) (S : Set Y.Q) (top : R ⊤) (h : ∀ (V : Subgroup Y.Q) d, IsOpen (V : Set Y.Q) → S ⊆ V → d ∉ V → d ∈ Subgroup.normalizer (V : Set Y.Q) → d ^ p ∈ V →
    R (Subgroup.zpowers d ⊔ V) → R V) (V : Subgroup Y.Q) (hV : IsOpen (V : Set Y.Q)) (s : S ⊆ V) : R V := by
  induction hn : V.index using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    rcases (le_top (a := V)).eq_or_lt with rfl | hl
    · exact top
    obtain ⟨d, -, dV, dn, dp⟩ := exists_mem_normalizer_pow_mem_of_lt₂ Y ⊤ V hV hl
    have : Finite (Y.Q ⧸ V) := Subgroup.quotient_finite_of_isOpen _ hV
    have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have l : V < Subgroup.zpowers d ⊔ V := right_lt_sup.2 fun h => dV (h (Subgroup.mem_zpowers d))
    exact h V d hV s dV dn dp (ih _ (hn ▸ Subgroup.index_strictAnti l) _ (Subgroup.isOpen_mono l.le hV) (s.trans l.le) rfl)
end
theorem a5_of (s0 : S0) (nd : F.KummerNormalForm) (st : ST) (a1 : A1) (a3 : A3) (a4 : A4) (d1 : D1) (d3 : D3) (li : LogarithmicFormsLemma) : A5 := by
  intro p hp Y T v D x hF na vc hx hD oy
  have p0 := hp.out.ne_zero
  have : NeZero p := ⟨p0⟩
  have iso : ∀ d a, v (T.af d a) = v a := fun d a => by
    let Z : Subgroup Y.Q :=
      { carrier := {d | ∀ a, v (T.af d a) = v a}
        mul_mem' := fun {s t} h k a => by rw [map_mul, RingAut.mul_apply, h, k]
        one_mem' := fun a => by rw [map_one]; rfl
        inv_mem' := fun {s} h a => by rw [← h, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl }
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (T.lin.2 a) (by simp)
    have t := a5_ind (· = ⊤) Z rfl (fun V d hV s dV dn dp e => absurd ?_ dV) (Z ⊔ N.toSubgroup) (Subgroup.isOpen_mono le_sup_right N.isOpen) (le_sup_left (a := Z))
    · obtain ⟨z, hz, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (t.ge (Subgroup.mem_top d))
      rw [map_mul, RingAut.mul_apply, hz, hN hn]
    have k := a5_st na vc s0 nd st hV dV dn dp (e ▸ oy.1.1)
    rw [e] at k
    obtain ⟨c, hc, u⟩ := exists_mem_abv_act_mul_eq na vc hV (d := d) fun a ha => k.elim (fun ⟨ζ, G, y, k1, k2, k3, k4, k5⟩ =>
      a3 p Y T v D x hF na vc hx hD ⊤ oy.1 ζ _ G y k1 k2 k3 k4 rfl d trivial a (k5.ge ha)) fun k => by
        by_cases a0 : a = 0
        · simp [a0]
        exact abv_eq_of_abv_sub_lt₂ na (k a ha a0)
    simpa using V.mul_mem (s u) (V.inv_mem hc)
  refine ⟨iso, fun O hO => ?_⟩
  have oO : IsTowerFrame T v D x O := a5_ind (IsTowerFrame T v D x) (AuxiliaryGroupSubset T v) oy (fun V d hV s dV dn dp e => by
    rcases a5_st na vc s0 nd st hV dV dn dp e.1.1 with ⟨ζ, G, y, k1, k2, k3, k4, k5⟩ | k
    · exact (a4 p Y T v D x hF na vc hx hD ⟨_, Subgroup.isOpen_mono le_sup_right hV⟩ e.1 ζ _ G y k1 k2 k3 k4 rfl _ k5.symm).imp_right fun f => f e.2
    · obtain ⟨c, c1, c2⟩ := exists_inertial_inv_mul_mem T v na V hV d fun a ha va => by
        by_cases a0 : a = 0
        · simp [a0]
        exact (k a ha a0).trans_le va
      exact absurd (by simpa using V.mul_mem (s c1) c2) dV) O O.isOpen hO
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  let χ := (AddChar.zmodChar p hζ.pow_eq_one).toMonoidHom
  have χ1 : ∀ a, χ a = 1 → a = 1 := fun a => ((AddChar.zmodChar_primitive_of_primitive_root p hζ).zmod_char_eq_one_iff p a.toAdd).1
  have χp : ∀ a, χ a ^ p = 1 := fun a => by rw [← map_pow, show a ^ p = 1 from toAdd.injective (by simp), map_one]
  have di : ∀ (l : O.toSubgroup → Multiplicative (ZMod p)) y, y ≠ 0 → (∀ d : O.toSubgroup, T.af d y = χ (l d) • y) → y ^ p ∈ fx (Qb p) T.af O ∧ ((∀ d : O.toSubgroup, d.1 ∈ AuxiliaryGroupSubset T v → l d = 1) ∨ _) := fun l y y0 k => by
    have m : y ^ p ∈ fx (Qb p) T.af O := (tower_mem_fixedField_iff T _ _).2 fun d o => by rw [map_pow, k ⟨d, o⟩, _root_.smul_pow, χp, one_smul]
    exact ⟨m, (fixed_by_inertia_or_reducesToRegularForm na vc s0 nd a1 hF hx hD O oO y0 m).imp_left fun f d i => χ1 _ (smul_left_injective _ y0 (((k d).symm.trans (f d d.2 i)).trans (one_smul _ y).symm))⟩
  refine (a5_cnt Y O O.isOpen (·.1 ∈ AuxiliaryGroupSubset T v) rfl (d3 p Y T v D x hF na vc hx hD O oO.1 iso)
    (fun n => ∃ y : Fin n → T.KK, (∀ i, y i ^ p ∈ fx (Qb p) T.af O ∧ ReducesToRegularForm v D (fx _ T.af O) (p * D (y i) / y i)) ∧ IsIndependentModMaximalIdeal (p := p) v fun i => p * D (y i) / y i) ?_
    fun ⟨y, y1, y2⟩ => (d1 p Y T v D x hF na vc hx hD O oO.1 _ rfl).1 _ (fun i => (y1 i).2) y2).elim fun ⟨y, y1, y2⟩ c => ⟨oO, ⟨y, fun i => (y1 i).1, y2⟩, c⟩
  intro n l cl ind
  have ex : ∀ i, ∃ y, y ≠ 0 ∧ (∀ d : O.toSubgroup, T.af d y = χ (l i d) • y) ∧ ReducesToRegularForm v D (fx _ T.af O) (p * D y / y) := fun i => by
    obtain ⟨y, y0, k⟩ := exists_ne_zero_resolvent_act_eq_smul T O (χ.comp (l i)) ((((IsLocallyConstant.iff_continuous _).2 (cl i)).comp χ).isOpen_fiber 1)
    obtain ⟨-, g, hg, g0, r⟩ := (di (l i) y y0 k).2.resolve_left fun f => by
      have := ind (Pi.single i 1) (fun d hd => Finset.prod_eq_one fun j _ => by
        by_cases e : j = i
        · rw [e, f d hd, one_zpow]
        · simp [e]) i
      rw [Pi.single_eq_same, Int.natCast_dvd_ofNat, Nat.dvd_one] at this
      exact hp.out.ne_one this
    exact ⟨_, div_ne_zero y0 g0, fun d => by rw [map_div₀, k, (tower_mem_fixedField_iff T _ _).1 hg d d.2, smul_div_assoc]; rfl, r⟩
  choose y y0 k r using ex
  have m := fun i => (di (l i) _ (y0 i) (k i)).1
  refine ⟨y, fun i => ⟨m i, r i⟩, ?_⟩
  have := li p T.KK v D _ Y.odd na vc x n (fun i => y i ^ p) oO.1.1 hD m fun c hc => ind c ((di (fun d => ∏ i, l i d ^ c i) (∏ i, y i ^ c i)
    (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (y0 i)) fun d => by
      simp only [map_prod, map_zpow₀, map_zpow, k, Algebra.smul_def, mul_zpow, Finset.prod_mul_distrib]).2.resolve_right fun f => f.1 (by
      rw [mul_div_assoc, a5_log D _ y c y0, Finset.mul_sum]
      simpa only [logDeriv_pow_prime_eq (y0 _), mul_div_assoc, mul_left_comm] using hc))
  simpa only [logDeriv_pow_prime_eq (y0 _)] using this
end ProPGrothendieck.CurveTowers.G
