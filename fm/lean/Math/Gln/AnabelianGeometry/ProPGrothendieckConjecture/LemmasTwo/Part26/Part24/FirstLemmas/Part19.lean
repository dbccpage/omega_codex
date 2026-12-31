import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFour.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {ζ : Qb p} {N : Subfield X.T.KK} {θ : RingAut X.T.KK} {c : MulAut X.P} {H : Subgroup X.P} {E : H → ℤ_[p]} {ξ y w : X.T.KK}
theorem af_mul_apply (d s : X.P) (a : X.T.KK) : X.T.af (d * s) a = X.T.af d (X.T.af s a) := by rw [map_mul]; rfl
theorem valuation_map_eq_of_isTameInertialActing (h : IsTameInertialActing X ζ N θ c) (a) : X.v (θ a) = X.v a := by
  obtain ⟨q0, q1⟩ := T1.H.val_prime_pos_and_lt_one (Gs_v_x X).1
  have S := abv_apply_le_of_maps_unit_ball X.v θ (map_natCast θ p) q0 q1 fun a o => by simpa using (X.gd.1 (θ a - a) a).trans (max_le (h.2.2 a o).le o)
  refine le_antisymm (S a) ?_
  by_cases a0 : a = 0
  · simp [a0]
  have := S a⁻¹
  rw [map_inv₀, map_inv₀, map_inv₀] at this
  exact (inv_le_inv₀ (X.v.pos ((map_ne_zero _).2 a0)) (X.v.pos a0)).1 this
theorem map_towerAction_of_isTameInertialActing (h : IsTameInertialActing X ζ N θ c) (d a) : θ (X.T.af d a) = X.T.af (c d) (θ a) := let ⟨_, _, _, k⟩ := h.1; congrArg (· a) (k.2.2.1 d)
theorem mul_inv_mem_inertia_of_isTameInertialActing (h : IsTameInertialActing X ζ N θ c) {d} (m : d ∈ X.DecompositionSet₂ X.v) : c d * d⁻¹ ∈ X.TowerInertiaSet X.v := fun a o => by
  obtain ⟨b, e⟩ := θ.surjective (X.T.af d⁻¹ a)
  have k : X.v b ≤ 1 := by rwa [← valuation_map_eq_of_isTameInertialActing h, e, X.towerDecompositionSubgroup.inv_mem m]
  rw [af_mul_apply, ← e, ← map_towerAction_of_isTameInertialActing h, ← X.af_apply_af_inv d a, ← e, ← sub_add_sub_cancel _ (X.T.af d b), ← map_sub]
  exact (X.gd.1 _ _).trans_lt (max_lt (h.2.2 _ ((m b).trans_le k)) (by rw [m, X.v.map_sub]; exact h.2.2 _ k))
theorem Ti_map_mul_inv_mem_of_tame (tg : InertiaProPTameLayersGood) (h : IsTameInertialActing X ζ N θ c) {V : OpenNormalSubgroup X.P} (o : ¬ p ∣ V.toSubgroup.index) (y) : c y * y⁻¹ ∈ V.toSubgroup := by
  have := V.isNormal'
  obtain ⟨_, _, _, -, k, -⟩ := h.1
  obtain ⟨d, m, a, b⟩ := (tg p X).2 ⟨V.toOpenSubgroup ⊓ V.toOpenSubgroup.comap c.toMonoidHom k, Subgroup.normal_inf_normal V.toSubgroup (V.toSubgroup.comap c.toMonoidHom)⟩ (fun q => by
    change p ∣ (V.toSubgroup ⊓ V.toSubgroup.comap c.toMonoidHom).index at q
    rw [← Subgroup.relIndex_mul_index inf_le_right, Subgroup.inf_relIndex_right, Subgroup.index_comap_of_surjective _ c.surjective] at q
    exact o ((hp.out.dvd_mul.1 q).elim (·.trans (Subgroup.relIndex_dvd_index_of_normal _ _)) id)) |>.2 y
  simpa [mul_assoc] using mul_mem (mul_mem (show c (y * d⁻¹) ∈ V.toSubgroup from b) (mem_tame_subgroup_of_mem_inertia o (mul_inv_mem_inertia_of_isTameInertialActing h m))) (inv_mem (show y * d⁻¹ ∈ V.toSubgroup from a))
theorem Ti_map_mem_iff_of_tame_le (tg : InertiaProPTameLayersGood) (h : IsTameInertialActing X ζ N θ c) {V : OpenNormalSubgroup X.P} (o : ¬ p ∣ V.toSubgroup.index) (l : V.toSubgroup ≤ H) (d) : c d ∈ H ↔ d ∈ H := by
  rw [← mul_mem_cancel_left (y := d) (l (Ti_map_mul_inv_mem_of_tame tg h o d)), inv_mul_cancel_right]
theorem pow_prime_mem_fixedField_of_eigenvector (z : IsPrimitiveRoot ζ p) (h : ∀ d : H, X.T.af d y = ζ ^ (E d).appr 1 • y) : y ^ p ∈ fx (Qb p) X.T.af H := (tower_mem_fixedField_iff X.T _ _).2 fun d m => by
  rw [map_pow, h ⟨d, m⟩, smul_pow, ← pow_mul, mul_comm, pow_mul, z.pow_eq_one, one_pow, one_smul]
theorem prime_mul_logDeriv_eq_logDeriv_pow (y0 : y ≠ 0) : p * X.D y / y = X.D (y ^ p) / y ^ p := by rw [g2_dp _ y0, mul_div_assoc]
theorem exists_unit_root_eq_prime_mul_logDeriv (h : IsFormOfClassModP X ζ H E ξ) : ∃ y ≠ 0, X.v y = 1 ∧ (∀ d : H, X.T.af d y = ζ ^ (E d).appr 1 • y) ∧ ξ = p * X.D y / y := by
  obtain ⟨y, y0, a, rfl⟩ := h
  obtain ⟨b, b0, e⟩ := T1.H.hasValueOfConstant_tower X (Gs_v_x X) y y0
  refine ⟨b⁻¹ • y, smul_ne_zero (inv_ne_zero b0) y0, by rw [Algebra.smul_def, map_mul, X.gd.2.1, e, ← norm_mul, inv_mul_cancel₀ b0, norm_one], fun d => by rw [fieldAction_smul, a, smul_comm], ?_⟩
  rw [X.D.map_smul, Algebra.smul_def, Algebra.smul_def, mul_left_comm, mul_div_mul_left _ _ ((map_ne_zero _).2 (inv_ne_zero b0))]
variable (sm : IsSmoothWithCoordinate X.v X.D (fx (Qb p) X.T.af H) X.x)
include sm
theorem valuation_derivation_le_of_mem_fixedField (m : y ∈ fx (Qb p) X.T.af H) : X.v (X.D y) ≤ X.v y := by simpa [X.gd.2.2.1] using (sm.2.2.2.2 y m).2
theorem valuation_prime_mul_logDeriv_lt_one (y0 : y ≠ 0) (m : y ∈ fx (Qb p) X.T.af H) : X.v (p * X.D y / y) < 1 := (kummerBound_le sm m y0 _).trans_lt (by simpa [X.gd.2.2.1] using (T1.H.val_prime_pos_and_lt_one (Gs_v_x X).1).2)
theorem valuation_logDeriv_sub_lt_one_of_same_character (y0 : y ≠ 0) (w0 : w ≠ 0) {χ : H → Qb p} (a : ∀ d : H, X.T.af d y = χ d • y) (b : ∀ d : H, X.T.af d w = χ d • w) : X.v (p * X.D w / w - p * X.D y / y) < 1 := by
  have := valuation_prime_mul_logDeriv_lt_one sm (div_ne_zero w0 y0) ((tower_mem_fixedField_iff X.T _ _).2 fun d m => by
    rw [map_div₀, div_eq_div_iff ((map_ne_zero _).2 y0) y0, a ⟨d, m⟩, b ⟨d, m⟩, smul_mul_assoc, mul_smul_comm])
  have e := derivation_mul_div_mul_eq_add X.D (div_ne_zero w0 y0) y0
  rw [div_mul_cancel₀ _ y0] at e
  rwa [mul_div_assoc, e, mul_add, mul_div_assoc, add_sub_cancel_right, ← mul_div_assoc]
theorem valuation_logDeriv_sub_lt_one_of_close (a : y ∈ fx (Qb p) X.T.af H) (b : w ∈ fx (Qb p) X.T.af H) (k : X.v y = 1) (l : X.v (w - y) < 1) : X.v (X.D w / w - X.D y / y) < 1 := by
  have j := g2_one X.gd.1 l k
  have y0 := X.v.ne_zero_iff.1 (k.trans_ne one_ne_zero)
  have w0 := X.v.ne_zero_iff.1 (j.trans_ne one_ne_zero)
  rw [show X.D w / w - X.D y / y = (y * X.D (w - y) - X.D y * (w - y)) / (w * y) by rw [map_sub]; field_simp; ring, map_div₀, map_mul, j, k, mul_one, div_one]
  exact abv_sub_lt_one_of_lt_one X.gd.1 (abv_mul_lt_one_of_le_one_of_lt_one k.le ((valuation_derivation_le_of_mem_fixedField sm (sub_mem b a)).trans_lt l)) (abv_mul_lt_one_of_le_one_of_lt_one ((valuation_derivation_le_of_mem_fixedField sm a).trans k.le) l)
theorem value_logDeriv_lt_one_of_inertia_fixed (o : IsOpen (H : Set X.P)) (k : X.v y = 1) (m : y ^ p ∈ fx (Qb p) X.T.af H) {χ : H → Qb p} (a : ∀ d : H, X.T.af d y = χ d • y) (h : ∀ d ∈ X.TowerInertiaSet X.v, X.T.af d y = y) : X.v (p * X.D y / y) < 1 := by
  have y0 := X.v.ne_zero_iff.1 (k.trans_ne one_ne_zero)
  by_contra! l
  refine (valuation_prime_mul_logDeriv_lt_one sm y0 ((tower_mem_fixedField_iff X.T _ _).2 fun d q => by_contra fun n => ?_)).not_ge l
  have z : IsPrimitiveRoot (χ ⟨d, q⟩) p := by
    have e := (tower_mem_fixedField_iff X.T _ _).1 m d q
    rw [map_pow, a ⟨d, q⟩, smul_pow, Algebra.smul_def, mul_eq_right₀ (pow_ne_zero _ y0), map_eq_one_iff _ (algebraMap (Qb p) X.T.KK).injective] at e
    have := IsPrimitiveRoot.orderOf (χ ⟨d, q⟩)
    rwa [orderOf_eq_prime e fun u => n (by rw [a ⟨d, q⟩, u, one_smul])] at this
  obtain ⟨-, -, -, g, t, -⟩ := Z.towerLayersStatement_holds p X ⟨H, o⟩ (fx (Qb p) X.T.af H) rfl
  have m1 := sub_mem m (one_mem _)
  have k1 : X.v (y ^ p) = 1 := by rw [map_pow, k, one_pow]
  obtain ⟨-, s1, s2⟩ := (s0_holds p _ X.v X.D _ X.odd X.gd.1 X.gd.2.1 _ sm).2 _ m1
  rw [prime_mul_logDeriv_eq_logDeriv_pow y0, map_div₀, k1, div_one] at l
  have st := (st_of s0_holds p _ X.v X.D _ X.odd X.gd.1 X.gd.2.1 _ 1 (y ^ p - 1) y (y - 1) (AlgEquiv.ofRingEquiv (f := X.T.af d) fun u => (tower_mem_fixedField_iff X.T _ _).1 u.2 d q) _ _
    ⟨z, by simpa using (norm_sub_one_pos_and_lt_one z).2, norm_one.le, s2 ((s1 ((T1.H.val_sub_le_max (Gs_v_x X).1 _ _).trans (by simp [k]))).2 (by
      rw [map_sub, X.D.map_one_eq_zero, sub_zero, X.gd.2.2.1, map_one]; exact le_antisymm ((valuation_derivation_le_of_mem_fixedField sm m).trans k1.le) l)), by simp, by simp, a ⟨d, q⟩⟩ rfl rfl).2.2.2
  obtain ⟨e, e1, -, e2⟩ := T.L.section12_lemma10 (T1.H.pullbackTower₂ X (.id _) continuous_id Function.injective_id) X.v X.gd.1 (H ⊓ (MulAction.stabilizer _ y).comap X.T.af) (o.inter (X.T.lin.2 y)) d fun b u r => by
    have : b ∈ (fx (Qb p) X.T.af H)⟮y⟯ := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (fx (Qb p) X.T.af H)⟮y⟯]
      intro σ
      obtain ⟨f, f1, f2⟩ := t σ.1
      exact (f2 b).trans ((tower_mem_fixedField_iff X.T _ _).1 u f ⟨f1, (f2 y).symm.trans (σ.2 ⟨y, mem_adjoin_simple_self _ y⟩)⟩)
    have := (st b this).2.1
    rw [norm_one, mul_one] at this
    exact this.trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (norm_sub_one_pos_and_lt_one z).2 r)
  exact n (by rw [← mul_inv_cancel_left e d, af_mul_apply, show X.T.af (e⁻¹ * d) y = y from e2, h e e1])
omit sm
theorem formsModP_of (km : Z.TowerLayersStatement) (ly : LayerLevelsStatement) (tl : LayersOverTameLayer) (tg : InertiaProPTameLayersGood) (_ : ClassesAndPairing) (n1 : CurvesPositiveChar.N1) : FormsModP := by
  intro p hp X ζ V z n k _ ρ rc H le E hE
  have o := Subgroup.isOpen_mono le V.isOpen
  obtain ⟨iV, tl⟩ := tl p X ζ V z n
  obtain ⟨gd, -⟩ := tl H le
  have sm := gd.1
  have z1 : IsPrimitiveRoot ζ (p ^ 1) := by rwa [pow_one]
  obtain ⟨cE, aE⟩ := mem_homClassModule_iff.1 hE
  refine ⟨?_, fun ξ l => ?_⟩
  · obtain ⟨U, u, j⟩ := g2_op (e := MonoidHom.mk' (fun d => ofAdd (E d)) fun a b => congrArg ofAdd (aE a b)) cE 1
    obtain ⟨y, y0, a⟩ := exists_ne_zero_resolvent_act_eq_smul X.T ⟨H, o⟩ ((g2c z1.1).comp (MonoidHom.mk' (fun d => ofAdd (E d)) fun a b => congrArg ofAdd (aE a b))) (Subgroup.isOpen_mono (fun d b => (g2_c1 z1 _).2 ((j d).1 b)) u)
    exact ⟨_, y, y0, a, rfl⟩
  obtain ⟨y, y0, y1, a, rfl⟩ := exists_unit_root_eq_prime_mul_logDeriv l
  have m := pow_prime_mem_fixedField_of_eigenvector z a
  have k1 : X.v (y ^ p) = 1 := by rw [map_pow, y1, one_pow]
  have m1 : p * X.D y / y ∈ fx (Qb p) X.T.af H := prime_mul_logDeriv_eq_logDeriv_pow y0 ▸ div_mem (sm.2.2.2.2 _ m).1 m
  have v1 : X.v (p * X.D y / y) ≤ 1 := by rw [prime_mul_logDeriv_eq_logDeriv_pow y0, map_div₀, k1, div_one, ← k1]; exact valuation_derivation_le_of_mem_fixedField sm m
  refine ⟨m1, v1, fun h => value_logDeriv_lt_one_of_inertia_fixed sm o y1 m a fun d q => ?_, ?_, fun g E' q e => ⟨X.T.af g y, (map_ne_zero _).2 y0, fun d => ?_, ?_⟩, fun N θ c E' ξ' t e => ⟨Ti_map_mem_iff_of_tame_le tg t n le, fun l' => ?_⟩, fun Y d r K re kn => ?_⟩
  · rw [a ⟨d, le (iV q)⟩, (g2_c1 z1 _).2 (by rw [pow_one]; exact h _ q), one_smul]
  · rintro E' _ _ ⟨w, w0, b, rfl⟩ ⟨u, u0, c, rfl⟩
    have := valuation_logDeriv_sub_lt_one_of_same_character sm (mul_ne_zero w0 u0) y0 (fun d => by
      rw [map_mul, b, c, smul_mul_smul_comm]
      exact congrArg (· • _) (((g2c z1.1).map_mul (ofAdd (E' d)) (ofAdd (E d - E' d))).symm.trans (congrArg (fun t => g2c z1.1 (ofAdd t)) (add_sub_cancel _ _)))) a
    rwa [mul_div_assoc _ _ (w * u), derivation_mul_div_mul_eq_add _ w0 u0, mul_add, ← sub_sub, ← mul_div_assoc, ← mul_div_assoc] at this
  · have j : g⁻¹ * d * g ∈ H := (Subgroup.mem_normalizer_iff''.1 q d).1 d.2
    rw [e d ⟨_, j⟩ rfl, ← fieldAction_smul, ← a, ← af_mul_apply, ← af_mul_apply]
    simp [mul_assoc]
  · rw [map_div₀, map_mul, map_natCast, T1.H.derivation_action_comm₂]
  · obtain ⟨w, w0, w1, b, rfl⟩ := exists_unit_root_eq_prime_mul_logDeriv l'
    have b' : ∀ d : H, X.T.af d (θ w) = ζ ^ (E d).appr 1 • θ w := fun d => by
      obtain ⟨f, j⟩ := c.surjective d
      have i := (Ti_map_mem_iff_of_tame_le tg t n le f).1 (j ▸ d.2)
      rw [← j, ← map_towerAction_of_isTameInertialActing t, b ⟨f, i⟩, e ⟨f, i⟩ d j.symm, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, map_pow, t.2.1]
    have t0 := (map_ne_zero θ).2 w0
    have k2 : X.v (w ^ p) = 1 := by rw [map_pow, w1, one_pow]
    rw [← sub_add_sub_cancel _ (p * X.D (θ w) / θ w)]
    refine g2_ad X.gd.1 (valuation_logDeriv_sub_lt_one_of_same_character sm t0 y0 b' a) ?_
    rw [prime_mul_logDeriv_eq_logDeriv_pow t0, prime_mul_logDeriv_eq_logDeriv_pow w0]
    exact valuation_logDeriv_sub_lt_one_of_close sm (pow_prime_mem_fixedField_of_eigenvector z b) (pow_prime_mem_fixedField_of_eigenvector z b') k2 (map_pow θ w p ▸ t.2.2 _ k2.le)
  · obtain ⟨-, -, gn, ga, -⟩ := km p X ⟨H, o⟩ _ rfl
    have := ((CurvesPositiveChar.rc_holds p).2 k ρ rc).1
    have f0 := pow_ne_zero p y0
    refine ⟨(((CurvesPositiveChar.reductionPointsAndForms_holds p _ X.v X.D _ X.odd X.gd.1 X.gd.2.1 _ _ gn ga X.gd.2.2.1 gd k ρ Y d r K rc re kn).2.2 _ m1).1 ?_).2, r (y ^ p), ?_⟩
    · rw [prime_mul_logDeriv_eq_logDeriv_pow y0]
      exact (n1 p _ X.v X.D _ X.odd X.gd.1 X.gd.2.1 _ _ gn ga X.gd.2.2.1 gd _ ζ (((ly p X ⟨H, o⟩ p _ hp.out.ne_zero rfl).2.2.2.1 _).2 ⟨f0, m, y, rfl⟩) z).1
    · obtain ⟨-, r1, r2, r3⟩ := re.1 _ m _ m1 k1.le v1
      rw [eq_div_iff (mt r2.1 k1.not_lt), mul_comm (r _), ← r1, r3, prime_mul_logDeriv_eq_logDeriv_pow y0, mul_div_cancel₀ _ f0]
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
