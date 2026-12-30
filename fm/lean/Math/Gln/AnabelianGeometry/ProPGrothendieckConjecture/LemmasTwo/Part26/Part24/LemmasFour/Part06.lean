import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFour.Part05
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative Subgroup Topology
open ProPGrothendieck.CurveTowers.T.K (isNearInDegree isNearInDegree_pow_refl m2_of' m2_tr m2_mu isNearInDegree_pow m2_dp)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {v : AbsoluteValue X.T.KK ℝ} {D : Derivation (Qb p) X.T.KK X.T.KK} {ζ : ℕ → Qb p}
variable {O : Subgroup X.P} {s y : X.T.KK} {r c : ℝ}

theorem tw_vp' (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) : 0 < v p ∧ v p ≤ 2⁻¹ := by
  refine ⟨(H.val_prime_pos_and_lt_one ⟨na, vc⟩).1, ?_⟩
  rw [H.val_prime_eq_inv₂ ⟨na, vc⟩]
  exact inv_anti₀ (by norm_num) (by exact_mod_cast hp.out.two_le)
theorem tw_sm' (sm : IsSmoothWithCoordinate v D (fx _ X.T.af O) s) {n : ℕ} (n0 : n ≠ 0) (h : y ^ n ∈ fx (Qb p) X.T.af O) : v (n * D y / y) ≤ v (D s) := by
  have := abv_mul_logDeriv_le_abv_mul_deriv sm h 1
  rwa [one_mul, one_mul, m2_dp D y n0] at this

theorem m2E_logDeriv_norm_step (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (sm : IsSmoothWithCoordinate v D (fx _ X.T.af O) s) (sr : v (D s) ≤ r) (c0 : 2⁻¹ ≤ c) (c1 : c ≤ 1) {θ : Qb p} (t : IsPrimitiveRoot θ p)
    {σ : X.T.KK ≃ₐ[fx (Qb p) X.T.af O] X.T.KK} (e : σ y = θ • y) (y0 : y ≠ 0) (h : y ^ p ∈ fx (Qb p) X.T.af O) {d : X.P} (dI : d ∈ X.TowerInertiaSet v) (dO : d ∈ O) (dy : X.T.af d y = θ • y) {L : IntermediateField (Qb p) X.T.KK}
    (hL : ∀ g ∈ fx (Qb p) X.T.af O, ∀ x, y = g * x → L = (fx (Qb p) X.T.af O)⟮x⟯.restrictScalars (Qb p)) {b : ℝ} (bc : b ≤ c) (mp : ∀ η G y z, IsRadicialStep v D (fx _ X.T.af O) θ η G y z σ → v (D G) ^ 20 * ‖θ - 1‖ ^ 20 ≤ r ^ 20 * p →
      ∀ f ∈ (fx (Qb p) X.T.af O)⟮y⟯, ∀ n, n = ∏ i ∈ Finset.range p, (σ ^ i) f → v (D n / n) ≤ r → v (p * D y / y) ≤ r → v ((p * D f / f) ^ p - (p * D y / y) ^ (p - 1) * (D n / n)) ≤ (b * r) ^ p) :
    ∃ w, IsSmoothWithCoordinate v D L w ∧ v (D w) ≤ r / v p ∧ ∀ f ∈ L, ∀ n, n = ∏ i ∈ Finset.range p, (σ ^ i) f → v (D n / n) ≤ r → isNearInDegree v r c p ((p * D f / f) ^ p) ((p * D y / y) ^ (p - 1) * (D n / n)) := by
  have pp := hp.out
  have r0 := (v.nonneg _).trans sr
  have c2 : 0 ≤ c := le_trans (by norm_num) c0
  obtain ⟨p0, p1⟩ := tw_vp' na vc
  obtain ⟨t0, t1⟩ := norm_sub_one_pos_and_lt_one t
  obtain ⟨g, gL, G, Gm, η, e1, G1, o⟩ := kummerNormalForm_of s0_holds p _ v D _ X.odd na vc s _ sm t _ h (pow_ne_zero _ y0)
  have g0 : g ≠ 0 := fun a => pow_ne_zero p y0 (by rw [e1, a, zero_pow pp.ne_zero, zero_mul])
  obtain ⟨x, rfl⟩ : ∃ x, y = g * x := ⟨y / g, (mul_div_cancel₀ _ g0).symm⟩
  have yr := (tw_sm' sm pp.ne_zero h).trans sr
  rw [mul_pow, mul_right_inj' (pow_ne_zero _ g0)] at e1
  rw [map_mul, (tower_mem_fixedField_iff X.T _ _).1 gL d dO, ← mul_smul_comm, mul_right_inj' g0] at dy
  rw [map_mul, show σ g = g from σ.commutes ⟨g, gL⟩, ← mul_smul_comm, mul_right_inj' g0] at e
  obtain ⟨o1, o2, o3⟩ := o.resolve_left fun a => by
    subst a
    have b : v (x ^ p - 1) ≤ ‖θ - 1‖ ^ p := by rw [e1, add_sub_cancel_left, abv_smul_eq_norm_mul vc, norm_pow]; exact mul_le_of_le_one_right (by positivity) G1
    have x1 : v x = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) pp.ne_zero).1 ((map_pow v x p).symm.trans (g2_one na (b.trans_lt (pow_lt_one₀ t0.le t1 pp.ne_zero)) v.map_one))
    have q := congrArg (Polynomial.eval x) (X_pow_sub_C_eq_prod (t.map_of_injective (algebraMap _ X.T.KK).injective) pp.pos (one_pow p))
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod, mul_one] at q
    rw [q, map_prod] at b
    refine b.not_gt (lt_of_eq_of_lt (by simp) (Finset.prod_lt_prod_of_nonempty₀ (f := fun _ => ‖θ - 1‖) (fun _ _ => t0) (fun i _ => not_le.1 fun l => ?_) (Finset.nonempty_range_iff.2 pp.ne_zero)))
    have := dI ((θ - 1)⁻¹ • (x - algebraMap _ _ θ ^ i)) (by rw [abv_smul_eq_norm_mul vc, norm_inv, inv_mul_le_one₀ t0]; exact l)
    rw [fieldAction_smul, ← smul_sub, map_sub, map_pow, X.T.lin.1, dy, sub_sub_sub_cancel_right, show θ • x - x = (θ - 1) • x by rw [sub_smul, one_smul], inv_smul_smul₀ (norm_pos_iff.1 t0), x1] at this
    exact this.false
  have η0 := t0.trans o1
  have sp : IsRadicialStep v D (fx _ X.T.af O) θ η G x (η⁻¹ • (x - 1)) σ := ⟨t, o1, o2, ((s0_holds p _ v D _ X.odd na vc s sm).2 G Gm).2.2 o3, e1, by simp [norm_pos_iff.1 η0], e⟩
  have Gr : v (D G) ≤ r := ((sm.2.2.2.2 G Gm).2.trans (mul_le_of_le_one_left (v.nonneg _) G1)).trans sr
  obtain ⟨a1, -, a2, -⟩ := st_of s0_holds p _ v D _ X.odd na vc θ η G x _ σ L _ sp (hL g gL x rfl) rfl
  refine ⟨_, a1, (le_div_iff₀' p0).2 (le_trans (mul_le_mul_of_nonneg_right (le_div_self p0.le (pow_pos η0 _) (pow_le_one₀ η0.le o2)) (v.nonneg _)) (a2.ge.trans Gr)), fun f m n hn nr => ?_⟩
  have k : isNearInDegree v r c 1 (p * D x / x) (p * D (g * x) / (g * x)) := m2_of' na r0 c1 (by rwa [pow_one]) (by
    rw [mul_div_assoc, mul_div_assoc, derivation_mul_div_mul_eq_add D g0 (right_ne_zero_of_mul y0), mul_add, sub_add_cancel_right, v.map_neg, pow_one]
    exact (abv_mul_logDeriv_le_abv_mul_deriv sm gL p).trans (by rw [map_mul]; exact mul_le_mul (p1.trans c0) sr (v.nonneg _) c2))
  have k' := m2_mu na r0 (isNearInDegree_pow na r0 c2 k (p - 1)) (isNearInDegree_pow_refl r0 c2 nr 1)
  rw [one_mul, Nat.sub_add_cancel pp.pos, pow_one] at k'
  refine m2_tr na (m2_of' na r0 c1 k'.1 ((mp η G x _ sp (mul_le_mul (pow_le_pow_left₀ (v.nonneg _) Gr _) ((pow_le_one₀ t0.le t1.le).trans (Nat.one_le_cast.2 pp.pos)) (by positivity) (by positivity))
    f ((hL g gL x rfl).le m) n hn nr (by simpa only [pow_one] using k.1)).trans ?_)) k'
  refine ((pp.odd_of_ne_two X.odd).strictMono_pow.monotone (mul_le_mul_of_nonneg_right bc r0)).trans ?_
  show (c * r) ^ p ≤ _
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one c2 c1 pp.ne_zero) (pow_nonneg r0 p)

variable (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m)
include z
theorem tw_grp (U W : OpenSubgroup X.P) (h : y ^ p ∈ fx (Qb p) X.T.af U) (n : y ∉ fx (Qb p) X.T.af U) (st : ∀ a : U.toSubgroup, a.1 ∈ W ↔ X.T.af a y = y) (le : W.toSubgroup ≤ U.toSubgroup) :
    ∃ (θ : Qb p) (u : U.toSubgroup) (σ : X.T.KK ≃ₐ[fx (Qb p) X.T.af U] X.T.KK), IsPrimitiveRoot θ p ∧ σ y = θ • y ∧ X.T.af u y = θ • y ∧
      (∀ g ∈ fx (Qb p) X.T.af U, ∀ x, y = g * x → fx (Qb p) X.T.af W = (fx (Qb p) X.T.af U)⟮x⟯.restrictScalars (Qb p)) ∧ ∀ [(W.toSubgroup.subgroupOf U.toSubgroup).FiniteIndex] l M w,
        Km X.T ζ (MonoidHom.comp l ((inclusion le).codRestrict (W.toSubgroup.subgroupOf U.toSubgroup) fun d => d.2)) M w → Km X.T ζ (MonoidHom.transfer l) M (∏ i ∈ Finset.range p, (σ ^ i) w) := by
  have y0 : y ≠ 0 := fun o => n (o ▸ zero_mem _)
  have ex : ∀ θ : Qb p, IsPrimitiveRoot θ p → ∀ a ∈ U, ∃ i < p, X.T.af a y = θ ^ i • y := fun θ t a o => by
    obtain ⟨i, l, e⟩ := (t.map_of_injective (algebraMap _ X.T.KK).injective).eq_pow_of_pow_eq_one (ξ := X.T.af a y / y) (by
      rw [div_pow, ← map_pow, (tower_mem_fixedField_iff X.T _ _).1 h a o, div_self (pow_ne_zero _ y0)])
    exact ⟨i, l, by rw [Algebra.smul_def, map_pow, e, div_mul_cancel₀ _ y0]⟩
  obtain ⟨d, hd⟩ : ∃ d : U.toSubgroup, X.T.af d y ≠ y := not_forall.1 fun o => n ((tower_mem_fixedField_iff X.T _ _).2 fun d m => o ⟨d, m⟩)
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  obtain ⟨i, l, e⟩ := ex _ z1 d d.2
  have t := z1.pow_of_coprime i (Nat.coprime_of_lt_prime (fun o => hd (by simp [e, o])) l hp.out).symm
  generalize ζ 1 ^ i = θ at e t
  obtain ⟨σ, hσ⟩ : ∃ σ : X.T.KK ≃ₐ[fx (Qb p) X.T.af U] X.T.KK, ∀ a, σ a = X.T.af d a := ⟨AlgEquiv.ofRingEquiv (f := X.T.af d) fun a => (tower_mem_fixedField_iff X.T _ _).1 a.2 _ d.2, fun _ => rfl⟩
  have dn : ∀ n : ℕ, X.T.af (d ^ n :) y = θ ^ n • y ∧ ∀ a, (σ ^ n) a = X.T.af (d ^ n :) a := fun n => by
    induction n with
    | zero => simp
    | succ n o => exact ⟨by rw [pow_succ, coe_mul, map_mul, RingAut.mul_apply, e, fieldAction_smul, o.1, smul_smul, pow_succ'],
        fun a => by rw [pow_succ, pow_succ, coe_mul, map_mul, RingAut.mul_apply, AlgEquiv.mul_apply, o.2, hσ]⟩
  have qe : ∀ a b : U.toSubgroup, (a : U.toSubgroup ⧸ W.toSubgroup.subgroupOf U.toSubgroup) = b ↔ X.T.af b y = X.T.af a y := fun a b => by
    rw [QuotientGroup.eq]
    refine (st (a⁻¹ * b)).trans ?_
    rw [coe_mul, map_mul, coe_inv, map_inv]
    exact (X.T.af a).symm_apply_eq
  have bj : Function.Bijective fun n : Fin p => ((d ^ n.1 : U.toSubgroup) : U.toSubgroup ⧸ W.toSubgroup.subgroupOf U.toSubgroup) :=
    ⟨fun a b o => Fin.ext (t.pow_inj a.2 b.2 (smul_left_injective _ y0 ((dn a).1.symm.trans (((qe _ _).1 o).symm.trans (dn b).1)))),
    QuotientGroup.mk_surjective.forall.2 fun a => (ex θ t a a.2).elim fun i o => ⟨⟨i, o.1⟩, (qe _ _).2 (o.2.trans (dn _).1.symm)⟩⟩
  refine ⟨θ, d, σ, t, (hσ y).trans e, e, fun g gL x o => ?_, fun l M w k => ?_⟩
  · have st' : ∀ a : U.toSubgroup, a.1 ∈ W ↔ X.T.af a x = x := fun a => by
      rw [st, o, map_mul, (tower_mem_fixedField_iff X.T _ _).1 gL a a.2, mul_right_inj' (left_ne_zero_of_mul (o ▸ y0))]
    have hle : fx (Qb p) X.T.af U ≤ fx (Qb p) X.T.af W := fun b m => (tower_mem_fixedField_iff X.T _ b).2 fun c l => (tower_mem_fixedField_iff X.T _ b).1 m c (le l)
    refine le_antisymm (fun b m => ?_) fun b m => (adjoin_simple_le_iff.2 ((tower_mem_fixedField_iff X.T _ x).2 fun c l => (st' ⟨c, le l⟩).1 l) : _ ≤ extendScalars hle) m
    have gal : IsGalois (fx (Qb p) X.T.af U)⟮x⟯ X.T.KK := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.isGalois_of_isOpen_stabiliser X.T.lin.2 fun a o => ⟨algebraMap (fx (Qb p) X.T.af U) _ ⟨a, (tower_mem_fixedField_iff X.T _ _).2 fun b _ => o b⟩, rfl⟩
    obtain ⟨b, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := (fx (Qb p) X.T.af U)⟮x⟯) b).2 fun γ => by
      obtain ⟨a, l, o⟩ := ((towerGaloisCorrespondence_holds _ _ X.T).2.1 _ U.isOpen).2.2 γ.toRingEquiv fun b m => γ.commutes (algebraMap (fx (Qb p) X.T.af U) _ ⟨b, m⟩)
      exact (RingEquiv.congr_fun o _).trans ((tower_mem_fixedField_iff X.T _ b).1 m a ((st' ⟨a, l⟩).2 ((RingEquiv.congr_fun o x).symm.trans (γ.commutes (AdjoinSimple.gen _ x)))))
    exact b.2
  · have tf := act_prod_eq_transfer_mul_prod (X.T.af.comp U.toSubgroup.subtype) _ l ((algebraMap _ X.T.KK).toMonoidHom.comp (g2c (z M).1.1)) (fun a b => X.T.lin.1 _ _) (w := w)
      (fun a => (k.2 ⟨_, a.2⟩).trans (Algebra.smul_def _ _)) _ bj
    rw [Finset.prod_range]
    simp only [(dn _).2]
    exact ⟨Finset.prod_ne_zero_iff.2 fun n _ => (map_ne_zero _).2 k.1, fun a => (tf a).trans (Algebra.smul_def _ _).symm⟩

end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
