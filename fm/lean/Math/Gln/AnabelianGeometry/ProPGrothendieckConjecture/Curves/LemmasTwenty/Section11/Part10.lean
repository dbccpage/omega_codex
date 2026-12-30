import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part04
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Mean

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.K
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative Subgroup Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {F : Type} [Field F] (v : AbsoluteValue F ℝ) (r c : ℝ)
def isNearInDegree (n : ℕ) (a b : F) : Prop := v a ≤ r ^ n ∧ v b ≤ r ^ n ∧ v (a - b) ≤ c * r ^ n
variable {v r c} (na : IsNonarchimedean v) (r0 : 0 ≤ r) (c0 : 0 ≤ c) {n m : ℕ} {a b a' b' : F}
include r0
include c0 in
theorem isNearInDegree_pow_refl (h : v a ≤ r) (n : ℕ) : isNearInDegree v r c n (a ^ n) (a ^ n) :=
  have : v (a ^ n) ≤ r ^ n := by rw [map_pow]; exact pow_le_pow_left₀ (v.nonneg a) h n
  ⟨this, this, by rw [sub_self, map_zero]; positivity⟩
include na
theorem m2_of' (c1 : c ≤ 1) (h : v b ≤ r ^ n) (k : v (a - b) ≤ c * r ^ n) : isNearInDegree v r c n a b :=
  ⟨by simpa using abv_add_le_of_le_of_le na (k.trans (mul_le_of_le_one_left (pow_nonneg r0 n) c1)) h, h, k⟩
omit r0 in
theorem m2_tr (h : isNearInDegree v r c n a b) (k : isNearInDegree v r c n b a') : isNearInDegree v r c n a a' := ⟨h.1, k.2.1, by simpa using abv_add_le_of_le_of_le na h.2.2 k.2.2⟩
theorem m2_mu (h : isNearInDegree v r c n a b) (k : isNearInDegree v r c m a' b') : isNearInDegree v r c (n + m) (a * a') (b * b') := by
  have i := pow_nonneg r0 n
  have j := pow_nonneg r0 m
  rw [isNearInDegree, show a * a' - b * b' = a * (a' - b') + b' * (a - b) by ring, pow_add, map_mul, map_mul]
  refine ⟨mul_le_mul h.1 k.1 (v.nonneg _) i, mul_le_mul h.2.1 k.2.1 (v.nonneg _) i, abv_add_le_of_le_of_le na ?_ ?_⟩ <;> rw [map_mul]
  · exact (mul_le_mul h.1 k.2.2 (v.nonneg _) i).trans_eq (by ring)
  · exact (mul_le_mul k.2.1 h.2.2 (v.nonneg _) j).trans_eq (by ring)
include c0 in
theorem isNearInDegree_pow (h : isNearInDegree v r c n a b) (k : ℕ) : isNearInDegree v r c (n * k) (a ^ k) (b ^ k) := by
  induction k with
  | zero => simpa [isNearInDegree] using c0
  | succ k i => rw [pow_succ, pow_succ, mul_add_one]; exact m2_mu na r0 i h
end
theorem m2_dp {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (x : F) {n : ℕ} (h : n ≠ 0) : D (x ^ n) / x ^ n = n * D x / x := by
  by_cases o : x = 0
  · simp [o, h]
  · rw [g2_dp D o, mul_div_assoc]
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p}
  (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} {m : ℕ} {y s ξ : T.KK} {r c : ℝ}
theorem m2_lin (a : Y.Q) (c : Qb p) (b : T.KK) : T.af a (c • b) = c • T.af a b := by rw [Algebra.smul_def, map_mul, T.lin.1, ← Algebra.smul_def]
theorem absoluteValue_prime_pos_le_half (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) : 0 < v p ∧ v p ≤ 2⁻¹ := by
  rw [s0_nat vc, Padic.norm_p]
  exact ⟨inv_pos.2 (Nat.cast_pos.2 hp.out.pos), inv_anti₀ two_pos (Nat.ofNat_le_cast.2 hp.out.two_le)⟩
theorem absoluteValue_logDeriv_le_of_pow_mem (sm : IsSmoothWithCoordinate v D (fx _ T.af O) s) {n : ℕ} (n0 : n ≠ 0) (h : y ^ n ∈ fx (Qb p) T.af O) : v (n * D y / y) ≤ v (D s) := by
  have := abv_mul_logDeriv_le_abv_mul_deriv sm h 1
  rwa [one_mul, one_mul, m2_dp D y n0] at this
include z
theorem pow_mem_fixedField_of_kummerRoot (h : Km T ζ e m y) : y ^ p ^ m ∈ fx (Qb p) T.af O := (tower_mem_fixedField_iff T _ _).2 fun d o => (g2_kf z (isKummerRoot_pow z h _) ⟨d, o⟩).2 (by simp)
theorem leadApproximation_pow_prime (p0 : 0 < v p) (h : IsLeadApproximation T v D ζ e ξ r) : IsLeadApproximation T v D ζ (e ^ p ^ 1) (p * ξ) (v p * r) := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 h.2
  refine ⟨h.1.pow _, eventually_atTop.2 ⟨M + 1, fun m o y k => ?_⟩⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show m ≠ 0 by omega)
  rw [show (p : T.KK) ^ (m + 1) * D y / y - p * ξ = p * (p ^ m * D y / y - ξ) by ring, map_mul]
  refine mul_lt_mul_of_pos_left (hM m (by omega) y ⟨k.1, fun d => ?_⟩) p0
  rw [k.2, ← (z m).2, ← pow_mul, g2_ap (z _).1.1]
  rw [toAdd_pow_prime_pow_apply, Nat.cast_mul, pow_one, ← mul_sub, pow_succ']
  exact mul_dvd_mul_left _ (g2_as _ m)
theorem m2_grp (U W : OpenSubgroup Y.Q) (h : y ^ p ∈ fx (Qb p) T.af U) (n : y ∉ fx (Qb p) T.af U) (st : ∀ a : U.toSubgroup, a.1 ∈ W ↔ T.af a y = y) (le : W.toSubgroup ≤ U.toSubgroup) :
    ∃ (θ : Qb p) (u : U.toSubgroup) (σ : T.KK ≃ₐ[fx (Qb p) T.af U] T.KK), IsPrimitiveRoot θ p ∧ σ y = θ • y ∧ T.af u y = θ • y ∧
      (∀ g ∈ fx (Qb p) T.af U, ∀ x, y = g * x → fx (Qb p) T.af W = (fx (Qb p) T.af U)⟮x⟯.restrictScalars (Qb p)) ∧ ∀ [(W.toSubgroup.subgroupOf U.toSubgroup).FiniteIndex] l M w,
        Km T ζ (MonoidHom.comp l ((inclusion le).codRestrict (W.toSubgroup.subgroupOf U.toSubgroup) fun d => d.2)) M w → Km T ζ (MonoidHom.transfer l) M (∏ i ∈ Finset.range p, (σ ^ i) w) := by
  have y0 : y ≠ 0 := fun o => n (o ▸ zero_mem _)
  have ex : ∀ θ : Qb p, IsPrimitiveRoot θ p → ∀ a ∈ U, ∃ i < p, T.af a y = θ ^ i • y := fun θ t a o => by
    obtain ⟨i, l, e⟩ := (t.map_of_injective (algebraMap _ T.KK).injective).eq_pow_of_pow_eq_one (ξ := T.af a y / y) (by
      rw [div_pow, ← map_pow, (tower_mem_fixedField_iff T _ _).1 h a o, div_self (pow_ne_zero _ y0)])
    exact ⟨i, l, by rw [Algebra.smul_def, map_pow, e, div_mul_cancel₀ _ y0]⟩
  obtain ⟨d, hd⟩ : ∃ d : U.toSubgroup, T.af d y ≠ y := not_forall.1 fun o => n ((tower_mem_fixedField_iff T _ _).2 fun d m => o ⟨d, m⟩)
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  obtain ⟨i, l, e⟩ := ex _ z1 d d.2
  have t := z1.pow_of_coprime i (Nat.coprime_of_lt_prime (fun o => hd (by simp [e, o])) l hp.out).symm
  generalize ζ 1 ^ i = θ at e t
  obtain ⟨σ, hσ⟩ : ∃ σ : T.KK ≃ₐ[fx (Qb p) T.af U] T.KK, ∀ a, σ a = T.af d a := ⟨AlgEquiv.ofRingEquiv (f := T.af d) fun a => (tower_mem_fixedField_iff T _ _).1 a.2 _ d.2, fun _ => rfl⟩
  have dn : ∀ n : ℕ, T.af (d ^ n :) y = θ ^ n • y ∧ ∀ a, (σ ^ n) a = T.af (d ^ n :) a := fun n => by
    induction n with
    | zero => simp
    | succ n o => exact ⟨by rw [pow_succ, coe_mul, map_mul, RingAut.mul_apply, e, m2_lin, o.1, smul_smul, pow_succ'],
        fun a => by rw [pow_succ, pow_succ, coe_mul, map_mul, RingAut.mul_apply, AlgEquiv.mul_apply, o.2, hσ]⟩
  have qe : ∀ a b : U.toSubgroup, (a : U.toSubgroup ⧸ W.toSubgroup.subgroupOf U.toSubgroup) = b ↔ T.af b y = T.af a y := fun a b => by
    rw [QuotientGroup.eq]
    refine (st (a⁻¹ * b)).trans ?_
    rw [coe_mul, map_mul, coe_inv, map_inv]
    exact (T.af a).symm_apply_eq
  have bj : Function.Bijective fun n : Fin p => ((d ^ n.1 : U.toSubgroup) : U.toSubgroup ⧸ W.toSubgroup.subgroupOf U.toSubgroup) :=
    ⟨fun a b o => Fin.ext (t.pow_inj a.2 b.2 (smul_left_injective _ y0 ((dn a).1.symm.trans (((qe _ _).1 o).symm.trans (dn b).1)))),
    QuotientGroup.mk_surjective.forall.2 fun a => (ex θ t a a.2).elim fun i o => ⟨⟨i, o.1⟩, (qe _ _).2 (o.2.trans (dn _).1.symm)⟩⟩
  refine ⟨θ, d, σ, t, (hσ y).trans e, e, fun g gL x o => ?_, fun l M w k => ?_⟩
  · have st' : ∀ a : U.toSubgroup, a.1 ∈ W ↔ T.af a x = x := fun a => by
      rw [st, o, map_mul, (tower_mem_fixedField_iff T _ _).1 gL a a.2, mul_right_inj' (left_ne_zero_of_mul (o ▸ y0))]
    have hle : fx (Qb p) T.af U ≤ fx (Qb p) T.af W := fun b m => (tower_mem_fixedField_iff T _ b).2 fun c l => (tower_mem_fixedField_iff T _ b).1 m c (le l)
    refine le_antisymm (fun b m => ?_) fun b m => (adjoin_simple_le_iff.2 ((tower_mem_fixedField_iff T _ x).2 fun c l => (st' ⟨c, le l⟩).1 l) : _ ≤ extendScalars hle) m
    have gal : IsGalois (fx (Qb p) T.af U)⟮x⟯ T.KK := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.isGalois_of_isOpen_stabiliser T.lin.2 fun a o => ⟨algebraMap (fx (Qb p) T.af U) _ ⟨a, (tower_mem_fixedField_iff T _ _).2 fun b _ => o b⟩, rfl⟩
    obtain ⟨b, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := (fx (Qb p) T.af U)⟮x⟯) b).2 fun γ => by
      obtain ⟨a, l, o⟩ := ((towerGaloisCorrespondence_holds _ _ T).2.1 _ U.isOpen).2.2 γ.toRingEquiv fun b m => γ.commutes (algebraMap (fx (Qb p) T.af U) _ ⟨b, m⟩)
      exact (RingEquiv.congr_fun o _).trans ((tower_mem_fixedField_iff T _ b).1 m a ((st' ⟨a, l⟩).2 ((RingEquiv.congr_fun o x).symm.trans (γ.commutes (AdjoinSimple.gen _ x)))))
    exact b.2
  · have tf := act_prod_eq_transfer_mul_prod (T.af.comp U.toSubgroup.subtype) _ l ((algebraMap _ T.KK).toMonoidHom.comp (g2c (z M).1.1)) (fun a b => T.lin.1 _ _) (w := w)
      (fun a => (k.2 ⟨_, a.2⟩).trans (Algebra.smul_def _ _)) _ bj
    rw [Finset.prod_range]
    simp only [(dn _).2]
    exact ⟨Finset.prod_ne_zero_iff.2 fun n _ => (map_ne_zero _).2 k.1, fun a => (tf a).trans (Algebra.smul_def _ _).symm⟩
omit z in
theorem isNearInDegree_logDeriv_pow_of_norm (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (sm : IsSmoothWithCoordinate v D (fx _ T.af O) s) (sr : v (D s) ≤ r) (c0 : 2⁻¹ ≤ c) (c1 : c ≤ 1) {θ : Qb p} (t : IsPrimitiveRoot θ p)
    {σ : T.KK ≃ₐ[fx (Qb p) T.af O] T.KK} (e : σ y = θ • y) (y0 : y ≠ 0) (h : y ^ p ∈ fx (Qb p) T.af O) {d : Y.Q} (dI : d ∈ DistinguishedElements T v) (dO : d ∈ O) (dy : T.af d y = θ • y) {L : IntermediateField (Qb p) T.KK}
    (hL : ∀ g ∈ fx (Qb p) T.af O, ∀ x, y = g * x → L = (fx (Qb p) T.af O)⟮x⟯.restrictScalars (Qb p)) {b : ℝ} (bc : b ≤ c) (mp : ∀ η G y z, IsRadicialStep v D (fx _ T.af O) θ η G y z σ → v (D G) ^ 20 * ‖θ - 1‖ ^ 20 ≤ r ^ 20 * p →
      ∀ f ∈ (fx (Qb p) T.af O)⟮y⟯, ∀ n, n = ∏ i ∈ Finset.range p, (σ ^ i) f → v (D n / n) ≤ r → v (p * D y / y) ≤ r → v ((p * D f / f) ^ p - (p * D y / y) ^ (p - 1) * (D n / n)) ≤ (b * r) ^ p) :
    ∃ w, IsSmoothWithCoordinate v D L w ∧ v (D w) ≤ r / v p ∧ ∀ f ∈ L, ∀ n, n = ∏ i ∈ Finset.range p, (σ ^ i) f → v (D n / n) ≤ r → isNearInDegree v r c p ((p * D f / f) ^ p) ((p * D y / y) ^ (p - 1) * (D n / n)) := by
  have pp := hp.out
  have r0 := (v.nonneg _).trans sr
  have c2 : 0 ≤ c := le_trans (by norm_num) c0
  obtain ⟨p0, p1⟩ := absoluteValue_prime_pos_le_half vc
  obtain ⟨t0, t1⟩ := norm_sub_one_pos_and_lt_one t
  obtain ⟨g, gL, G, Gm, η, e1, G1, o⟩ := kummerNormalForm_of s0_holds p _ v D _ Y.odd na vc s _ sm t _ h (pow_ne_zero _ y0)
  have g0 : g ≠ 0 := fun a => pow_ne_zero p y0 (by rw [e1, a, zero_pow pp.ne_zero, zero_mul])
  obtain ⟨x, rfl⟩ : ∃ x, y = g * x := ⟨y / g, (mul_div_cancel₀ _ g0).symm⟩
  have yr := (absoluteValue_logDeriv_le_of_pow_mem sm pp.ne_zero h).trans sr
  rw [mul_pow, mul_right_inj' (pow_ne_zero _ g0)] at e1
  rw [map_mul, (tower_mem_fixedField_iff T _ _).1 gL d dO, ← mul_smul_comm, mul_right_inj' g0] at dy
  rw [map_mul, show σ g = g from σ.commutes ⟨g, gL⟩, ← mul_smul_comm, mul_right_inj' g0] at e
  obtain ⟨o1, o2, o3⟩ := o.resolve_left fun a => by
    subst a
    have b : v (x ^ p - 1) ≤ ‖θ - 1‖ ^ p := by rw [e1, add_sub_cancel_left, abv_smul_eq_norm_mul vc, norm_pow]; exact mul_le_of_le_one_right (by positivity) G1
    have x1 : v x = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) pp.ne_zero).1 ((map_pow v x p).symm.trans (g2_one na (b.trans_lt (pow_lt_one₀ t0.le t1 pp.ne_zero)) v.map_one))
    have q := congrArg (Polynomial.eval x) (X_pow_sub_C_eq_prod (t.map_of_injective (algebraMap _ T.KK).injective) pp.pos (one_pow p))
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod, mul_one] at q
    rw [q, map_prod] at b
    refine b.not_gt (lt_of_eq_of_lt (by simp) (Finset.prod_lt_prod_of_nonempty₀ (f := fun _ => ‖θ - 1‖) (fun _ _ => t0) (fun i _ => not_le.1 fun l => ?_) (Finset.nonempty_range_iff.2 pp.ne_zero)))
    have := dI ((θ - 1)⁻¹ • (x - algebraMap _ _ θ ^ i)) (by rw [abv_smul_eq_norm_mul vc, norm_inv, inv_mul_le_one₀ t0]; exact l)
    rw [m2_lin, ← smul_sub, map_sub, map_pow, T.lin.1, dy, sub_sub_sub_cancel_right, show θ • x - x = (θ - 1) • x by rw [sub_smul, one_smul], inv_smul_smul₀ (norm_pos_iff.1 t0), x1] at this
    exact this.false
  have η0 := t0.trans o1
  have sp : IsRadicialStep v D (fx _ T.af O) θ η G x (η⁻¹ • (x - 1)) σ := ⟨t, o1, o2, ((s0_holds p _ v D _ Y.odd na vc s sm).2 G Gm).2.2 o3, e1, by simp [norm_pos_iff.1 η0], e⟩
  have Gr : v (D G) ≤ r := ((sm.2.2.2.2 G Gm).2.trans (mul_le_of_le_one_left (v.nonneg _) G1)).trans sr
  obtain ⟨a1, -, a2, -⟩ := st_of s0_holds p _ v D _ Y.odd na vc θ η G x _ σ L _ sp (hL g gL x rfl) rfl
  refine ⟨_, a1, (le_div_iff₀' p0).2 (le_trans (mul_le_mul_of_nonneg_right (le_div_self p0.le (pow_pos η0 _) (pow_le_one₀ η0.le o2)) (v.nonneg _)) (a2.ge.trans Gr)), fun f m n hn nr => ?_⟩
  have k : isNearInDegree v r c 1 (p * D x / x) (p * D (g * x) / (g * x)) := m2_of' na r0 c1 (by rwa [pow_one]) (by
    rw [mul_div_assoc, mul_div_assoc, derivation_mul_div_mul_eq_add D g0 (right_ne_zero_of_mul y0), mul_add, sub_add_cancel_right, v.map_neg, pow_one]
    exact (abv_mul_logDeriv_le_abv_mul_deriv sm gL p).trans (by rw [map_mul]; exact mul_le_mul (p1.trans c0) sr (v.nonneg _) c2))
  have k' := m2_mu na r0 (isNearInDegree_pow na r0 c2 k (p - 1)) (isNearInDegree_pow_refl r0 c2 nr 1)
  rw [one_mul, Nat.sub_add_cancel pp.pos, pow_one] at k'
  refine m2_tr na (m2_of' na r0 c1 k'.1 ((mp η G x _ sp (mul_le_mul (pow_le_pow_left₀ (v.nonneg _) Gr _) ((pow_le_one₀ t0.le t1.le).trans (Nat.one_le_cast.2 pp.pos)) (by positivity) (by positivity))
    f ((hL g gL x rfl).le m) n hn nr (by simpa only [pow_one] using k.1)).trans ?_)) k'
  refine ((pp.odd_of_ne_two Y.odd).strictMono_pow.monotone (mul_le_mul_of_nonneg_right bc r0)).trans ?_
  show (c * r) ^ p ≤ _
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one c2 c1 pp.ne_zero) (pow_nonneg r0 p)
omit z hp in
def subgroupTowerSetting (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) (J : Type), (J → AbsoluteValue T.KK ℝ) → Derivation (Qb p) T.KK T.KK → (ℕ → Qb p) → (J → ℝ) → (_ _ : Subgroup Y.Q) → (J → T.KK) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) (J : Type) [Finite J] (v : J → AbsoluteValue T.KK ℝ) D (ζ : ℕ → Qb p) (r : J → ℝ) (N : Subgroup Y.Q) (U : OpenSubgroup Y.Q) (s : J → _),
    (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) → N ≤ U.toSubgroup → (N.subgroupOf U.toSubgroup).Normal → EveryKillingClassIsNorm p N U.toSubgroup →
    (∀ j, IsNonarchimedean (v j) ∧ (∀ c : Qb p, v j (algebraMap _ _ c) = ‖c‖) ∧ 0 < r j ∧ IsSmoothWithCoordinate (v j) D (fx _ T.af U) (s j) ∧ ∀ u ∈ U, ∃ d ∈ DistinguishedElements T (v j), d⁻¹ * u ∈ N) → R p Y T J v D ζ r N U.toSubgroup s
omit z hp in
theorem m2_ind (lu : SmoothLayersFormModPower) {q : ℕ} {b c : ℝ} (mp : CurveTowers.F.ForAllDerivationFields fun p _ F _ _ v D L => p = q → ∀ ζ η G y z σ (r : ℝ), IsRadicialStep v D L ζ η G y z σ → v (D G) ^ 20 * ‖ζ - 1‖ ^ 20 ≤ r ^ 20 * p → ∀ f ∈ L⟮y⟯, ∀ n : F,
    n = ∏ i ∈ Finset.range p, (σ ^ i) f → v (D n / n) ≤ r → v (p * D y / y) ≤ r → v ((p * D f / f) ^ p - (p * D y / y) ^ (p - 1) * (D n / n)) ≤ (b * r) ^ p) (bc : b ≤ c) (c0 : 2⁻¹ ≤ c) (c1 : c ≤ 1) (a : ℕ) :
    subgroupTowerSetting fun p _ _ T _ v D ζ r N U s => p = q → ∀ (e : U →* Multiplicative ℤ_[p]) ξ ξ', ∀ y ∈ fx (Qb p) T.af N, y ^ p ^ a ∈ fx (Qb p) T.af U → ξ = p ^ a * D y / y → ClassKillsSubgroup N e →
      (∀ j, v j (D (s j)) ≤ r j ∧ IsLeadApproximation T (v j) D ζ e ξ' (c * r j)) → ∃ μ ∈ KillingClassForms T v D ζ r N N U c, ∀ j, v j (μ ^ p ^ a - ξ ^ (p ^ a - 1) * ξ') ≤ c * r j ^ p ^ a := by
  have c2 : 0 < c := lt_of_lt_of_le (by norm_num) c0
  induction a using Nat.strong_induction_on with | _ a ih => ?_
  rintro p hp Y T J _ v D ζ r N U s z nU nn fk H pq e ξ ξ' y yN yU hξ kl h
  have pp := hp.out
  have na := fun j => (H j).1
  have vc := fun j => (H j).2.1
  have r0 := fun j => (H j).2.2.1
  have sm := fun j => (H j).2.2.2.1
  have vp := fun j => absoluteValue_prime_pos_le_half (vc j)
  have ev : ∀ j x ρ, 0 < ρ → ∀ᶠ m in atTop, v j (p ^ m * x) < ρ := fun j x ρ o => by
    simp only [map_mul, map_pow]
    exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (vp j).1.le ((vp j).2.trans_lt (by norm_num))).mul_const (v j x)).eventually_lt_const (by simpa using o)
  have lU := fun j => (lu p Y T (v j) D ζ U (s j) (na j) (vc j) z (sm j)).2.2.2
  have bd : ∀ j x n, x ^ p ^ n ∈ fx (Qb p) T.af U → v j (p ^ n * D x / x) ≤ r j := fun j x n o => by
    simpa only [Nat.cast_pow] using (absoluteValue_logDeriv_le_of_pow_mem (sm j) (pow_ne_zero n pp.ne_zero) o).trans (h j).1
  have x2 : ∀ j, v j ξ' ≤ r j := fun j => by
    obtain ⟨m, o⟩ := (h j).2.2.exists
    obtain ⟨w, k⟩ := (lU j e m kl.2.1).1
    simpa using abv_sub_le_of_le_of_le (na j) (bd j w m (pow_mem_fixedField_of_kummerRoot z k)) ((o w k).le.trans (mul_le_of_le_one_left (r0 j).le c1))
  have x1 : ∀ j, v j ξ ≤ r j := fun j => hξ ▸ bd j y a yU
  rcases a with _ | a
  · exact ⟨ξ', ⟨U, e, nU, le_rfl, kl, fun j => ⟨x2 j, (h j).2⟩⟩, fun j => by simpa using (mul_pos c2 (r0 j)).le⟩
  obtain ⟨ξ₁, h1⟩ : ∃ ξ₁, ξ₁ = p ^ a * D y / y := ⟨_, rfl⟩
  obtain rfl : ξ = p * ξ₁ := by rw [hξ, h1]; ring
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_ne_zero a pp.ne_zero)
  have ek : p ^ (a + 1) - 1 = k * p + (p - 1) := by have := pp.pos; rw [pow_succ, hk, add_mul, one_mul]; omega
  by_cases yL : y ^ p ^ a ∈ fx (Qb p) T.af U
  · refine ⟨0, ⟨U, 1, nU, le_rfl, ⟨nU, continuous_const, fun _ _ => rfl⟩, fun j => ⟨by simpa using (r0 j).le, ?_⟩⟩, fun j => ?_⟩
    · obtain ⟨m, o⟩ := (ev j (D (s j)) _ (mul_pos c2 (r0 j))).exists
      simpa using (lU j 1 m continuous_const).2 _ 1 ⟨one_ne_zero, fun d => by rw [map_one, MonoidHom.one_apply, show ζ m ^ _ = 1 from (g2c (z m).1.1).map_one, one_smul]⟩ o
    · have := (m2_mu (na j) (r0 j).le (isNearInDegree_pow (na j) (r0 j).le c2.le (m2_of' (n := 1) (a := 0) (na j) (r0 j).le c1 (by simpa only [pow_one] using x1 j) (by
        rw [zero_sub, (v j).map_neg, map_mul, pow_one, h1]
        exact mul_le_mul ((vp j).2.trans c0) (bd j y a yL) ((v j).nonneg _) c2.le)) (p ^ (a + 1) - 1)) (isNearInDegree_pow_refl (r0 j).le c2.le (x2 j) 1)).2.2
      rwa [one_mul, Nat.sub_add_cancel (pow_pos pp.pos _), zero_pow (by have := pp.two_le; omega), zero_mul, pow_one, ← zero_pow (pow_ne_zero (a + 1) pp.ne_zero)] at this
  rcases isEmpty_or_nonempty J with _ | ⟨⟨j₀⟩⟩
  · exact ⟨0, ⟨U, e, nU, le_rfl, kl, isEmptyElim⟩, isEmptyElim⟩
  let W : OpenSubgroup Y.Q := U ⊓ ⟨(MulAction.stabilizer _ (y ^ p ^ a)).comap T.af, T.lin.2 _⟩
  have le : W.toSubgroup ≤ U.toSubgroup := inf_le_left
  have nW : N ≤ W.toSubgroup := fun d o => ⟨nU o, (tower_mem_fixedField_iff T _ _).1 (pow_mem yN _) d o⟩
  have yW : y ^ p ^ a ∈ fx (Qb p) T.af W := (tower_mem_fixedField_iff T _ _).2 fun d o => o.2
  rw [pow_succ, pow_mul] at yU
  obtain ⟨θ, u, σ, t, e1, e2, ad, tf⟩ := m2_grp z U W yU yL (fun d => and_iff_right d.2) le
  clear_value W
  have W3 : IsOpen (W.toSubgroup.subgroupOf U.toSubgroup : Set U.toSubgroup) := W.isOpen.preimage continuous_subtype_val
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  have := Subgroup.quotient_finite_of_isOpen _ W3
  have := (W.toSubgroup.subgroupOf U.toSubgroup).finiteIndex_of_finite_quotient
  obtain ⟨l, lc, lN, rfl⟩ := fk U le_rfl _ e U.isOpen W3 (fun d o => nW o) kl
  replace tf := tf l
  generalize hl : l.comp ((inclusion le).codRestrict (W.toSubgroup.subgroupOf U.toSubgroup) fun d => d.2) = l' at tf
  have kl' : ClassKillsSubgroup N l' := hl ▸ ⟨nW, lc.comp ((continuous_subtype_val.subtype_mk _).subtype_mk _), fun d o => lN _ o⟩
  choose w w1 w2 w3 using fun j => ((H j).2.2.2.2 u u.2).elim fun d o => isNearInDegree_logDeriv_pow_of_norm (na j) (vc j) (sm j) (h j).1 c0 c1 t e1 (fun o => yL (o ▸ zero_mem _)) yU o.1
    (by simpa using U.toSubgroup.mul_mem u.2 (U.toSubgroup.inv_mem (nU o.2))) (by
      rw [← e2, ← mul_inv_cancel_left d u.1, map_mul T.af d, RingAut.mul_apply, (tower_mem_fixedField_iff T _ _).1 (pow_mem yN _) _ o.2]) ad bc fun η G x g => mp p _ (v j) D _ Y.odd (na j) (vc j) pq θ η G x g σ (r j)
  have r1 := fun j => div_pos (r0 j) (vp j).1
  have lW := fun j => (lu p Y T (v j) D ζ W (w j) (na j) (vc j) z (w1 j)).2.2.2
  obtain ⟨M, hM⟩ := (eventually_all.2 fun j => (ev j (D (w j)) _ (mul_pos c2 (r1 j))).and (h j).2.2).exists
  obtain ⟨g, kg⟩ := (lW j₀ l' M kl'.2.1).1
  obtain ⟨μ, ⟨O, f, o1, o2, o3, o4⟩, o5⟩ := ih a a.lt_succ_self p Y T J v D ζ (fun j => r j / v j p) N W w z nW (nn.comap (inclusion le)) (fun V o => fk V (o.trans le))
    (fun j => ⟨na j, vc j, r1 j, w1 j, fun d o => (H j).2.2.2.2 d (le o)⟩) pq l' ξ₁ _ y yN yW h1 kl' fun j => ⟨w2 j, (lW j l' M kl'.2.1).2 _ g kg (hM j).1⟩
  have rr : ∀ j, v j p * (r j / v j p) = r j := fun j => mul_div_cancel₀ _ (vp j).1.ne'
  refine ⟨p * μ, ⟨O, f ^ p ^ 1, o1, o2.trans le, ⟨o1, o3.2.1.pow _, fun d o => by rw [MonoidHom.pow_apply, o3.2.2 d o, one_pow]⟩, fun j => ⟨?_, ?_⟩⟩, fun j => ?_⟩
  · rw [map_mul, ← rr j]
    exact mul_le_mul_of_nonneg_left (o4 j).1 (vp j).1.le
  · have := leadApproximation_pow_prime z (vp j).1 (o4 j).2
    rwa [mul_left_comm, rr] at this
  have kN := tf M g kg
  generalize hN : ∏ i ∈ Finset.range p, (σ ^ i) g = n at kN
  have b1 := bd j n M (pow_mem_fixedField_of_kummerRoot z kN)
  have E := w3 j _ (pow_mem_fixedField_of_kummerRoot z kg) (n ^ p ^ M) (by rw [← hN, ← Finset.prod_pow]; simp only [map_pow]) (by rwa [m2_dp D n (pow_ne_zero _ pp.ne_zero), Nat.cast_pow])
  have o5 := mul_le_mul_of_nonneg_left (o5 j) (pow_pos (vp j).1 (p ^ a)).le
  rw [mul_div_assoc, mul_div_assoc, m2_dp D n (pow_ne_zero _ pp.ne_zero), m2_dp D g (pow_ne_zero _ pp.ne_zero), m2_dp D y (pow_ne_zero _ pp.ne_zero), Nat.cast_pow, Nat.cast_pow, ← h1] at E
  generalize (p : T.KK) ^ M * D g / g = γ at E o5
  have R := (r0 j).le
  have E1 := m2_mu (na j) R (isNearInDegree_pow_refl R c2.le (x1 j) (p - 1)) (m2_of' (n := 1) (na j) R c1 (by simpa only [pow_one] using x2 j) (by simpa only [pow_one] using ((hM j).2 n kN).le))
  rw [Nat.sub_add_cancel pp.pos] at E1
  have E2 := m2_mu (na j) R (isNearInDegree_pow_refl R c2.le (x1 j) (k * p)) (m2_tr (na j) E E1)
  have g1 : v j (p * γ) ≤ r j := le_of_pow_le_pow_left₀ pp.ne_zero R ((map_pow _ _ _).symm.trans_le E.1)
  rw [mul_left_comm, ← mul_pow, rr, ← map_pow, ← map_mul, hk, add_tsub_cancel_right, show (p : T.KK) ^ (k + 1) * (μ ^ (k + 1) - ξ₁ ^ k * γ) = (p * μ) ^ (k + 1) - (p * ξ₁) ^ k * (p * γ) ^ 1 by ring] at o5
  have E3 := isNearInDegree_pow (na j) R c2.le (m2_of' (na j) R c1 (m2_mu (na j) R (isNearInDegree_pow_refl R c2.le (x1 j) k) (isNearInDegree_pow_refl R c2.le g1 1)).1 o5) p
  rw [pow_one, mul_pow _ (p * γ), ← pow_mul, ← pow_mul, add_one_mul] at E3
  rw [ek, pow_succ p, hk, add_one_mul, pow_add _ _ (p - 1), mul_assoc]
  exact (m2_tr (na j) E3 E2).2.2
omit z hp in
theorem m2_gen (lu : SmoothLayersFormModPower) (mp : MeanOfTwoForms) (q a : ℕ) (c₀ : ℝ) (h0 : c₀ < 1) : ∃ c < (1 : ℝ), subgroupTowerSetting fun p _ _ T _ v D ζ r N U s => p = q → ∀ (e : U →* Multiplicative ℤ_[p]) ξ ξ', ∀ y ∈ fx (Qb p) T.af N,
    y ^ p ^ a ∈ fx (Qb p) T.af U → ξ = p ^ a * D y / y → ClassKillsSubgroup N e → (∀ j, v j (D (s j)) ≤ r j ∧ IsLeadApproximation T (v j) D ζ e ξ' (c₀ * r j)) →
      ∃ μ ∈ KillingClassForms T v D ζ r N N U c, ∀ j, v j (μ ^ p ^ a - ξ ^ (p ^ a - 1) * ξ') ≤ (c * r j) ^ p ^ a := by
  obtain ⟨b, b1, mp⟩ := mp q
  obtain ⟨c, c0, c1, c2, c3⟩ : ∃ c, c₀ ≤ c ∧ b ≤ c ∧ 2⁻¹ ≤ c ∧ c < 1 := ⟨max c₀ (max b 2⁻¹), le_max_left _ _, le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _),
    max_lt h0 (max_lt b1 (by norm_num))⟩
  have c4 : 0 ≤ c := le_trans (by norm_num) c2
  obtain ⟨d, d0, rfl⟩ : ∃ d, 0 ≤ d ∧ d ^ (q ^ a - 1 + 1) = c := ⟨_, Real.rpow_nonneg c4 _, Real.rpow_inv_natCast_pow c4 (Nat.succ_ne_zero _)⟩
  have d1 : d < 1 := lt_of_pow_lt_pow_left₀ _ zero_le_one (by rwa [one_pow])
  refine ⟨d, d1, ?_⟩
  intro p hp Y T J _ v D ζ r N U s z nU nn fk H pq e ξ ξ' y yN yU hξ kl h
  have mo : ∀ j {O : Subgroup Y.Q} {e : O →* _} {ξ x x'}, x ≤ x' → IsLeadApproximation T (v j) D ζ e ξ (x * r j) → IsLeadApproximation T (v j) D ζ e ξ (x' * r j) := fun j _ _ _ _ _ o l =>
    ⟨l.1, l.2.mono fun _ i y k => (i y k).trans_le (mul_le_mul_of_nonneg_right o (H j).2.2.1.le)⟩
  obtain ⟨μ, ⟨O, f, o1, o2, o3, o4⟩, o5⟩ := m2_ind lu mp c1 c2 c3.le a p Y T J v D ζ r N U s z nU nn fk H pq e ξ ξ' y yN yU hξ kl fun j => ⟨(h j).1, mo j c0 (h j).2⟩
  refine ⟨μ, ⟨O, f, o1, o2, o3, fun j => ⟨(o4 j).1, mo j (pow_le_of_le_one d0 d1.le (Nat.succ_ne_zero _)) (o4 j).2⟩⟩, fun j => (o5 j).trans_eq ?_⟩
  rw [← pq, Nat.sub_add_cancel (pow_pos hp.out.pos a), mul_pow]
omit z hp in
theorem m2_of (lu : SmoothLayersFormModPower) (mp : MeanOfTwoForms) : M2 := fun q a c₀ h0 => (m2_gen lu mp q a c₀ h0).imp fun _ o => ⟨o.1, fun p _ Y T J _ v D ζ r N => o.2 p Y T J v D ζ r N.toSubgroup⟩
end ProPGrothendieck.CurveTowers.T.K
