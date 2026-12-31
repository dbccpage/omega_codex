import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.C (c2_tr c2_ad val_mul_sub_mul_le c2_le c2_fr c2S exists_val_eq_norm_of_mem val_pow_card_sub_prod_le)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : ProPGrothendieck.CurveTowers.A.P.Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {ζ : ℕ → Qb p} {τ : Y.Q →* Multiplicative ℤ_[p]} {T₀ : Y.Q} {m : T.KK} {u : ℕ → T.KK} {U : Subgroup Y.Q}
theorem theta_eq_derivation_div (k : ℕ) : th T D (u (k + 1)) = fun a => D a / c2m T D m u (k + 1) := funext fun a => by rw [levelForm_succ_eq_logDeriv, div_div_eq_mul_div, mul_comm]; rfl
variable (T₀) in
def hasCompatibleNorms (e : ∀ k, ↥(OrdinaryCyclicTowerLevel τ k ⊓ U) →* Multiplicative ℤ_[p]) : Prop := ∀ k (d : ↥(OrdinaryCyclicTowerLevel τ k ⊓ U)) (d' : Fin p → ↥(OrdinaryCyclicTowerLevel τ (k + 1) ⊓ U)), (∀ i, (d' i).1 = (T₀ ^ (i * p ^ k))⁻¹ * d * T₀ ^ (i * p ^ k)) → e k d = ∏ i, e (k + 1) (d' i)
variable (H : c2H T v D x ζ τ T₀ m u U)
include H
theorem norm_root_sub_one_lt_one_and_le : ‖ζ 1 - 1‖ < 1 ∧ v p ≤ ‖ζ 1 - 1‖ := by
  obtain ⟨h, h'⟩ := g2_nz (show IsPrimitiveRoot (ζ 1) p by simpa only [pow_one] using (H.hz 1).1)
  refine ⟨h, ?_⟩
  rw [← map_natCast (algebraMap (Qb p) T.KK), H.hc]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (h'.trans (pow_le_pow_of_le_one (norm_nonneg _) h.le hp.1.two_le))
theorem act_pow_sub_sub_smul_derivation_le (n i : ℕ) {a : T.KK} (ha : a ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ (n + i + 1) ⊓ U)) :
    v (T.af (T₀ ^ p ^ i) a - a - (ζ (n + 1) - 1) • (D a / c2m T D m u (n + i + 1))) ≤ ‖ζ (n + 1) - 1‖ ^ 2 * v a := by
  have z1 : v (algebraMap (Qb p) T.KK (ζ (n + 1))) ≤ 1 := by
    rw [H.hc]; exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero (n + 1) hp.1.ne_zero)).1 (by rw [← norm_pow, (H.hz _).1.1, norm_one])).le
  set ϖ := algebraMap (Qb p) T.KK (ζ (n + 1) - 1) with hϖ
  have e : ϖ = algebraMap (Qb p) T.KK (ζ (n + 1)) - 1 := by rw [hϖ, map_sub, map_one]
  have w1 : v ϖ ≤ 1 := e ▸ abv_sub_le_of_le H.hv z1 v.map_one.le
  have w2 : v p ≤ v ϖ := by
    have := st_pow H.hv z1 v.map_one.le (p ^ n)
    rw [← e, ← map_pow, add_comm, root_add_pow_prime_pow H, one_pow, ← map_one (algebraMap (Qb p) T.KK), ← map_sub, H.hc] at this
    exact (norm_root_sub_one_lt_one_and_le H).2.trans this
  set S := c2S H.hv D _ (H.iv (T₀ ^ p ^ i)) (c2m T D m u (n + i + 1)) ϖ w1
  have k0 : ∀ a ∈ fx (Qb p) T.af U, v a ≤ 1 → a ∈ S := fun a h h' => by
    have := c2_v3 H (n + i) (a := D a) (by simpa [H.dx] using (H.us.2.2.2.2 a h).2.trans (mul_le_of_le_one_left (v.nonneg _) h'))
    refine ⟨h', this.trans (absValue_prime_lt_one H).le, ?_⟩
    rw [(tower_mem_fixedField_iff T _ a).1 h _ (pow_mem H.ut _), sub_self, zero_sub, v.map_neg, map_mul, sq]
    exact mul_le_mul_of_nonneg_left (this.trans w2) (v.nonneg _)
  have k1 : u (n + i + 1) ∈ S := by
    have : D (u (n + i + 1)) / c2m T D m u (n + i + 1) = u (n + i + 1) := by
      have := c2_m0 H (n + i + 1)
      rw [levelForm_succ_eq_logDeriv] at this ⊢
      exact div_div_cancel₀ (div_ne_zero_iff.1 this).1
    refine ⟨(H.hu _).2.le, by rw [this]; exact (H.hu _).2.le, ?_⟩
    rw [this, c2_act H, add_right_comm, root_add_pow_prime_pow H, e, Algebra.smul_def, sub_one_mul, sub_self, map_zero]
    exact sq_nonneg _
  have k2 : ∀ k ≤ n + i + 1, ∀ a ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ k ⊓ U), v a ≤ 1 → a ∈ S := fun k => by
    induction k with
    | zero => rw [c2_u0]; exact fun _ => k0
    | succ k ih =>
      intro l a h h'
      obtain ⟨b, rfl, hb⟩ := (c2_dec H k a h).1
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le l
      obtain ⟨g, g1, g2, g3, -⟩ := c2_rel H (k + 1) j
      refine sum_mem fun t _ => mul_mem (ih (k.le_succ.trans l) _ (b t).2 ((hb t).trans h')) (pow_mem ?_ _)
      rw [sub_eq_add_neg, g3, ← hj]
      exact add_mem (mul_mem (k0 g (fixedField_antitone_of_le le_top g1) g2.le) (pow_mem k1 _)) (k0 _ (neg_mem (one_mem _)) (by simp))
  by_cases a0 : a = 0
  · simp [a0]
  obtain ⟨s, hs, -⟩ := exists_smooth_coordinate_absValue_eq H (n + i + 1)
  obtain ⟨c, c0, hc⟩ := exists_val_eq_norm_of_mem D hs ha a0
  have sm : ∀ (c : Qb p) a, v (c • a) = ‖c‖ * v a := fun c a => by rw [Algebra.smul_def, map_mul, H.hc]
  have := (k2 _ le_rfl (c⁻¹ • a) (IntermediateField.smul_mem _ ha) (by rw [sm, hc, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 c0)])).2.2
  rw [fieldAction_smul, D.map_smul, smul_div_assoc, mul_smul_comm, ← smul_sub, ← smul_sub, sm, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 c0), hϖ, H.hc, ← Algebra.smul_def, ← hc, mul_comm] at this
  exact this
theorem iterate_derivation_div_mem_and_le (k n : ℕ) {a : T.KK} (h : a ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ k ⊓ U)) : (fun a => D a / c2m T D m u k)^[n] a ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ k ⊓ U) ∧ v ((fun a => D a / c2m T D m u k)^[n] a) ≤ v a := by
  induction n with
  | zero => exact ⟨h, le_rfl⟩
  | succ n ih => rw [Function.iterate_succ_apply']; exact ⟨(c2_th H k _ ih.1).1, (c2_th H k _ ih.1).2.trans ih.2⟩
theorem c2_f1 (k : ℕ) {r : ℝ} (r1 : r ≤ 1) (rp : v p ≤ r) (m3 : v (p * c2m T D m u (k + 1) / c2m T D m u k - 1) ≤ r) {a a' : T.KK} (ha : a ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ (k + 1) ⊓ U)) (h1 : v a ≤ 1)
    (ha' : a' ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ k ⊓ U)) (h : v (a ^ p - a') ≤ r) : v ((D a / c2m T D m u (k + 1)) ^ p - D a' / c2m T D m u k) ≤ r := by
  obtain ⟨b, e, hb⟩ := (c2_dec H k a ha).1
  exact c2_fr H.hv D r1 rp (c2_mono k) (fun a h => (c2_th H k a h).2) (fun a h => (c2_th H _ a h).2) (c2_m0 H k) (c2_m0 H _) (c2_v2 H k) m3 (root_mem_fixedField_levelSubgroup_inf H _) (H.hu _).2.le (c2_up H k)
    (by rw [levelForm_succ_eq_logDeriv, div_mul_cancel₀ _ (H.hu _).1.1]) b e (fun i => (hb i).trans h1) ha' h
theorem c2_sc {k M : ℕ} {l : ↥(OrdinaryCyclicTowerLevel τ k ⊓ U) →* Multiplicative ℤ_[p]} {y : T.KK} (hy : Km T ζ l M y) : ∃ y, Km T ζ l M y ∧ v (y ^ p ^ M) = 1 := by
  obtain ⟨s, hs, -⟩ := exists_smooth_coordinate_absValue_eq H k
  obtain ⟨c, c0, hc⟩ := exists_val_eq_norm_of_mem D hs (kummer_pow_mem_fixedField H hy) (pow_ne_zero _ hy.1)
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos hp.1.pos M)
  refine ⟨c⁻¹ • y, ⟨smul_ne_zero (inv_ne_zero (ne_zero_pow (pow_pos hp.1.pos M).ne' c0)) hy.1, fun d => by rw [fieldAction_smul, hy.2, smul_smul, smul_smul, mul_comm]⟩, ?_⟩
  rw [smul_pow, Algebra.smul_def, map_mul, H.hc, hc, inv_pow, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 c0)]
theorem kummer_prod_act_of_kummer {e : ∀ k, ↥(OrdinaryCyclicTowerLevel τ k ⊓ U) →* Multiplicative ℤ_[p]} (nc : hasCompatibleNorms T₀ e) {k M : ℕ} (le : OrdinaryCyclicTowerLevel τ (k + 1) ⊓ U ≤ OrdinaryCyclicTowerLevel τ k ⊓ U) {y : T.KK} (hy : Km T ζ (e (k + 1)) M y) :
    Km T ζ ((e k).comp (Subgroup.inclusion le)) M (∏ i ∈ Finset.range p, T.af (T₀ ^ (i * p ^ k)) y) := ⟨Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 hy.1, fun d => by
  have k1 : ∀ (g : Y.Q) (o : g ∈ U), T.af d (T.af g y) = ζ M ^ (e (k + 1) ⟨_, conj_mem_levelSubgroup_inf d.2 o⟩).toAdd.appr M • T.af g y := fun g o => by
    have : T.af (g⁻¹ * d * g) y = _ := hy.2 ⟨_, conj_mem_levelSubgroup_inf d.2 o⟩
    rw [← fieldAction_smul, ← this, ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul, ← mul_assoc, mul_inv_cancel_left]
  have k2 := nc k (Subgroup.inclusion le d) (fun i => ⟨_, conj_mem_levelSubgroup_inf d.2 (pow_mem H.ut (i * p ^ k))⟩) fun _ => by rw [Subgroup.coe_inclusion]
  rw [← Fin.prod_univ_eq_prod_range (fun i => T.af (T₀ ^ (i * p ^ k)) y) p, MonoidHom.comp_apply, k2, pow_appr_prod_eq_prod_pow_appr (H.hz M).1.1, map_prod, ← Finset.prod_smul]
  exact Finset.prod_congr rfl fun i _ => k1 _ (pow_mem H.ut _)⟩
theorem norm_fixed_and_pow_sub_norm_le {k : ℕ} {f N : T.KK} (fL : f ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ (k + 1) ⊓ U)) (y1 : v f = 1) (hN : N = ∏ i ∈ Finset.range p, T.af (T₀ ^ (i * p ^ k)) f) :
    T.af (T₀ ^ p ^ k) N = N ∧ v (f ^ p - N) ≤ ‖ζ 1 - 1‖ ∧ v N = 1 := by
  have f0 : f ≠ 0 := by rintro rfl; simp at y1
  obtain ⟨g, hg⟩ : ∃ g : ℕ → T.KK, ∀ i, g i = T.af (T₀ ^ (i * p ^ k)) f := ⟨_, fun _ => rfl⟩
  have st : ∀ i, g (i + 1) = T.af (T₀ ^ p ^ k) (g i) := fun i => by rw [hg, hg, add_one_mul, add_comm, pow_add, map_mul, RingAut.mul_apply]
  have g0 : g 0 = f := by rw [hg, zero_mul, pow_zero, map_one, RingAut.one_apply]
  have gp : g p = f := by rw [hg, pow_mul', (tower_mem_fixedField_iff T _ _).1 fL _ (generator_pow_pow_mem_levelSubgroup_succ H k)]
  have g1 : ∀ i, v (g i) = 1 := fun i => by rw [hg, H.iv, y1]
  simp only [← hg] at hN
  subst hN
  refine ⟨mul_right_cancel₀ f0 ?_, ?_, by rw [map_prod]; exact Finset.prod_eq_one fun i _ => g1 i⟩
  · have := (Finset.prod_range_succ' g p).symm.trans (Finset.prod_range_succ g p)
    simp only [st, g0, gp] at this
    rwa [map_prod]
  · have := val_pow_card_sub_prod_le H.hv (norm_nonneg (ζ 1 - 1)) (Finset.range p) y1.le (fun i => (g1 i).le) fun i => by
      induction i with
      | zero => rw [g0, sub_self, map_zero]; exact norm_nonneg _
      | succ i ih =>
        refine c2_tr H.hv ((v.map_sub _ _).trans_le ((c2_dec H k f fL).2.trans_eq (by rw [y1, mul_one]))) ?_
        rwa [st, ← map_sub, H.iv]
    rwa [Finset.card_range] at this
theorem iterate_pow_sub_iterate_le (ky : ∀ k M (l : ↥(OrdinaryCyclicTowerLevel τ k ⊓ U) →* Multiplicative ℤ_[p]), Continuous l → ∃ y, Km T ζ l M y) {e : ∀ k, ↥(OrdinaryCyclicTowerLevel τ k ⊓ U) →* Multiplicative ℤ_[p]} (nc : hasCompatibleNorms T₀ e) (k : ℕ) {Φ Φ' : T.KK}
    (f1 : Φ ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ k ⊓ U)) (f2 : Φ' ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ (k + 1) ⊓ U)) (l1 : IsLeadApproximation T v D ζ (e k) (Φ * c2m T D m u k) 1) (l2 : IsLeadApproximation T v D ζ (e (k + 1)) (Φ' * c2m T D m u (k + 1)) 1) :
    v Φ' ≤ 1 ∧ ∃ ε, v ε < 1 ∧ ∀ r ≤ 1, ‖ζ 1 - 1‖ ≤ r → v (p * c2m T D m u (k + 1) / c2m T D m u k - 1) ≤ r → v (ε / c2m T D m u k) ≤ r → ∀ n,
      v ((fun a => D a / c2m T D m u (k + 1))^[n] Φ' ^ p - (fun a => D a / c2m T D m u k)^[n] Φ) ≤ r := by
  obtain ⟨M, ⟨a1, a2⟩, a3⟩ := ((l1.2.and l2.2).and (g2_ev (absValue_prime_lt_one H) (c2m T D m u (k + 1)))).exists
  obtain ⟨y', hy'⟩ := ky k M _ l1.1
  obtain ⟨y, hy, y1⟩ := c2_sc H (ky _ M _ l2.1).choose_spec
  have fL := kummer_pow_mem_fixedField H hy
  have le : OrdinaryCyclicTowerLevel τ (k + 1) ⊓ U ≤ OrdinaryCyclicTowerLevel τ k ⊓ U := levelSubgroup_succ_inf_le k
  obtain ⟨w, hN, hw⟩ : ∃ w, Km T ζ ((e k).comp (Subgroup.inclusion le)) M w ∧ w ^ p ^ M = ∏ i ∈ Finset.range p, T.af (T₀ ^ (i * p ^ k)) (y ^ p ^ M) :=
    ⟨_, kummer_prod_act_of_kummer H nc le hy, by rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ => (map_pow _ _ _).symm⟩
  have hL := c2_quo H hN (y' := y') ⟨hy'.1, fun d => by rw [MonoidHom.comp_apply, ← hy'.2, Subgroup.coe_inclusion]⟩
  obtain ⟨n0, n1, n2⟩ := norm_fixed_and_pow_sub_norm_le H fL y1 hw
  have NL := c2_dn H (kummer_pow_mem_fixedField H hN) n0
  have e1 := g2_dp D hN.1 (p ^ M)
  have h0 := div_ne_zero hN.1 hy'.1
  have e2 := derivation_mul_div_mul_eq_add D h0 hy'.1
  rw [div_mul_cancel₀ _ hy'.1] at e2
  rw [e2, Nat.cast_pow] at e1
  have e3 := g2_dp D hy.1 (p ^ M)
  replace a1 := a1 _ hy'
  replace a2 := a2 _ hy
  rw [mul_div_assoc] at a1
  rw [mul_div_assoc, ← Nat.cast_pow, ← e3] at a2
  clear e3 e2 hN hy hw n0
  generalize w / y' = h at hL h0 e1
  generalize y ^ p ^ M = f at y1 fL a2 n1
  generalize w ^ p ^ M = N at e1 NL n1 n2
  have f0 : f ≠ 0 := by rintro rfl; simp at y1
  have N0 : N ≠ 0 := by rintro rfl; simp at n2
  have m0 := c2_m0 H k
  have m1 := c2_m0 H (k + 1)
  have b1 := c2_v3 H k a2.le
  rw [sub_div, mul_div_cancel_right₀ _ m1, div_right_comm, div_eq_mul_inv] at b1
  have b2 := (c2_th H _ f fL).2.trans y1.le
  have b3 : v (D f / c2m T D m u (k + 1) * f⁻¹) ≤ 1 := st_mul b2 (by simp [y1])
  have b4 := c2_le H.hv b1 (absValue_prime_lt_one H).le b3
  refine ⟨b4, D N / N - Φ * c2m T D m u k, ?_, fun r r1 r2 r3 r4 n => ?_⟩
  · rw [e1, mul_add, add_sub_assoc]
    refine st_lt H.hv ?_ a1
    rw [show p ^ M * (D h / h) = D h / c2m T D m u (k + 1) / h * (p ^ M * c2m T D m u (k + 1)) by field_simp]
    exact abv_mul_lt_one (abv_div_le_of_le_mul zero_le_one ((c2_th H _ h hL).2.trans_eq (one_mul _).symm)) a3
  have rp := (norm_root_sub_one_lt_one_and_le H).2.trans r2
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply]
    rw [sub_div, mul_div_cancel_right₀ _ m0, div_right_comm, div_eq_mul_inv] at r4
    refine c2_tr H.hv ((st_pow H.hv b4 b3 p).trans ((v.map_sub _ _).trans_le (b1.trans rp))) (c2_tr H.hv ?_ r4)
    rw [mul_pow]
    refine val_mul_sub_mul_le H.hv (c2_f1 H k r1 rp r3 fL y1.le NL (n1.trans r2)) ?_ (st_p1 b2 p) (by simp [n2])
    rw [inv_pow, inv_sub_inv (pow_ne_zero _ f0) N0, map_div₀, map_mul, map_pow, y1, n2, one_pow, one_mul, div_one, v.map_sub]
    exact n1.trans r2
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact c2_f1 H k r1 rp r3 (iterate_derivation_div_mem_and_le H _ n f2).1 ((iterate_derivation_div_mem_and_le H _ n f2).2.trans b4) (iterate_derivation_div_mem_and_le H _ n f1).1 ih
end
theorem c2_of : ProPGrothendieck.CurveTowers.A.P.LayersAreSmooth → ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerFormExists → ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscs → ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscPointsLemma → ProPGrothendieck.CurveTowers.A.P.SheetsOfOneRadius → ProPGrothendieck.CurveTowers.A.P.RemovalOfPoles → ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerRootsExist → ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscEquivariance → ProPGrothendieck.CurveTowers.A.P.C2 := by
  intro _ _ _ _ _ _ _ _ p hp Y T v D x _ hv hc _ dx ζ _ gd iv hz τ T₀ m oy lg ld t0 t1 U u b iu b0 hu a ha
  have H : c2H T v D x ζ τ T₀ m u U := ⟨hv, hc, hz, iv, gd.1, dx, lg, ld, t1, hu, U.isOpen, iu t0, (oy.2.2.1 U iu).1⟩
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b0
  refine ⟨by rw [theta_eq_derivation_div (m := m)]; exact (c2_th H _ a ha).2, fun i hi => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.1 hi)
  rw [theta_eq_derivation_div (m := m), show (n + i).succ - i = n + 1 by omega]
  exact act_pow_sub_sub_smul_derivation_le H n i ha
end ProPGrothendieck.CurveTowers.A.P
