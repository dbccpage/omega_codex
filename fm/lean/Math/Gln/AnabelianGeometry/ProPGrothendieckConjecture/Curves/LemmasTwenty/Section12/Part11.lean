import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part12

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.C (c2_tr c2_ad val_mul_sub_mul_le c2_le exists_val_eq_norm_of_mem val_pow_card_sub_prod_le)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : LocalGaloisTower (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {ζ ϱ : ℕ → Qb p} {τ : Y.Q →* Multiplicative ℤ_[p]} {T₀ : Y.Q} {m : T.KK} {u : ℕ → T.KK} {R : ℝ}
  (H : d2H T v D x ζ ϱ τ T₀ m u R)
include H
theorem iterate_derivation_div_mem_fixed_le (k n : ℕ) {a : T.KK} (h : a ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k)) : (fun a => D a / levelDifferentialForm T D ϱ m u k)^[n] a ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) ∧ v ((fun a => D a / levelDifferentialForm T D ϱ m u k)^[n] a) ≤ v a := by
  induction n with
  | zero => exact ⟨h, le_rfl⟩
  | succ n ih => rw [Function.iterate_succ_apply']; exact ⟨(d2_th H k _ ih.1).1, (d2_th H k _ ih.1).2.trans ih.2⟩
theorem prod_action_mem_fixed_near_pow {k : ℕ} {f N : T.KK} (fL : f ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ (k + 1))) (f0 : f ≠ 0) (y1 : v f ≤ 1) (hN : N = ∏ i ∈ Finset.range p, T.af (T₀ ^ (i * p ^ k)) f) :
    N ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) ∧ v (f ^ p - N) ≤ R ∧ v N = v f ^ p := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → T.KK, ∀ i, g i = T.af (T₀ ^ (i * p ^ k)) f := ⟨_, fun _ => rfl⟩
  have st : ∀ i, g (i + 1) = T.af (T₀ ^ p ^ k) (g i) := fun i => by rw [hg, hg, add_one_mul, add_comm, pow_add, map_mul, RingAut.mul_apply]
  have g0 : g 0 = f := by rw [hg, zero_mul, pow_zero, map_one, RingAut.one_apply]
  have gp : g p = f := by rw [hg, pow_mul', (d2_mem T _ _).1 fL _ (generator_pow_prime_pow_mem_levelSubgroup H k)]
  have g1 : ∀ i, v (g i) = v f := fun i => by rw [hg, H.iv]
  have gL : ∀ i, g i ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ (k + 1)) := fun i => (d2_mem T _ _).2 fun d o => by
    have := congrArg (T.af (T₀ ^ (i * p ^ k))) ((d2_mem T _ _).1 fL _ (inv_mul_mul_mem_levelSubgroup o (T₀ ^ (i * p ^ k))))
    rwa [← RingAut.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left, map_mul, RingAut.mul_apply, ← hg] at this
  simp only [← hg] at hN
  subst hN
  refine ⟨d2_dn H (prod_mem fun i _ => gL i) (mul_right_cancel₀ f0 ?_), ?_, by simp only [map_prod, g1, Finset.prod_const, Finset.card_range]⟩
  · have := (Finset.prod_range_succ' g p).symm.trans (Finset.prod_range_succ g p)
    simp only [st, g0, gp] at this
    rwa [map_prod]
  · have := val_pow_card_sub_prod_le H.hv H.R0 (Finset.range p) y1 (fun i => (g1 i).trans_le y1) fun i => by
      induction i with
      | zero => rw [g0, sub_self, map_zero]; exact H.R0
      | succ i ih =>
        refine c2_tr H.hv ((v.map_sub _ _).trans_le (d2_dec H k fL y1)) ?_
        rwa [st, ← map_sub, H.iv]
    rwa [Finset.card_range] at this
theorem d2_f1 (k : ℕ) {r : ℝ} (r1 : r ≤ 1) (rp : R ≤ r) (m3 : v (p * ϱ (k + 1) • levelDifferentialForm T D ϱ m u (k + 1) / ϱ k • levelDifferentialForm T D ϱ m u k - 1) ≤ r) {a a' : T.KK} (ha : a ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ (k + 1))) (h1 : v a ≤ 1)
    (ha' : a' ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k)) (h : v (a ^ p - a') ≤ r) : v ((D a / levelDifferentialForm T D ϱ m u (k + 1)) ^ p - D a' / levelDifferentialForm T D ϱ m u k) ≤ r := by
  have sm := (H.c2 k).1
  obtain ⟨s1, s2⟩ := s0_holds p T.KK v D _ Y.odd H.hv H.hc _ sm
  obtain ⟨b, e⟩ := (s2 a ha).1
  have pr := (absoluteValue_prime_le_bound H).trans rp
  replace e := e.trans ((mul_le_of_le_one_left (v.nonneg _) h1).trans pr)
  have c0 : 0 < ‖ϱ k‖ := H.r0.trans_le (H.r1 k).1
  have y0 := (H.hu k).1.1
  refine d2_fr H.hv D r1 pr (G := (ϱ k)⁻¹ • (levelRoot₂ T ϱ u (k + 1) ^ p - 1)) (fun a h => (d2_th H k a h).2) (fun a h => (d2_th H _ a h).2) (fun b o o' => ?_) sm.1.1 sm.1.2.1
    (IntermediateField.smul_mem _ (sub_mem (d2_up H k) (one_mem _))) ?_ ?_ ha b e (fun i => (pow_le_one_iff_of_nonneg (v.nonneg _) hp.1.ne_zero).1 ((s1 b i).trans (c2_le H.hv e r1 h1))) ha' h
  · by_cases b0 : b = 0
    · exact ⟨0, zero_mem _, by simpa [b0, hp.1.ne_zero] using H.R0.trans rp⟩
    · exact ⟨_, (prod_action_mem_fixed_near_pow H o b0 o' rfl).1, (prod_action_mem_fixed_near_pow H o b0 o' rfl).2.1.trans rp⟩
  · have z1 : v (ϱ (k + 1) • (u (k + 1) - 1)) ≤ 1 := (absoluteValue_smul_eq_norm_mul H _ _).trans_le (mul_le_one₀ (H.r1 _).2 (v.nonneg _) (abv_sub_le_of_le H.hv sm.1.2.1 v.map_one.le))
    have := (st_bin (p := p) H.hv v.map_one.le z1).trans (mul_le_of_le_one_right (v.nonneg _) z1)
    rw [one_pow, smul_pow, H.rr, ← sub_sub] at this
    rw [← inv_smul_smul₀ (norm_pos_iff.1 c0) ((u (k + 1) - 1) ^ p), ← smul_sub, absoluteValue_smul_eq_norm_mul H, norm_inv, inv_mul_le_iff₀ c0, v.map_sub, mul_comm]
    exact this.trans (H.n1.trans (mul_le_mul rp (H.r1 k).1 H.r0.le (H.R0.trans rp)))
  · have e1 : D (u (k + 1)) / levelDifferentialForm T D ϱ m u (k + 1) = levelRoot₂ T ϱ u (k + 1) := by rw [levelDifferentialForm_succ]; exact div_div_cancel₀ sm.2.2.2.1
    have e2 := g2_dp D y0 p
    rw [logDeriv_levelRoot_succ (m := m), div_eq_iff (pow_ne_zero _ y0)] at e2
    rw [e1, D.map_smul, map_sub D, D.map_one_eq_zero, sub_zero, e2, v.map_sub]
    refine .trans (le_of_eq (congrArg v ?_)) (st_mul (st_p1 (H.hu k).2.le p) m3)
    simp only [Algebra.smul_def, map_inv₀]
    ring
theorem d2_sc {k M : ℕ} {l : CyclicTowerLevel₂ τ (k + 1) →* Multiplicative ℤ_[p]} {y : T.KK} (hy : Km T ζ l M y) : ∃ y, Km T ζ l M y ∧ v (y ^ p ^ M) = 1 := by
  obtain ⟨c, c0, hc⟩ := exists_val_eq_norm_of_mem D (H.c2 k).1 (pow_prime_pow_mem_fixedField H hy) (pow_ne_zero _ hy.1)
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos hp.1.pos M)
  refine ⟨c⁻¹ • y, ⟨smul_ne_zero (inv_ne_zero (ne_zero_pow (pow_pos hp.1.pos M).ne' c0)) hy.1, fun d => by rw [action_smul_scalar, hy.2, smul_smul, smul_smul, mul_comm]⟩, ?_⟩
  rw [smul_pow, Algebra.smul_def, map_mul, H.hc, hc, inv_pow, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 c0)]
theorem isLocalKummerRoot_prod_action {e : ℕ → Y.Q → ℤ_[p]} (nc : IsNormCompatibleFamily τ T₀ e) {k M : ℕ} {l l' : CyclicTowerLevel₂ τ (k + 1) →* Multiplicative ℤ_[p]} (a : ∀ d, (l d).toAdd = e k d) (a' : ∀ d, (l' d).toAdd = e (k + 1) d) {y : T.KK} (hy : Km T ζ l' M y) :
    Km T ζ l M (∏ i ∈ Finset.range p, T.af (T₀ ^ (i * p ^ k)) y) := ⟨Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 hy.1, fun d => by
  have k1 : ∀ g : Y.Q, T.af d (T.af g y) = ζ M ^ (l' ⟨_, inv_mul_mul_mem_levelSubgroup d.2 g⟩).toAdd.appr M • T.af g y := fun g => by
    have : T.af (g⁻¹ * d * g) y = _ := hy.2 ⟨_, inv_mul_mul_mem_levelSubgroup d.2 g⟩
    rw [← action_smul_scalar, ← this, ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul, ← mul_assoc, mul_inv_cancel_left]
  have k2 : l d = ∏ i ∈ Finset.range p, l' ⟨_, inv_mul_mul_mem_levelSubgroup d.2 (T₀ ^ (i * p ^ k))⟩ := toAdd.injective (by
    rw [a, toAdd_prod, (nc k).2 d d.2]
    simp only [conj_generator_pow_apply, a'])
  rw [k2, pow_appr_prod_eq_prod_pow_appr (H.hz M).1.1, map_prod, ← Finset.prod_smul]
  exact Finset.prod_congr rfl fun i _ => k1 _⟩
theorem iterate_derivation_div_pow_sub_le (ky : ∀ k M (l : CyclicTowerLevel₂ τ k →* Multiplicative ℤ_[p]), Continuous l → ∃ y, Km T ζ l M y) {e : ℕ → Y.Q → ℤ_[p]} (nc : IsNormCompatibleFamily τ T₀ e) (k : ℕ) {Φ Φ' : T.KK}
    (f1 : Φ ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k)) (f2 : Φ' ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ (k + 1))) (l1 : IsFormNearOnSubgroup₂ T v D ζ (CyclicTowerLevel₂ τ k) (e k) (Φ * levelDifferentialForm T D ϱ m u k) 1) (l2 : IsFormNearOnSubgroup₂ T v D ζ (CyclicTowerLevel₂ τ (k + 1)) (e (k + 1)) (Φ' * levelDifferentialForm T D ϱ m u (k + 1)) 1) :
    v Φ' ≤ 1 ∧ ∃ ε, v ε < 1 ∧ ∀ r ≤ 1, R ≤ r → v (p * ϱ (k + 1) • levelDifferentialForm T D ϱ m u (k + 1) / ϱ k • levelDifferentialForm T D ϱ m u k - 1) ≤ r → v (ε / levelDifferentialForm T D ϱ m u k) ≤ r → ∀ n,
      v ((fun a => D a / levelDifferentialForm T D ϱ m u (k + 1))^[n] Φ' ^ p - (fun a => D a / levelDifferentialForm T D ϱ m u k)^[n] Φ) ≤ r := by
  obtain ⟨l, c1, l1⟩ := l1
  obtain ⟨l', c2, l2⟩ := l2
  obtain ⟨M, ⟨a1, a2⟩, a3⟩ := ((l1.2.and l2.2).and (g2_ev (absoluteValue_prime_lt_one H) (levelDifferentialForm T D ϱ m u (k + 1)))).exists
  obtain ⟨y', hy'⟩ := ky k M _ l1.1
  obtain ⟨y, hy, y1⟩ := d2_sc H (ky _ M _ l2.1).choose_spec
  have fL := pow_prime_pow_mem_fixedField H hy
  obtain ⟨w, hN, hw⟩ : ∃ w, Km T ζ (l.comp (Subgroup.inclusion (levelSubgroup_succ_le k))) M w ∧ w ^ p ^ M = ∏ i ∈ Finset.range p, T.af (T₀ ^ (i * p ^ k)) (y ^ p ^ M) :=
    ⟨_, isLocalKummerRoot_prod_action H nc (fun d => by rw [MonoidHom.comp_apply, c1, Subgroup.coe_inclusion]) c2 hy, by rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ => (map_pow _ _ _).symm⟩
  have hL := d2_quo H hN (y' := y') ⟨hy'.1, fun d => by rw [MonoidHom.comp_apply, ← hy'.2, Subgroup.coe_inclusion]⟩
  obtain ⟨NL, n1, n2⟩ := prod_action_mem_fixed_near_pow H fL (pow_ne_zero _ hy.1) y1.le hw
  rw [y1, one_pow] at n2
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
  clear e3 e2 hN hy hw
  generalize w / y' = h at hL h0 e1
  generalize y ^ p ^ M = f at y1 fL a2 n1
  generalize w ^ p ^ M = N at e1 NL n1 n2
  have f0 : f ≠ 0 := by rintro rfl; simp at y1
  have N0 : N ≠ 0 := by rintro rfl; simp at n2
  have m0 := d2_m0 H k
  have m1 := d2_m0 H (k + 1)
  have b1 := d2_v3 H k a2.le
  rw [sub_div, mul_div_cancel_right₀ _ m1, div_right_comm, div_eq_mul_inv] at b1
  have b2 := (d2_th H _ f fL).2.trans y1.le
  have b3 : v (D f / levelDifferentialForm T D ϱ m u (k + 1) * f⁻¹) ≤ 1 := st_mul b2 (by simp [y1])
  have b4 := c2_le H.hv b1 H.R1.le b3
  refine ⟨b4, D N / N - Φ * levelDifferentialForm T D ϱ m u k, ?_, fun r r1 r2 r3 r4 n => ?_⟩
  · rw [e1, mul_add, add_sub_assoc]
    refine st_lt H.hv ?_ a1
    rw [show p ^ M * (D h / h) = D h / levelDifferentialForm T D ϱ m u (k + 1) / h * (p ^ M * levelDifferentialForm T D ϱ m u (k + 1)) by field_simp]
    exact abv_mul_lt_one (abv_div_le_of_le_mul zero_le_one ((d2_th H _ h hL).2.trans_eq (one_mul _).symm)) a3
  have rp := r2
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply]
    rw [sub_div, mul_div_cancel_right₀ _ m0, div_right_comm, div_eq_mul_inv] at r4
    refine c2_tr H.hv ((st_pow H.hv b4 b3 p).trans ((v.map_sub _ _).trans_le (b1.trans rp))) (c2_tr H.hv ?_ r4)
    rw [mul_pow]
    refine val_mul_sub_mul_le H.hv (d2_f1 H k r1 rp r3 fL y1.le NL (n1.trans r2)) ?_ (st_p1 b2 p) (by simp [n2])
    rw [inv_pow, inv_sub_inv (pow_ne_zero _ f0) N0, map_div₀, map_mul, map_pow, y1, n2, one_pow, one_mul, div_one, v.map_sub]
    exact n1.trans r2
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact d2_f1 H k r1 rp r3 (iterate_derivation_div_mem_fixed_le H _ n f2).1 ((iterate_derivation_div_mem_fixed_le H _ n f2).2.trans b4) (iterate_derivation_div_mem_fixed_le H _ n f1).1 ih
end
theorem d2_of : AllLocalLayersSmooth → LocalKummerFormExists → LocalDiscPointsLemma → LocalSheetsOfOneRadius → LocalPoleRemovalLemma → LocalKummerRootsExist → LocalDiscEquivariance → C2 → D2 := by
  intro _ _ _ _ _ ky _ c2 p hp Y T v D x ζ O hv hc sm dx iv inn hz ϱ τ T₀ m q1 q2 q3 mL m1 ld t1 u φ b m' e n b0 nc mL' l0 hu
  have p0 := hp.1.ne_zero
  have vp : v p = (p : ℝ)⁻¹ := (s0_nat hc p).trans Padic.norm_p
  have pp : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.1.pos)
  have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.1.one_lt)
  obtain ⟨R, R0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ R ^ p = (p : ℝ)⁻¹ := ⟨_, Real.rpow_nonneg pp.le _, Real.rpow_inv_natCast_pow pp.le p0⟩
  replace q2' := q2.trans (pow_le_pow_of_le_one (norm_nonneg _) q1 (Nat.le_self_pow two_ne_zero p))
  have r0 : 0 < ‖ϱ 0‖ := (norm_nonneg _).lt_of_ne fun o => by rw [← o, zero_pow p0] at q2'; exact q2'.not_gt pp
  have r1 : ∀ k, ‖ϱ 0‖ ≤ ‖ϱ k‖ ∧ ‖ϱ k‖ ≤ 1 := fun k => by
    induction k with
    | zero => exact ⟨le_rfl, q1⟩
    | succ k i =>
      rw [← (q3 k).1, norm_pow] at i
      have := (pow_le_one_iff_of_nonneg (norm_nonneg _) p0).1 i.2
      exact ⟨i.1.trans (pow_le_of_le_one (norm_nonneg _) this p0), this⟩
  have z1 := (g2_nz (show IsPrimitiveRoot (ζ 1) p by simpa only [pow_one] using (hz 1).1)).1
  have z2 : ‖ζ 1 - 1‖ ^ p ≤ (p : ℝ)⁻¹ * ‖ζ 1 - 1‖ := by
    have := st_bin (p := p) hv v.map_one.le ((hc (ζ 1 - 1)).trans_le z1.le)
    rwa [vp, hc, ← map_one (algebraMap (Qb p) T.KK), ← map_add, ← map_pow, ← map_pow, ← map_pow, ← map_add, ← map_sub, hc, add_sub_cancel, (pow_one p ▸ (hz 1).1.1 :), one_pow, sub_add_cancel_left, norm_neg, norm_pow] at this
  have z3 : ‖ζ 1 - 1‖ ≤ ‖ϱ 0‖ := le_of_pow_le_pow_left₀ p0 (norm_nonneg _) (z2.trans ((mul_le_of_le_one_right pp.le z1.le).trans q2'))
  have H : d2H T v D x ζ ϱ τ T₀ m u R := ⟨hv, hc, hz, iv, sm, dx, mL, m1, ld, t1, fun k => (q3 k).1, r0, r1, R0, lt_of_pow_lt_pow_left₀ p zero_le_one (by rwa [hR, one_pow]),
    le_of_pow_le_pow_left₀ p0 (mul_nonneg R0 r0.le) (by
      rw [vp, mul_pow, hR]
      exact (pow_le_pow_of_le_one pp.le p1.le hp.1.two_le).trans ((sq _).trans_le (mul_le_mul_of_nonneg_left q2' pp.le))),
    fun k => le_of_pow_le_pow_left₀ p0 R0 (by
      rw [norm_div, div_pow, ← norm_pow (ϱ _), (q3 k).1, hR, div_le_iff₀ (r0.trans_le (r1 k).1)]
      exact z2.trans (mul_le_mul_of_nonneg_left (z3.trans (r1 k).1) pp.le)),
    fun k => ⟨(hu _ k.succ_ne_zero).1, (hu _ k.succ_ne_zero).2.2.1⟩, fun k => by
      obtain ⟨a1, a2, a3, -⟩ := hu _ k.succ_ne_zero
      refine (c2 p Y T v D x ζ O hv hc sm dx iv inn hz ϱ τ T₀ m q1 q2 q3 mL m1 ld t1 _ _ k.succ_ne_zero a1 a2 a3).imp_right fun h a o => ?_
      have := h a o k k.lt_succ_self
      rwa [dh_succ_eq_derivation_div_levelForm (m := m), show k.succ - k = 1 by omega] at this⟩
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b0
  have ky' : ∀ k M (l : CyclicTowerLevel₂ τ k →* Multiplicative ℤ_[p]), Continuous l → ∃ y, Km T ζ l M y := fun k M => (ky p Y T v D x ζ ⟨_, d2_op H k⟩ hv hc sm dx iv inn hz M).1
  have l1 : ∀ k, IsFormNearOnSubgroup₂ T v D ζ (CyclicTowerLevel₂ τ (k + 1)) (e (k + 1)) (φ (k + 1) * levelDifferentialForm T D ϱ m u (k + 1)) 1 := fun k => by rw [levelDifferentialForm_succ, ← mul_div_assoc]; exact (hu _ k.succ_ne_zero).2.2.2.2
  have l2 := fun k : ℕ => (hu _ k.succ_ne_zero).2.2.2.1
  have m0 : m ≠ 0 := d2_m0 H 0
  have w0 : ∀ k, ϱ k • levelDifferentialForm T D ϱ m u k ≠ 0 := fun k => smul_ne_zero (norm_pos_iff.1 (r0.trans_le (r1 k).1)) (d2_m0 H k)
  obtain ⟨v1, ε, ε1, h0⟩ := iterate_derivation_div_pow_sub_le H ky' nc 0 (Φ := m' / m) (d2_o0 (τ := τ) ▸ div_mem mL' mL) (l2 0) (by rw [show levelDifferentialForm T D ϱ m u 0 = m from rfl, div_mul_cancel₀ m' m0]; exact l0) (l1 0)
  have hs := fun k => iterate_derivation_div_pow_sub_le H ky' nc (k + 1) (l2 k) (l2 _) (l1 k) (l1 _)
  let A : ℕ → T.KK := fun k => (fun a => D a / levelDifferentialForm T D ϱ m u (k + 1))^[n] (φ (k + 1))
  have vφ : ∀ k, v (φ (k + 1)) ≤ 1 := fun k => by cases k; exacts [v1, (hs _).1]
  have vA : ∀ k, v (A k) ≤ 1 := fun k => (iterate_derivation_div_mem_fixed_le H _ n (l2 k)).2.trans (vφ k)
  have k1 : ∀ j t, v (A (j + t) ^ p ^ t - A j) ≤ R := fun j t => by
    induction t with
    | zero => simpa using R0
    | succ t ih =>
      obtain ⟨-, ε, ε1, h⟩ := hs (j + t)
      rw [pow_succ', pow_mul]
      refine c2_tr hv ((st_pow hv (st_p1 (vA _) p) (vA _) _).trans (h _ H.R1.le le_rfl ?_ (d2_v3 H _ ε1.le) n)) ih
      have e := d2_rel H (j + t) 1
      rw [pow_one] at e
      rw [div_sub_one (w0 _)]
      exact abv_div_le_of_le_mul R0 (e.trans (d2_v2 H _))
  refine ⟨vφ b, ?_, fun j l j0 => ?_⟩
  · have d1 : v (ε / levelDifferentialForm T D ϱ m u 0) < 1 := by rwa [map_div₀, show v (levelDifferentialForm T D ϱ m u 0) = 1 from m1, div_one]
    have d2 : v (p * ϱ (0 + 1) • levelDifferentialForm T D ϱ m u (0 + 1) / ϱ 0 • levelDifferentialForm T D ϱ m u 0 - 1) < 1 := by
      have := levelDifferentialForm_smul_sub_lt H 1
      rw [pow_one] at this
      rw [div_sub_one (w0 _), map_div₀, div_lt_one (v.pos (w0 _))]
      exact this.trans_eq (d2_v0 H).symm
    have r1 := max_lt H.R1 (max_lt d2 d1)
    have := k1 0 b
    rw [zero_add] at this
    rw [dh_succ_eq_derivation_div_levelForm (m := m), pow_succ, pow_mul]
    exact st_tr hv (((st_pow hv (st_p1 (vA b) _) (vA 0) p).trans this).trans_lt H.R1)
      ((h0 _ r1.le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)) n).trans_lt r1)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j0
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_succ_iff.1 l)
    rw [dh_succ_eq_derivation_div_levelForm (m := m), dh_succ_eq_derivation_div_levelForm (m := m), show (j + t).succ - j.succ = t by omega, ← hR]
    exact pow_le_pow_left₀ (v.nonneg _) (k1 j t) p
end ProPGrothendieck.CurveTowers.T.L
