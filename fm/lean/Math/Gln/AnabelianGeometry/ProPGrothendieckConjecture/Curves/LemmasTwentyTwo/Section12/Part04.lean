import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part43

noncomputable section
namespace ProPGrothendieck.CurveTowers.V.L
open ProPGrothendieck.CurveTowers.T.L hiding IsCircleCoordinate ForAllCyclicTowersWithFamily GenusOneLevelParameterLemma D5 D8 GenusOneCoreLemma C2
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.C (c2_tr c2_ad val_mul_sub_mul_le c2_le exists_val_eq_norm_of_mem val_pow_card_sub_prod_le)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : LocalGaloisTower (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {ζ ϱ : ℕ → Qb p} {τ : Y.Q →* Multiplicative ℤ_[p]} {T₀ : Y.Q} {m : T.KK} {u : ℕ → T.KK} {R : ℝ}
  (H : d2H T v D x ζ ϱ τ T₀ m u R)
include H
theorem abs_iterate_levelDifferentialForm_pow_sub_le {ρ : ℝ} (ρ0 : 0 < ρ) (ky : ∀ k M (l : CyclicTowerLevel₂ τ k →* Multiplicative ℤ_[p]), Continuous l → ∃ y, Km T ζ l M y) {e : ℕ → Y.Q → ℤ_[p]} (nc : IsNormCompatibleFamily τ T₀ e) (k : ℕ) {Φ Φ' : T.KK}
    (f1 : Φ ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k)) (f2 : Φ' ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ (k + 1))) (l1 : IsFormNearOnSubgroup₂ T v D ζ (CyclicTowerLevel₂ τ k) (e k) (Φ * levelDifferentialForm T D ϱ m u k) ρ) (l2 : IsFormNearOnSubgroup₂ T v D ζ (CyclicTowerLevel₂ τ (k + 1)) (e (k + 1)) (Φ' * levelDifferentialForm T D ϱ m u (k + 1)) 1) :
    v Φ' ≤ 1 ∧ ∃ ε, v ε < ρ ∧ ∀ r ≤ 1, R ≤ r → v (p * ϱ (k + 1) • levelDifferentialForm T D ϱ m u (k + 1) / ϱ k • levelDifferentialForm T D ϱ m u k - 1) ≤ r → v (ε / levelDifferentialForm T D ϱ m u k) ≤ r → ∀ n,
      v ((fun a => D a / levelDifferentialForm T D ϱ m u (k + 1))^[n] Φ' ^ p - (fun a => D a / levelDifferentialForm T D ϱ m u k)^[n] Φ) ≤ r := by
  obtain ⟨l, c1, l1⟩ := l1
  obtain ⟨l', c2, l2⟩ := l2
  obtain ⟨M, ⟨a1, a2⟩, a3, a4⟩ := ((l1.2.and l2.2).and ((g2_ev (absoluteValue_prime_lt_one H) (levelDifferentialForm T D ϱ m u (k + 1))).and (((tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg _) (absoluteValue_prime_lt_one H)).mul_const (v (levelDifferentialForm T D ϱ m u (k + 1)))).eventually (gt_mem_nhds (by rwa [zero_mul]))))).exists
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
    rw [map_mul, map_mul, map_pow]
    exact (mul_le_of_le_one_left (by positivity) (abv_div_le_of_le_mul zero_le_one ((d2_th H _ h hL).2.trans_eq (one_mul _).symm))).trans_lt a4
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
theorem iterate_derivation_div_add_smul {k F : Type} [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (μ ψ : F) (a c : k) (n : ℕ) : (fun a => D a / μ)^[n + 1] (algebraMap _ _ a + c • ψ) = c • (fun a => D a / μ)^[n + 1] ψ := by
  induction n with
  | zero => simp [smul_div_assoc]
  | succ n i => rw [Function.iterate_succ_apply', i, Function.iterate_succ_apply' _ (n + 1), D.map_smul, smul_div_assoc]
theorem d1_of (ku : T.L.LocalKummerFormExists) (ky : LocalKummerRootsExist) (c2 : T.L.C2) : D1 := by
  rintro p hp Y T v D x ζ O hv hc sm dx iv inn hz ϱ τ T₀ _ q1 q2 q3 - vS' ld' t1 S e w rfl ⟨-, SL, vS, -, nc, ⟨q4, m, mL, m', mL', a, c, ρ, a1, c1, ρ1, ld₀, l0, ap⟩, -⟩
  have mo : ∀ {i j}, i ≤ j → ‖ϱ 0‖ ^ j ≤ ‖ϱ 0‖ ^ i := pow_le_pow_of_le_one (norm_nonneg _) q1
  have ρ2 : ρ ≤ ‖ϱ 0‖ := ρ1.le.trans ((mo (by omega)).trans_eq (pow_one _))
  have kt := fun n => (ky p Y T v D x ζ ⊤ hv hc sm dx iv inn hz n).1 _ ld₀.1
  have ld : IsLocalLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) (ϱ 0 • m) ‖ϱ 0‖ := ⟨ld₀.1, ld₀.2.mono fun _ o y k => (o y k).trans_le ρ2⟩
  have ρ0 : 0 < ρ := by simpa using isLocalLeadApproximation_unique hv kt ld₀ ld₀ le_rfl
  have m2 := isLocalLeadApproximation_unique hv kt ld ld' le_rfl
  rw [← smul_sub, absoluteValue_smul_field hc, mul_lt_iff_lt_one_right (ρ0.trans_le ρ2)] at m2
  have m1 : v m = 1 := (d2_eq hv (m2.trans_eq vS'.symm)).trans vS'
  have n2 : ‖(2 : Qb p)‖ = 1 := by exact_mod_cast AbsoluteGenusZero.padicAlgCl_norm_natCast_eq_one (p := p) (n := 2) (mt (Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).1 Y.odd)
  refine ⟨⟨m', mL', l0.imp fun _ o => ⟨o.1, o.2.1, o.2.2.mono fun _ o y k => (o y k).trans_le (ρ2.trans q1)⟩⟩, c * 2, by simp [c1, n2], fun u φ hu b b0 => ?_⟩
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
  obtain ⟨v1, ε, ε1, h0⟩ := abs_iterate_levelDifferentialForm_pow_sub_le H ρ0 ky' nc 0 (Φ := m' / m) (d2_o0 (τ := τ) ▸ div_mem mL' mL) (l2 0) (by rw [show levelDifferentialForm T D ϱ m u 0 = m from rfl, div_mul_cancel₀ m' m0]; exact l0) (l1 0)
  have hs := fun k => iterate_derivation_div_pow_sub_le H ky' nc (k + 1) (l2 k) (l2 _) (l1 k) (l1 _)
  let A : ℕ → ℕ → T.KK := fun n k => (fun a => D a / levelDifferentialForm T D ϱ m u (k + 1))^[n] (φ (k + 1))
  have vφ : ∀ k, v (φ (k + 1)) ≤ 1 := fun k => by cases k; exacts [v1, (hs _).1]
  have vA : ∀ n k, v (A n k) ≤ 1 := fun n k => (iterate_derivation_div_mem_fixed_le H _ n (l2 k)).2.trans (vφ k)
  have k1 : ∀ n j t, v (A n (j + t) ^ p ^ t - A n j) ≤ R := fun n j t => by
    induction t with
    | zero => simpa using R0
    | succ t ih =>
      obtain ⟨-, ε, ε1, h⟩ := hs (j + t)
      rw [pow_succ', pow_mul]
      refine c2_tr hv ((st_pow hv (st_p1 (vA _ _) p) (vA _ _) _).trans (h _ H.R1.le le_rfl ?_ (d2_v3 H _ ε1.le) n)) ih
      have e := d2_rel H (j + t) 1
      rw [pow_one] at e
      rw [div_sub_one (w0 _)]
      exact abv_div_le_of_le_mul R0 (e.trans (d2_v2 H _))
  have R3 : R < ‖ϱ 0‖ ^ 3 := lt_of_pow_lt_pow_left₀ p (by positivity) (by rwa [hR, ← pow_mul])
  have d1 : v (ε / levelDifferentialForm T D ϱ m u 0) < ‖ϱ 0‖ ^ 3 := by rw [map_div₀, show v (levelDifferentialForm T D ϱ m u 0) = 1 from m1, div_one]; exact (ε1.trans ρ1).trans_le (mo (by omega))
  have d2 : v (p * ϱ (0 + 1) • levelDifferentialForm T D ϱ m u (0 + 1) / ϱ 0 • levelDifferentialForm T D ϱ m u 0 - 1) < ‖ϱ 0‖ ^ 3 := by
    have := isLocalLeadApproximation_unique hv kt ((ku p Y T v D x ζ ⊤ hv hc sm dx iv inn hz _ x 1 ld.1 sm).2 (‖ϱ 0‖ ^ 4) _ (hu 1 one_ne_zero).1 (by rw [dx, mul_one, pow_one, vp]; exact q4.trans_le (mo (by have := hp.1.two_le; omega)))) ld₀ ρ1.le
    rw [pow_one, mul_div_assoc] at this
    rw [div_sub_one (w0 _), map_div₀, div_lt_iff₀ (v.pos (w0 _)), ← logDeriv_levelRoot_succ, show v (ϱ 0 • levelDifferentialForm T D ϱ m u 0) = _ from d2_v0 H, ← pow_succ]
    exact this
  have r3 := max_lt R3 (max_lt d2 d1)
  have E : ∀ n, v (A n b ^ p ^ (b + 1) - (fun a => D a / m)^[n] (m' / m)) < ‖ϱ 0‖ ^ 3 := fun n => by
    have := k1 n 0 b
    rw [zero_add] at this
    rw [pow_succ p, pow_mul]
    exact lt_of_eq_of_lt (congrArg v (sub_add_sub_cancel _ _ _).symm) <| st_lt hv (((st_pow hv (st_p1 (vA n b) _) (vA n 0) p).trans this).trans_lt R3) ((h0 _ (r3.le.trans (mo (Nat.zero_le _))) (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)) n).trans_lt r3)
  obtain ⟨a', rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (pow_pos hp.1.pos (b + 1))
  have a2 : ‖a'‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 (norm_pow a' _ ▸ a1)
  have z0 : ∀ k, ϱ k ^ 3 ≠ 0 := fun k => pow_ne_zero _ (norm_pos_iff.1 (r0.trans_le (r1 k).1))
  have zp : (ϱ (b + 1) ^ 3) ^ p ^ (b + 1) = ϱ 0 ^ 3 := by rw [pow_right_comm, ← C.pow_prime_pow_add_of_compatible_roots (fun n => (q3 n).1) 0 (b + 1), zero_add]
  obtain ⟨ψ, eψ⟩ : ∃ ψ, φ (b + 1) = algebraMap _ _ a' + ϱ (b + 1) ^ 3 • ψ := ⟨(ϱ (b + 1) ^ 3)⁻¹ • (φ (b + 1) - algebraMap _ _ a'), by rw [smul_inv_smul₀ (z0 _), add_sub_cancel]⟩
  obtain ⟨G, GM, eG⟩ : ∃ G ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ 0), m' / m = algebraMap _ _ (a' ^ p ^ (b + 1)) + ϱ 0 ^ 3 • G :=
    ⟨(ϱ 0 ^ 3)⁻¹ • (m' / m - algebraMap _ _ (a' ^ p ^ (b + 1))), d2_o0 (τ := τ) ▸ IntermediateField.smul_mem _ (sub_mem (div_mem mL' mL) (_root_.algebraMap_mem _ _)), by rw [smul_inv_smul₀ (z0 _), add_sub_cancel]⟩
  have sc : ∀ {z}, v (ϱ 0 ^ 3 • z) < ‖ϱ 0‖ ^ 3 → v z < 1 := fun o => by rwa [absoluteValue_smul_field hc, norm_pow, mul_lt_iff_lt_one_right (pow_pos r0 3)] at o
  rw [eG, add_sub_cancel_left, mul_comm c, mul_smul, ← smul_sub] at ap
  replace ap := sc ap
  rw [← d2_o0 (τ := τ)] at SL
  have th : ∀ a ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ 0), D a / m ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ 0) ∧ v (D a / m) ≤ v a := d2_th H 0
  have δ1 : ∀ z, v z = 1 → v ((c * 2) • (z * ((D S - m) / m))) < 1 := fun z o => by rwa [absoluteValue_smul_field hc, map_mul, map_div₀, o, m1, norm_mul, c1, n2, div_one, one_mul, one_mul, one_mul, v.map_sub]
  have g1 : v (D G / m - (c * 2) • S) < 1 := lt_of_eq_of_lt (congrArg v (by simp only [map_sub, D.map_smul, sq, D.leibniz, Algebra.smul_def, map_mul, map_ofNat, D.map_algebraMap, Algebra.algebraMap_self_apply]; field_simp; ring))
    (st_lt hv ((th _ (sub_mem GM (IntermediateField.smul_mem _ (pow_mem SL 2)))).2.trans_lt ap) (δ1 S vS))
  have g2 : v (D (D G / m) / m - (c * 2) • 1) < 1 := lt_of_eq_of_lt (congrArg v (by rw [map_sub, D.map_smul]; simp only [Algebra.smul_def]; field_simp; ring))
    (st_lt hv ((th _ (sub_mem (th G GM).1 (IntermediateField.smul_mem _ SL))).2.trans_lt g1) (δ1 1 v.map_one))
  refine ⟨a', ψ, a2, ?_, eψ, fun n l => ?_⟩
  · have f := nonarchimedean_add_pow_prime_pow_sub_le hv hp.1 (b + 1) (C.val_sub_le_of_le hv (vφ b) ((hc a').trans_le a2)) ((hc a').trans_le a2)
    have : v (ψ ^ p ^ (b + 1) - G) < 1 := sc (lt_of_eq_of_lt (congrArg v (by simp only [A, Function.iterate_zero_apply]; rw [sub_add_cancel, eG, sub_eq_iff_eq_add'.2 eψ, smul_pow, zp, smul_sub, map_pow]; ring)) (abv_sub_lt_of_lt hv (E 0) (f.trans_lt ((absoluteValue_prime_le_bound H).trans_lt R3))))
    exact (pow_le_one_iff_of_nonneg (v.nonneg _) (NeZero.ne (p ^ (b + 1)))).1 ((map_pow v _ _).ge.trans ((congrArg v (by ring)).trans_le (st_le hv (st_lt hv this ap).le ((absoluteValue_smul_field hc c (S ^ 2)).trans (by simp [c1, vS])).le)))
  have := E (n + 1)
  simp only [A] at this
  rw [eψ, eG, iterate_derivation_div_add_smul, iterate_derivation_div_add_smul, smul_pow, zp, ← smul_sub] at this
  rw [dh_succ_eq_derivation_div_levelForm (m := m)]
  refine st_tr hv (sc this) ?_
  interval_cases n
  exacts [by simpa using g1, by simpa using g2]
end ProPGrothendieck.CurveTowers.V.L
