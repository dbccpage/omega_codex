import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part03.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.L
open ProPGrothendieck.CurveTowers
open ProPGrothendieck.CurveTowers.X.L hiding CompleteCircleData D1 ForallTowerCharacterSequences CompleteLevelParameterLemma D5 D8 CompleteCoreLemma
open ProPGrothendieck.CurveTowers.V.L hiding HasLinearLead TwoTowerAuxiliaryStatement C2 HyperellipticCircleData Q0 Q1 D1 ForAllTwoTowerFamilies HyperellipticLevelParameterLemma D5 D8 HyperellipticCoreLemma
open ProPGrothendieck.CurveTowers.T.L hiding IsCircleCoordinate ForAllCyclicTowersWithFamily GenusOneLevelParameterLemma D5 D8 GenusOneCoreLemma C2 LocalSheetsToOrbit LocalDiscAuxiliaryLemma TM
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.C (c2_tr c2_ad val_mul_sub_mul_le c2_le exists_val_eq_norm_of_mem val_pow_card_sub_prod_le)
open AbsoluteGrothendieck.L0 (Qb)
theorem t1_d1 (ku : T.L.LocalKummerFormExists) (ky : LocalKummerRootsExist) (c2 : T.L.C2) : D1 := by
  rintro p hp Y T v D x ζ O hv hc sm dx iv inn hz ϱ τ T₀ _ q1 q2 q3 DL vS' ld' t1 S e 𝓃 rfl ⟨q0, SL, vS, -, nc, ⟨n2, -, q4⟩, c, c1, l0⟩
  have mo : ∀ {i j}, i ≤ j → ‖ϱ 0‖ ^ j ≤ ‖ϱ 0‖ ^ i := pow_le_pow_of_le_one (norm_nonneg _) q1
  have p2 := hp.1.two_le
  have ϱ0 : ϱ 0 ≠ 0 := fun o => q4.not_ge (by rw [o, norm_zero, zero_pow (by positivity)]; positivity)
  have kt := fun n => (ky p Y T v D x ζ ⊤ hv hc sm dx iv inn hz n).1 _ ld'.1
  have K := fun y o => (ku p Y T v D x ζ ⊤ hv hc sm dx iv inn hz _ x 1 ld'.1 sm).2 (‖ϱ 0‖ ^ (𝓃 + 2)) y o (by rw [dx, mul_one, pow_one, absoluteValue_prime_eq_inv₂ hc]; exact q4.trans_le (mo (by nlinarith)))
  obtain ⟨m, mL, ld₀⟩ : ∃ m ∈ fx (Qb p) T.af ⊤, IsLocalLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) (ϱ 0 • m) (‖ϱ 0‖ ^ (𝓃 + 2)) := by
    obtain ⟨y, o⟩ := kt 1
    have : y ^ p ^ 1 ∈ fx (Qb p) T.af ⊤ := (d2_mem T _ _).2 fun d i => by rw [map_pow, show T.af d y = _ from o.2 ⟨d, i⟩, smul_pow, pow_right_comm, (hz 1).1.pow_eq_one, one_pow, one_smul]
    exact ⟨_, IntermediateField.smul_mem _ (x := (ϱ 0)⁻¹) (div_mem (sm.2.2.2.2 _ this).1 this), by rw [smul_inv_smul₀ ϱ0, g2_dp D o.1, Nat.cast_pow, ← mul_div_assoc]; exact K y o⟩
  have ld : IsLocalLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) (ϱ 0 • m) ‖ϱ 0‖ := ⟨ld₀.1, ld₀.2.mono fun _ o y k => (o y k).trans_le ((mo (by omega)).trans_eq (pow_one _))⟩
  have ρ0 := pow_pos (norm_pos_iff.2 ϱ0) (𝓃 + 1)
  have m2 := isLocalLeadApproximation_unique hv kt ld ld' le_rfl
  rw [← smul_sub, absoluteValue_smul_field hc, mul_lt_iff_lt_one_right (norm_pos_iff.2 ϱ0)] at m2
  have m1 : v m = 1 := (d2_eq hv (m2.trans_eq vS'.symm)).trans vS'
  have mL' := mul_mem (IntermediateField.smul_mem _ (x := c * ϱ 0 ^ (𝓃 + 1)) (pow_mem SL 𝓃)) DL
  generalize hm' : (c * ϱ 0 ^ (𝓃 + 1)) • S ^ 𝓃 * D S = m' at l0 mL'
  refine ⟨⟨m', mL', l0.imp fun _ o => ⟨o.1, o.2.1, o.2.2.mono fun _ o y k => (o y k).trans_le ((mo (Nat.zero_le _)).trans_eq (pow_zero _))⟩⟩, c, c1, fun u φ hu b b0 => ?_⟩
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
  have R4 : R < ‖ϱ 0‖ ^ (p + 𝓃) := lt_of_pow_lt_pow_left₀ p (by positivity) (by rwa [hR, ← pow_mul, mul_comm])
  have R3 := R4.trans_le (mo (show 𝓃 + 1 ≤ _ by omega))
  have d1 : v (ε / levelDifferentialForm T D ϱ m u 0) < ‖ϱ 0‖ ^ (𝓃 + 1) := by rw [map_div₀, show v (levelDifferentialForm T D ϱ m u 0) = 1 from m1, div_one]; exact ε1
  have d2 : v (p * ϱ (0 + 1) • levelDifferentialForm T D ϱ m u (0 + 1) / ϱ 0 • levelDifferentialForm T D ϱ m u 0 - 1) < ‖ϱ 0‖ ^ (𝓃 + 1) := by
    have := isLocalLeadApproximation_unique hv kt (K _ (hu 1 one_ne_zero).1) ld₀ le_rfl
    rw [pow_one, mul_div_assoc] at this
    rw [div_sub_one (w0 _), map_div₀, div_lt_iff₀ (v.pos (w0 _)), ← logDeriv_levelRoot_succ, show v (ϱ 0 • levelDifferentialForm T D ϱ m u 0) = _ from d2_v0 H, ← pow_succ]
    exact this
  have r3 := max_lt R3 (max_lt d2 d1)
  have E : ∀ n, v (A n b ^ p ^ (b + 1) - (fun a => D a / m)^[n] (m' / m)) < ‖ϱ 0‖ ^ (𝓃 + 1) := fun n => by
    have := k1 n 0 b
    rw [zero_add] at this
    rw [pow_succ p, pow_mul]
    exact lt_of_eq_of_lt (congrArg v (sub_add_sub_cancel _ _ _).symm) <| st_lt hv (((st_pow hv (st_p1 (vA n b) _) (vA n 0) p).trans this).trans_lt R3) ((h0 _ (r3.le.trans (mo (Nat.zero_le _))) (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)) n).trans_lt r3)
  have z0 : ϱ (b + 1) ≠ 0 := norm_pos_iff.1 (r0.trans_le (r1 _).1)
  have zp : ϱ (b + 1) ^ p ^ (b + 1) = ϱ 0 := by rw [← C.pow_prime_pow_add_of_compatible_roots (fun n => (q3 n).1) 0 (b + 1), zero_add]
  have z4 : ‖ϱ (b + 1)‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 (by rwa [← norm_pow, zp])
  obtain ⟨ψ, eψ⟩ : ∃ ψ, φ (b + 1) = ϱ (b + 1) ^ (𝓃 + 1) • ψ := ⟨_, (smul_inv_smul₀ (pow_ne_zero _ z0) _).symm⟩
  have it : ∀ μ (a : Qb p) z n, (fun a => D a / μ)^[n] (a • z) = a • (fun a => D a / μ)^[n] z := fun μ a z n => by cases n; exacts [rfl, by simpa using iterate_derivation_div_add_smul D μ z 0 a _]
  replace E : ∀ n, v ((fun a => D a / levelDifferentialForm T D ϱ m u (b + 1))^[n] ψ ^ p ^ (b + 1) - (fun a => D a / m)^[n] (c • S ^ 𝓃 * (D S / m))) < 1 := fun n => by
    have := E n
    simp only [A] at this
    rwa [eψ, ← hm', mul_comm c, mul_smul, smul_mul_assoc, smul_div_assoc, mul_div_assoc, it, it, smul_pow, pow_right_comm, zp, ← smul_sub, absoluteValue_smul_field hc, norm_pow, mul_lt_iff_lt_one_right ρ0] at this
  rw [← d2_o0 (τ := τ)] at SL DL mL
  have th : ∀ a ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ 0), D a / m ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ 0) ∧ v (D a / m) ≤ v a := d2_th H 0
  have δ1 : ∀ (a : Qb p) i, ‖a‖ ≤ 1 → v (a • S ^ i * (D S / m) - a • S ^ i) < 1 := fun a i o => by
    rw [← mul_sub_one, map_mul, absoluteValue_smul_field hc, map_pow, vS, one_pow, mul_one, div_sub_one m0, map_div₀, m1, div_one, v.map_sub]; exact (mul_le_of_le_one_left (v.nonneg _) o).trans_lt m2
  have g0 := st_tr hv (E 0) (δ1 c 𝓃 c1.le)
  have vψ : v ψ ≤ 1 := (pow_le_one_iff_of_nonneg (v.nonneg _) (NeZero.ne _)).1 ((map_pow v _ _).ge.trans (by simpa only [sub_add_cancel, Function.iterate_zero_apply] using st_le hv g0.le ((absoluteValue_smul_field hc c (S ^ 𝓃)).trans (by simp [c1, vS])).le))
  obtain ⟨l, -, l3⟩ := l1 b
  obtain ⟨M, a2⟩ := l3.2.exists
  obtain ⟨y, hy, y1⟩ := d2_sc H (ky' _ M _ l3.1).choose_spec
  have fL := pow_prime_pow_mem_fixedField H hy
  replace a2 := d2_v3 H b (a2 _ hy).le
  have μ0 := d2_m0 H (b + 1)
  rw [mul_div_assoc, ← Nat.cast_pow, ← g2_dp D hy.1, sub_div, mul_div_cancel_right₀ _ μ0, v.map_sub] at a2
  generalize y ^ p ^ M = f at y1 fL a2
  have sm' := (H.c2 b).1
  have lt : ∀ i ≤ p + 𝓃, R < ‖ϱ (b + 1)‖ ^ i := fun i o => R4.trans_le ((mo o).trans (pow_le_pow_left₀ r0.le (r1 _).1 i))
  obtain ⟨g, gL, -, g2⟩ := exists_pth_power_approx_of_small_derivative hv hc Y.odd sm' fL y1.le ((absoluteValue_prime_le_bound H).trans (lt (𝓃 + 1) (by omega)).le) (by
    have := C.val_sub_le_of_le hv ((congrArg v eψ).trans_le ((absoluteValue_smul_field hc _ _).trans_le ((mul_le_of_le_one_right (norm_nonneg _) vψ).trans_eq (norm_pow _ _)))) (a2.trans (lt _ (by omega)).le)
    rwa [sub_sub_cancel, levelDifferentialForm_succ, map_div₀, map_div₀, map_div₀, y1, show v (levelRoot₂ T ϱ u (b + 1)) = 1 from (hu _ b.succ_ne_zero).2.2.1, div_one, div_one, ← map_div₀] at this)
  have ρ1 := pow_lt_one₀ (norm_nonneg _) z4 𝓃.succ_ne_zero
  have g3 : v (g ^ p) = 1 := (d2_eq hv ((v.map_sub _ _).trans_lt (g2.trans_lt (ρ1.trans_eq y1.symm)))).trans y1
  have g4 := v.ne_zero_iff.1 (g3 ▸ one_ne_zero)
  have g5 : v (f / g ^ p - 1) ≤ ‖ϱ (b + 1)‖ ^ (𝓃 + 1) := by rwa [div_sub_one g4, map_div₀, g3, div_one]
  obtain ⟨δ, eδ⟩ : ∃ δ : Derivation (Qb p) T.KK T.KK, ∀ a, δ a = D a / levelDifferentialForm T D ϱ m u (b + 1) := ⟨(levelDifferentialForm T D ϱ m u (b + 1))⁻¹ • D, fun a => (div_eq_inv_mul _ _).symm⟩
  have nδ : hasOperatorNormLE v (fx (Qb p) T.af (CyclicTowerLevel₂ τ (b + 1))) δ.toLinearMap 1 := ⟨zero_le_one, fun a o => by rw [one_mul, Derivation.coeFn_coe, eδ]; exact d2_th H _ a o⟩
  have n1 : ‖ϱ (b + 1) ^ (p - 1)‖ ≤ 1 := (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) z4.le)
  have zL := sub_mem (div_mem fL (pow_mem gL p)) (one_mem _)
  have X := (val_iterate_deriv_truncated_log_le hv hc n1 nδ (hasOperatorNormLE_derivation_pow_prime_sub hv hc Y.odd sm' nδ z0 z4.le (by rw [eδ, levelDifferentialForm_succ, div_div_cancel₀ sm'.2.2.2.1]; rfl)) zL (g5.trans_lt ρ1)).trans_lt (max_lt (vp ▸ (absoluteValue_prime_le_bound H).trans_lt (lt _ le_rfl))
    ((pow_le_pow_left₀ (v.nonneg _) g5 p).trans_lt (by rw [← pow_mul]; exact pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.2 z0) z4 (by nlinarith))))
  have Z : v (φ (b + 1) - δ (f / g ^ p - 1) / (1 + (f / g ^ p - 1))) < ‖ϱ (b + 1)‖ ^ (p + 𝓃) := by
    have f0 := v.ne_zero_iff.1 (y1 ▸ one_ne_zero)
    have := derivation_mul_div_mul_eq_add D (div_ne_zero f0 g4) g4
    rw [div_mul_cancel₀ _ g4, g2_dp D (ne_zero_pow p0 g4)] at this
    rw [add_sub_cancel, map_sub δ, δ.map_one_eq_zero, sub_zero, eδ, div_right_comm, eq_sub_of_add_eq this.symm, sub_div, sub_sub_eq_add_sub, add_sub_right_comm, mul_div_assoc, div_right_comm (D g)]
    exact (st_le hv a2 ((v.map_mul _ _).trans_le ((mul_le_of_le_one_right (v.nonneg _) (abv_div_le_of_le_mul zero_le_one ((d2_th H _ g gL).2.trans_eq (one_mul _).symm))).trans (absoluteValue_prime_le_bound H)))).trans_lt (lt _ le_rfl)
  have WL := sub_mem (l2 b) (div_mem (nδ.2 _ zL).1 (add_mem (one_mem _) zL))
  have := st_lt hv X (abv_sub_lt_of_lt hv ((((nδ.pow (p - 1)).2 _ WL).2.trans_eq (by rw [one_pow, one_mul]; rfl)).trans_lt Z) (((absoluteValue_smul_field hc _ _).trans_le (mul_le_of_le_one_left (v.nonneg _) n1)).trans_lt Z))
  rw [dh_succ_eq_derivation_div_levelForm (m := m)]
  refine ⟨ψ, _, vψ, eψ, (smul_inv_smul₀ (pow_ne_zero _ z0) _).symm, ?_, fun n l => ?_⟩
  · rw [← inv_smul_smul₀ (pow_ne_zero (p + 𝓃) z0) ψ, ← smul_sub, absoluteValue_smul_field hc, norm_inv, norm_pow, inv_mul_lt_one₀ (by positivity), show p + 𝓃 = p - 1 + (𝓃 + 1) by omega, pow_add (ϱ _), mul_smul, ← eψ, ← funext eδ, show p - 1 + (𝓃 + 1) = p + 𝓃 by omega]
    refine lt_of_eq_of_lt (congrArg v ?_) this
    rw [map_sub (_ ^ _), smul_sub, Module.End.pow_apply _ _ (φ _)]; simp only [Derivation.coeFn_coe]; ring
  interval_cases n
  · simpa using g0
  refine st_tr hv (E 1) (lt_of_eq_of_lt (congrArg v ?_) (st_lt hv ((th _ (sub_mem (mul_mem (IntermediateField.smul_mem _ (pow_mem SL 𝓃)) (div_mem DL mL)) (IntermediateField.smul_mem _ (pow_mem SL 𝓃)))).2.trans_lt (δ1 c 𝓃 c1.le))
    (δ1 (c * 𝓃 ^ 1) (𝓃 - 1) (by rw [norm_mul, c1, one_mul, pow_one]; exact IsUltrametricDist.norm_natCast_le_one _ _))))
  rw [map_sub D, D.map_smul, D.leibniz_pow]; simp only [Function.iterate_one, Algebra.smul_def, map_mul, map_pow, map_natCast, Algebra.algebraMap_self_apply, eq_natCast]; ring
end ProPGrothendieck.MotivicMarkedExtensions.T1.L
