import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open IntermediateField Finset ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.C (discRadiusOfRootOfUnity discRadiusOfRootOfUnity_spec)
theorem c7_of (_ : AllLocalLayersSmooth) (_ : LocalKummerFormExists) (pt : LocalDiscPointsLemma) (_ : LocalSheetsOfOneRadius) (_ : LocalPoleRemovalLemma) (_ : LocalKummerRootsExist) (_ : LocalDiscEquivariance) (c2 : C2) (c3 : C3) : C7 := by
  intro p hp Y T v D x ζ O na vc sx dx vi iv z ϱ τ T₀ m r0 r1 r2 mx vm ld τ1 W s co wm P k j u ε kj uk hε ⟨a, aI, aτ, aε⟩
  have pp := hp.out
  obtain ⟨-, -, p3, -⟩ := pt p Y T v D x ζ O na vc sx dx vi iv z W s co
  obtain ⟨vw, H, un⟩ := disc_of_level_regularAtPlacesSubring pt c2 c3 p Y T v D x ζ O na vc sx dx vi iv z ϱ τ T₀ m r0 r1 r2 mx vm ld τ1 W s co wm j u _ uk rfl
  obtain ⟨u1, -, u2, -⟩ := ((c3 p Y T v D x ζ O na vc sx dx vi iv z ϱ τ T₀ m r0 r1 r2 mx vm ld τ1 W s co wm).2 j uk.1).2 u uk
  replace c2 := c2 p Y T v D x ζ O na vc sx dx vi iv z ϱ τ T₀ m r0 r1 r2 mx vm ld τ1
  have ρ := compatible_roots_ne_zero_norm_bounds r0 r1 fun k => (r2 k).1
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  have nu := fun i => norm_prime_div_mul_pow_le_discRadius Y.odd z1 (norm_pos_iff.2 (ρ i).1) (ρ i).2.2
  have vp : v p = ‖(p : Qb p)‖ := by rw [← vc, map_natCast (algebraMap (Qb p) T.KK)]
  have mJ : ∀ {i i'}, i ≤ i' → CyclicTowerLevel₂ τ i' ≤ CyclicTowerLevel₂ τ i := fun l _ n => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ l) n
  have hL : ∀ {i a}, a ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ i) ↔ ∀ d ∈ CyclicTowerLevel₂ τ i, T.af d a = a := padicTower_mem_fixedField_iff T _ _
  have kw := uk.2.1
  obtain ⟨w, hw⟩ : ∃ w, w = 1 + ϱ j • (u - 1) := ⟨_, rfl⟩
  rw [← hw] at vw kw
  have kp : ∀ i e, i + e = j → Km T ζ (τ.comp (⊤ : Subgroup _).subtype) i (w ^ p ^ e) := fun i e o => ⟨pow_ne_zero _ kw.1, fun d => by
    have : ∀ e, ζ (i + e) ^ p ^ e = ζ i := fun e => by
      induction e with
      | zero => simp
      | succ e ih => rw [pow_succ', pow_mul, ← add_assoc, (z _).2, ih]
    rw [map_pow, kw.2, smul_pow, pow_right_comm, ← o, this, pow_appr_eq_pow_of_toZModPow_eq (z i).1.pow_eq_one ((PadicInt.cast_toZModPow i _ (Nat.le_add_right i e) _).symm.trans (ZMod.cast_natCast (pow_dvd_pow _ (Nat.le_add_right i e)) _))]⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → ℕ → T.KK, ∀ i e, U i e = 1 + (ϱ i)⁻¹ • (w ^ p ^ e - 1) := ⟨_, fun _ _ => rfl⟩
  have U1 : ∀ i e, 1 + ϱ i • (U i e - 1) = w ^ p ^ e := fun i e => by rw [hU, add_sub_cancel_left, smul_inv_smul₀ (ρ i).1, add_sub_cancel]
  have U0 : U j 0 = u := by rw [hU, pow_zero, pow_one, hw, add_sub_cancel_left, inv_smul_smul₀ (ρ j).1, add_sub_cancel]
  have dn : ∀ i e, v (U (i + 1) e) ≤ 1 → v (U i (e + 1) - U (i + 1) e ^ p) ≤ ‖(p : Qb p)‖ / ‖ϱ i‖ := fun i e o => by
    have := (abv_sub_pow_and_abv_deriv_le_level_down (D := D) (s := U i (e + 1)) na vc (ρ (i + 1)).1 (ρ _).2.1 o (by rw [U1, (r2 i).1, ← pow_mul, ← pow_succ, hU])).1
    rwa [(r2 i).1, vp] at this
  have vU : ∀ e i, i + e = j → v (U i e) ≤ 1 := fun e => by
    induction e with
    | zero => rintro i rfl; exact (congrArg v U0).trans_le u1.le
    | succ e ih =>
      intro i o
      have := ih (i + 1) (by omega)
      simpa using abv_add_le_of_le_of_le na ((dn i e this).trans (nu i).1.le) ((integralElementsSubring₂ na).pow_mem this p)
  have sm : ∀ i e, i + e = j → IsSmoothWithCoordinate v D (fx (Qb p) T.af (CyclicTowerLevel₂ τ i)) (U i e) := fun i e o => by
    obtain rfl | i0 := eq_or_ne i 0
    swap
    · exact (c2 _ i i0 (U1 i e ▸ kp i e o) (vU e i o) (by rw [U1, map_pow, vw, one_pow])).1
    rw [show CyclicTowerLevel₂ τ 0 = ⊤ from top_unique fun d _ => by simp [CyclicTowerLevel₂]]
    obtain ⟨-, k1, k2⟩ := (s0_holds p _ v D _ Y.odd na vc x sx).2 (U 0 e) (hU 0 e ▸ add_mem (one_mem _) (smul_mem _ (sub_mem ((mem_fixedField_top_iff T _).2 fun d =>
      (section12_lemma11 z (kp 0 e o) ⟨d, trivial⟩).2 (by simp)) (one_mem _))))
    refine k2 ((k1 (vU e 0 o)).2 ?_)
    have dw : D w = ϱ j • D u := by rw [hw, map_add, D.map_smul, map_sub, D.map_one_eq_zero, zero_add, sub_zero]
    rw [zero_add] at o
    rw [map_mul] at u2
    rw [dx, hU, map_add, D.map_smul, map_sub, D.map_one_eq_zero, zero_add, sub_zero, D.leibniz_pow, dw, abv_smul_eq_norm_mul vc, nsmul_eq_mul, smul_eq_mul, map_mul, map_mul, map_pow v w, vw, one_pow, one_mul, abv_smul_eq_norm_mul vc,
      Nat.cast_pow, o, mul_comm ‖ϱ j‖, ← mul_assoc (v _), u2, norm_inv, map_one, inv_mul_cancel₀ (norm_ne_zero_iff.2 (ρ 0).1)]
  have xp : ∀ d ∈ CyclicTowerLevel₂ τ k, d ∈ P → ζ 1 ^ ε d = 1 := fun d n o => (z1.pow_eq_one_iff_dvd _).2 ((hε d ⟨iv d, n⟩).1 o)
  obtain ⟨y₁, y0, y1⟩ := section12_lemma22 T ⟨CyclicTowerLevel₂ τ k, isOpen_padic_level_subgroup ld.1 k⟩ ⟨⟨fun d => ζ 1 ^ ε d, xp 1 (one_mem _) (one_mem _)⟩, fun d d' => show ζ 1 ^ ε (d.1 * d'.1) = ζ 1 ^ ε d * ζ 1 ^ ε d' by
      rw [← pow_add, pow_eq_pow_mod _ z1.pow_eq_one, (hε d ⟨iv _, d.2⟩).2 d' ⟨iv _, d'.2⟩, ← pow_eq_pow_mod _ z1.pow_eq_one]⟩
    (Subgroup.isOpen_mono (H₁ := P.toSubgroup.subgroupOf _) (fun d n => xp d d.2 n) (P.isOpen.preimage continuous_subtype_val))
  have ei : ∀ i, k ≤ i → ∀ E ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ i), (∀ d ∈ CyclicTowerLevel₂ τ i, T.af d (E * y₁) = ζ 1 ^ ε d • (E * y₁)) ∧ (E * y₁) ^ p ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ i) := fun i l E o =>
    have e : ∀ d ∈ CyclicTowerLevel₂ τ i, T.af d (E * y₁) = ζ 1 ^ ε d • (E * y₁) := fun d n => by
      rw [map_mul, hL.1 o d n, ← mul_smul_comm]
      exact congrArg _ (y1 ⟨d, mJ l n⟩)
    ⟨e, pow_mem_fixedField_of_action_eq_root_smul z1.pow_eq_one e⟩
  have yj := (ei j (by omega) 1 (one_mem _)).2
  have yk := (ei k le_rfl 1 (one_mem _)).2
  rw [one_mul] at yj yk
  have k1 := sm j 0 rfl
  rw [U0] at k1
  obtain ⟨c, hc⟩ := exists_smul_absoluteValue_eq_one vc k1 y0 yj
  obtain ⟨E, E1, E2, E3, E4⟩ := un _ y0 yj
  obtain ⟨s0, s1, -⟩ := discRadiusOfRootOfUnity_spec z1
  have ch : ∀ e e', k + e + e' = j → ∃ g ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ (k + e)), ∃ Z ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ (k + e)), (c • y₁) ^ p = g ^ p * (1 + Z) ∧ v g = 1 ∧ v Z ≤ discRadiusOfRootOfUnity (ζ 1) e ^ p := fun e => by
    induction e with
    | zero => exact fun _ _ => ⟨1, one_mem _, _, sub_mem (show (c • y₁) ^ p ∈ _ by rw [smul_pow]; exact smul_mem _ yk) (one_mem _), by simp, map_one _,
        (abv_sub_le_of_le_of_le na (by rw [map_pow, hc, one_pow]) v.map_one.le).trans s0⟩
    | succ e ih =>
      intro e' o
      obtain ⟨g, g1, Z, g2, g3, g4, g5⟩ := ih (e' + 1) (by omega)
      obtain ⟨g', k2, Z', k3, k4, k5, k6⟩ := exists_one_add_eq_pow_mul_one_add na vc Y.odd fixedField_level_le_succ₂ (sm (k + e) (e' + 1) (by omega)) (sm _ _ o).1.1 (vU _ _ o) (dn _ _ (vU _ _ o)) (nu _).1 g2
        (by simpa [hc, g4] using (congrArg v g3).symm) (s1 e).1.le ((nu _).2 e) g5
      exact ⟨_, mul_mem (fixedField_level_le_succ₂ g1) k2, Z', k3, by rw [g3, k4, mul_pow, mul_assoc], by rw [map_mul, g4, k5, mul_one], (s1 e).2.1 ▸ k6⟩
  obtain ⟨e, rfl⟩ : ∃ e, j = k + (e + 2) := ⟨j - k - 2, by omega⟩
  obtain ⟨g₀, g1, G₀, g2, g3, g4, g5⟩ := ch (e + 2) 0 rfl
  obtain ⟨E5, E6⟩ := ei (k + (e + 2)) (by omega) E E1
  have c0 : c ≠ 0 := by rintro rfl; simp at hc
  have e1 : E * y₁ = c⁻¹ • E * c • y₁ := by rw [smul_mul_smul_comm, inv_mul_cancel₀ c0, one_smul]
  have e2 : v (c⁻¹ • E) = 1 := by rwa [e1, map_mul, hc, mul_one] at E3
  have e3 : (E * y₁) ^ p = (c⁻¹ • E * g₀) ^ p * (1 + G₀) := by rw [e1, mul_pow, g3, mul_pow, mul_assoc]
  generalize E * y₁ = y at *
  have y2 := v.ne_zero_iff.1 (E3 ▸ one_ne_zero)
  obtain ⟨g, k2, G, k3, η, k4, k5, rfl | ⟨k6, k7, k8⟩⟩ := kummerNormalForm_holds p _ v D _ Y.odd na vc u _ k1 z1 _ E6 (pow_ne_zero _ y2)
  · have g0 : g ≠ 0 := by rintro rfl; simp [pp.ne_zero, y2] at k4
    have aJ : a ∈ CyclicTowerLevel₂ τ (k + (e + 2)) := by simp [CyclicTowerLevel₂, aτ]
    have := a5_et na (z1.map_of_injective (algebraMap _ T.KK).injective) (by rw [← map_one (algebraMap (Qb p) T.KK), ← map_sub, vc]; exact (norm_sub_one_pos_and_lt_one z1).2) k5 (y := y / g)
      (by rw [div_pow, k4, mul_div_cancel_left₀ _ (pow_ne_zero _ g0), Algebra.smul_def]; simp) (T.af a) (T.lin.1 a _) (hL.1 (div_pow y g p ▸ div_mem E6 (pow_mem k2 p)) a aJ) aI
    rw [RingHom.coe_coe, map_div₀, hL.1 k2 a aJ, E5 a aJ, div_left_inj' g0] at this
    exact absurd ((z1.pow_eq_one_iff_dvd _).1 (smul_left_injective _ y2 (this.trans (one_smul _ _).symm))) aε
  have k9 : v (η ^ p • G) ≤ ‖η‖ ^ p := by rw [abv_smul_eq_norm_mul vc, norm_pow]; exact mul_le_of_le_one_right (by positivity) k5
  have G1 : v (1 + η ^ p • G) = 1 := by
    rcases k7.eq_or_lt with o | o
    · obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (-(η ^ p)⁻¹) pp.pos
      refine le_antisymm (abv_add_le_of_le_of_le na v.map_one.le (k9.trans (pow_le_one₀ (norm_nonneg _) k7))) ((k8.2.2 _ (IntermediateField.algebraMap_mem _ b)).trans_eq ?_)
      rw [← one_mul (v _), ← one_pow p, ← o, ← norm_pow, ← abv_smul_eq_norm_mul vc, ← map_pow, hb, map_neg, sub_neg_eq_add, smul_add, Algebra.algebraMap_eq_smul_one, smul_inv_smul₀ (pow_ne_zero _ (norm_ne_zero_iff.1 (o ▸ one_ne_zero))), add_comm]
    · exact (abv_eq_of_abv_sub_lt₂ na (by simpa using k9.trans_lt (pow_lt_one₀ (norm_nonneg _) o pp.ne_zero))).trans v.map_one
  have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 pp.ne_zero
  obtain ⟨g', a', n, A1, A2⟩ := H.nf na z1 E2 E6 E3 E4 (s1 e).2.2.2 ⟨mul_mem (smul_mem _ E1) g1, g2, by rw [map_mul, e2, g4, mul_one], e3⟩
    ⟨k2, smul_mem _ k3, (pow_eq_one_iff_of_nonneg (v.nonneg _) pp.ne_zero).1 (by simpa [E3, G1] using (congrArg v k4).symm), k4⟩ (g5.trans_eq (s1 _).2.2.1) k6 k9 (by
      rw [D.map_smul, map_div₀, abv_smul_eq_norm_mul vc, (((s0_holds p _ v D _ Y.odd na vc u k1).2 G k3).2.1 k5).1 k8, mul_div_cancel_right₀ _ (v.ne_zero k1.2.2.2.1), norm_pow])
  exact ⟨y, g', a', n, ⟨(p3 _).2 E2, fun d o => E5 d o.2, A1⟩, A2.1, A2.2.trans_eq (congrArg _ (by rw [inv_pow]; field_simp; ring))⟩
end ProPGrothendieck.CurveTowers.T.L
