import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part38

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology Polynomial
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
set_option maxHeartbeats 600000 in
theorem m2_of (rc : ClassesWithTwoPoles₂) (bf : CuspidalFrameLemma) (mi : NormLiftsInCyclicLayer) (_ : LeadingTermsFormGroups) (_ : CuspidalLocalTowerLemma) (_ : CurveTowers.T.L.C2) (_ : CurveTowers.T.L.D2) : M2 := by
  rintro p hp Y T v D x fl na cv xm dx ζ γ r S V z mk t re kt U m m' m'' R R' R'' a _ b ba L L' L'' hR rfl
  have ur : ∀ W : OpenSubgroup Y.Q, t.ker ≤ W.toSubgroup → IsSmoothWithCoordinate v D (fx (Qb p) T.af W) x := fun W o => ((bf p Y T v D x fl na cv xm dx ζ γ r S V z mk).2.2.1 W (kt ▸ o)).1
  have kU : t.ker ≤ U.toSubgroup := fun d o => L.1 (kt.le o)
  have sm := ur U.toOpenSubgroup kU
  obtain ⟨-, dc, ex, -⟩ := K.lu_holds₂ p Y T v D ζ ⊤ x na cv z (ur ⊤ le_top)
  choose s hs using fun O => (ex O le_top).1
  have fk := (rc p Y γ r S ⊤ (by have := re.1; omega)).1 a
  have kn : CuspidalMarkPowerSubgroup S a ≤ t.ker := cuspidalMarkPowerSubgroup_le_of_isClosed (isClosed_eq re.2.1.1 continuous_const) fun i q => pow_mem (re.2.2.1 _ q) _
  have : (CuspidalMarkPowerSubgroup S a).Normal := Subgroup.is_normal_topologicalClosure _
  have KU := sup_le (kn.trans kU) (inf_le_right (a := t.range))
  obtain ⟨p0, p1⟩ := (K.absoluteValue_prime_pos_le_half cv).imp_right (·.trans_lt two_inv_lt_one)
  have x1 : v (D x) = 1 := by rw [dx, v.map_one]
  have lm : ∀ {m R}, HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup m R → m ∈ fx (Qb p) T.af U.toOpenSubgroup ∧ v m ≤ 1 := fun ⟨_, _, ⟨y, k, e⟩, _⟩ => by simpa only [pow_one, ← e, x1] using logDeriv_kummerRoot_mem_and_abv_le z sm k
  have ld : ∀ {m R}, HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup m R → v (D m) ≤ 1 := fun l => (sm.2.2.2.2 _ (lm l).1).2.trans (by simpa [x1] using (lm l).2)
  have kl : ∀ {m R}, HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup m R → (∀ i q, R i q → i = 0) → ∃ l : U.toSubgroup →* Multiplicative ℤ_[p], ClassKillsSubgroup (CuspidalMarkPowerSubgroup S a) l ∧ IsLeadApproximation T v D ζ l m 1 := fun ⟨_, l, _, g, h⟩ o => ⟨l, ⟨kn.trans kU, g.1, fun d w =>
    (Subgroup.mem_map_iff_mem Subtype.val_injective).1 (cuspidalMarkPowerSubgroup_le_of_isClosed (K := l.ker.map U.toSubgroup.subtype) (U.isClosed.isClosedMap_subtype_val _ (isClosed_eq g.1 continuous_const))
      (fun i q => pow_mem (Subgroup.mem_map_of_mem U.toSubgroup.subtype (K := l.ker) (x := ⟨_, kU (re.2.2.1 _ q)⟩) ((h _ q _ rfl).2 fun u => i.succ_ne_zero (o _ q u))) _) w)⟩, g⟩
  have xs : ∀ (O : OpenSubgroup Y.Q) (e : O.toSubgroup →* Multiplicative ℤ_[p]) ξ ρ, O ≤ U.toOpenSubgroup → CuspidalMarkPowerSubgroup S a ⊔ t.range ⊓ U.toSubgroup ≤ O.toSubgroup → ClassKillsSubgroup (CuspidalMarkPowerSubgroup S a) e → v ξ ≤ ρ → IsLeadApproximation T v D ζ e ξ ρ →
      ξ ∈ LeadsOfSize T v D ζ (CuspidalMarkPowerSubgroup S a ⊔ t.range ⊓ U.toSubgroup) ρ := fun O e ξ ρ u w k l g => (exists_lead_killing_sup_range_inf na cv z (hs O) re.2.1 kU ur u (le_sup_right.trans w) kn k g).elim fun E h => ⟨O, E, w, le_top, h.1, fun _ => ⟨l, (one_mul ρ).symm ▸ h.2⟩⟩
  have kp : ∀ {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]}, ClassKillsSubgroup (CuspidalMarkPowerSubgroup S a) e → ∀ n : ℕ, ClassKillsSubgroup (CuspidalMarkPowerSubgroup S a) (e ^ n) := fun k n => ⟨k.1, k.2.1.pow n, fun d o => (congrArg (· ^ n) (k.2.2 d o)).trans (one_pow n)⟩
  have x0 : ∀ ρ > 0, 0 ∈ LeadsOfSize T v D ζ (CuspidalMarkPowerSubgroup S a ⊔ t.range ⊓ U.toSubgroup) ρ := fun ρ o => xs _ 1 0 ρ le_rfl KU ⟨kn.trans kU, continuous_const, fun _ _ => rfl⟩ (v.map_zero.trans_le o.le)
    (w_ex na cv z sm continuous_const (.of_forall fun n => ⟨1, ⟨one_ne_zero, fun d => by rw [pow_appr_eq_pow_of_toZModPow_eq (a := 0) (z n).1.pow_eq_one (by simp)]; simp⟩, by simpa⟩))
  have zk : ∀ k, 2 ≤ k → 0 < ‖ζ k - 1‖ ∧ 3 < p ^ k := fun k o => ⟨norm_pos_iff.2 (sub_ne_zero.2 ((z k).1.ne_one (one_lt_pow₀ hp.1.one_lt (by omega)))),
    (show 3 < 2 ^ 2 by decide).trans_le ((Nat.pow_le_pow_left hp.1.two_le 2).trans (Nat.pow_le_pow_right hp.1.pos o))⟩
  have q0 := fun n => pow_ne_zero n hp.1.ne_zero
  have wr : v (m' * D m'' - m'' * D m') ≤ 1 := abv_sub_le_of_le_of_le na (st_mul (lm L').2 (ld L'')) (st_mul (lm L'').2 (ld L'))
  have sml : ∀ {c d : T.KK} {n}, v c < 1 → n ≠ 0 → v d ≤ 1 → v (d * c ^ n) < 1 := fun u n w => (st_mul w (v.map_pow _ _).le).trans_lt (pow_lt_one₀ (v.nonneg _) u n)
  have z2 : ∀ k J c, 2 ≤ k → v c < 1 → ∃ ξ, (ζ k - 1) ^ J • ξ ∈ LeadsOfSize T v D ζ (CuspidalMarkPowerSubgroup S a ⊔ t.range ⊓ U.toSubgroup) (‖ζ k - 1‖ ^ J) ∧ v (ξ ^ p ^ (b + k) - c) < 1 := fun k J c o u =>
    ⟨0, by rw [smul_zero]; exact x0 _ (pow_pos (zk k o).1 J), by rwa [zero_pow (q0 _), zero_sub, v.map_neg]⟩
  by_cases dg : b ≠ 0 ∧ v m < 1
  · have n := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hp.1.one_lt dg.1)
    exact ⟨⟨0, x0 1 one_pos, by rw [zero_pow (q0 b), zero_sub, v.map_neg, mul_comm]; exact sml dg.2 n (lm L').2⟩, fun k J o _ _ => z2 k J _ o (by
      rw [mul_assoc, mul_comm]; exact sml dg.2 (mul_ne_zero n (q0 k)) (st_mul (st_p1 (lm L').2 _) wr))⟩
  obtain ⟨y, ω, y1, y2, y3, y4, y5⟩ : ∃ y ω, y ∈ fx (Qb p) T.af (CuspidalMarkPowerSubgroup S a ⊔ t.range ⊓ U.toSubgroup) ∧ y ^ p ^ b ∈ fx (Qb p) T.af U.toOpenSubgroup ∧ ω = p ^ b * D y / y ∧ v ω = 1 ∧ HasSameResidue v (ω ^ (p ^ b - 1)) (m ^ (p ^ b - 1)) := by
    rcases eq_or_ne b 0 with rfl | b0
    · exact ⟨x, _, tower_fixedField_top_le T _ xm, pow_mem (tower_fixedField_top_le T _ xm) _, rfl, by simp [dx, le_antisymm sm.1.2.1 (by simpa [hp.1.ne_zero] using sm.1.2.2 0 (zero_mem _))], by simp [HasSameResidue]⟩
    have m1 := (lm L).2
    obtain ⟨-, l, -, g, -⟩ := L
    obtain ⟨E, e1, e2⟩ := exists_lead_killing_sup_range_inf na cv z sm re.2.1 kU ur le_rfl inf_le_right bot_le ⟨bot_le, g.1, fun d o => (congrArg l (show d = 1 from Subtype.ext o)).trans (map_one l)⟩ g
    obtain ⟨y, k⟩ := CurveTowers.U.exists_km_of_continuous_openSubgroup (T := T) z _ E e2.1 b
    have c : HasSameResidue v _ m := ⟨m1, abv_logDeriv_kummerRoot_sub_lead_lt na cv z sm e2 k (mul_comm (D x) _ ▸ sml p1 b0 x1.le)⟩
    refine ⟨y, _, (tower_mem_fixedField_iff T _ _).2 (sup_le (cuspidalMarkPowerSubgroup_le_of_isClosed (m2S T y).isClosed fun i q => ?_) fun d o => (kummerRoot_pow_mem_and_fixed_by_ker z k).2 ⟨d, o.2⟩ (e1.2.2 _ (Subgroup.mem_sup_right o)) : CuspidalMarkPowerSubgroup S a ⊔ t.range ⊓ U.toSubgroup ≤ (m2S T y).toSubgroup), (kummerRoot_pow_mem_and_fixed_by_ker z k).1, rfl,
      c.one na (m1.antisymm (not_lt.1 fun o => dg ⟨b0, o⟩)), c.pow na _⟩
    refine (k.2 (⟨_, kU (re.2.2.1 _ q)⟩ ^ p ^ a)).trans ?_
    rw [pow_appr_eq_pow_of_toZModPow_eq (a := 0) (z b).1.pow_eq_one (by rw [map_pow, toAdd_pow, nsmul_eq_mul, map_mul, map_natCast, (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow p ba)]; simp), pow_zero, one_smul]
  obtain ⟨B, BU, _, -, KB, -, b1, b2⟩ := m2_st na cv z sm mi fk le_sup_left KU y1 y2 y3 (y4.trans x1.symm)
  rw [y4] at b2
  have ω0 : ω ≠ 0 := v.ne_zero_iff.1 (by simp [y4])
  obtain ⟨l', k', g'⟩ := kl L' fun i q o => hR i q (.inl o)
  obtain ⟨e', μ', k', g', c'⟩ := b2 l' m' k' g' (lm L').2
  have rt : ∀ {c d : T.KK} {n}, HasSameResidue v (c ^ p ^ n) d → v c ≤ 1 := fun h => (pow_le_one_iff_of_nonneg (v.nonneg _) (q0 _)).1 (v.map_pow _ _ ▸ h.le na)
  have up : ∀ {μ m}, HasSameResidue v ((μ / ω) ^ p ^ b) (m / ω) → HasSameResidue v (μ ^ p ^ b) (ω ^ (p ^ b - 1) * m) := fun {μ m} h => by
    convert h.mul na (.rf (st_p1 y4.le (p ^ b))) using 1
    · rw [← mul_pow, div_mul_cancel₀ _ ω0]
    rw [← pow_sub_one_mul (q0 b) ω]; field_simp
  replace c' := up c'
  refine ⟨⟨μ', xs B _ _ 1 BU KB (kp k' _) (rt c') g', (c'.tr na (y5.mul na (.rf (lm L').2))).2⟩, fun k J k2 J1 J0 => (lm L').2.eq_or_lt.elim (fun m1 => ?_) fun o => z2 k J _ k2 (by
    rw [mul_right_comm]; exact sml o (Nat.sub_ne_zero_of_lt (zk k k2).2) (st_mul (st_p1 (lm L).2 _) wr))⟩
  obtain ⟨l'', k'', g''⟩ := kl L'' fun i q o => hR i q (.inr o)
  obtain ⟨e'', μ'', k'', g'', c''⟩ := b2 l'' m'' k'' g'' (lm L'').2
  replace c'' := up c''
  have r0 := pow_pos p0 b
  have l0 : (p : T.KK) ^ b ≠ 0 := pow_ne_zero _ (v.pos_iff.1 p0)
  have sc : ∀ c, v c < (v p ^ b)⁻¹ ↔ v (p ^ b * c) < 1 := fun c => by rw [v.map_mul, v.map_pow, ← one_div, lt_div_iff₀' r0]
  have sB : v (p ^ b * D (s B)) ≤ 1 := by simpa only [map_div₀, y4, div_one] using (b1 _ (hs B).1.1 (hs B).1.2.1).2.1
  have sk : v (p ^ k * D (s B)) < (v p ^ b)⁻¹ := (sc _).2 (by rw [mul_left_comm, mul_comm]; exact sml p1 (by omega) sB)
  have dn : ∀ {e : B.toSubgroup →* Multiplicative ℤ_[p]} {μ}, IsLeadApproximation T v D ζ (e ^ p ^ b) μ 1 → IsLeadApproximation T v D ζ e (μ / p ^ b) (v p ^ b)⁻¹ := fun g => (lead_pow_prime_pow_iff cv z b).1 (by rwa [mul_div_cancel₀ _ l0, mul_inv_cancel₀ r0.ne'])
  have fm : ∀ {e : B.toSubgroup →* Multiplicative ℤ_[p]} {μ u}, v μ ≤ 1 → IsLeadApproximation T v D ζ e (μ / p ^ b) (v p ^ b)⁻¹ → Km T ζ e k u → HasSameResidue v (p ^ b * (p ^ k * D u / u)) μ := fun l g h =>
    ⟨l, by simpa only [mul_sub, mul_div_cancel₀ _ l0] using (sc _).1 (abv_logDeriv_kummerRoot_sub_lead_lt na cv z (hs B) g h sk)⟩
  obtain ⟨E, e1, e2⟩ := exists_lead_killing_sup_range_inf na cv z (hs B) re.2.1 kU ur BU (le_sup_right.trans KB) kn k' (dn g')
  obtain ⟨u, hu⟩ := CurveTowers.U.exists_km_of_continuous_openSubgroup (T := T) z _ E e2.1 k
  obtain ⟨u', hu'⟩ := CurveTowers.U.exists_km_of_continuous_openSubgroup (T := T) z _ e'' k''.2.1 k
  replace c' := ((fm (rt c') e2 hu).pow na _).tr na c'
  replace c'' := ((fm (rt c'') (dn g'') hu').pow na _).tr na c''
  replace g'' := ((K.lu_holds₂ p Y T v D ζ B _ na cv z (hs B)).2.2.2 e'' k k''.2.1).2 _ _ hu' sk
  obtain ⟨θ1, θ2⟩ := logDeriv_kummerRoot_mem_and_abv_le z (hs B) hu
  obtain ⟨G1, G2⟩ := logDeriv_kummerRoot_mem_and_abv_le z (hs B) hu'
  generalize (p : T.KK) ^ k * D u' / u' = G at c'' g'' G1 G2
  generalize hθ : (p : T.KK) ^ k * D u / u = θ at c' θ1 θ2
  have A1 : v (ω ^ (p ^ b - 1) * m') = 1 := by simp [y4, m1]
  have θ3 : v (p ^ b * θ) = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (q0 b)).1 (v.map_pow _ _ ▸ c'.one na A1)
  have θ4 : v θ = (v p ^ b)⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← v.map_pow, ← v.map_mul, θ3])
  have θ5 : v θ = v (D (s B)) := θ2.antisymm (le_of_mul_le_mul_left (by rw [← v.map_pow, ← v.map_mul, ← v.map_mul, θ3]; exact sB) r0)
  have θ0 : θ ≠ 0 := v.pos_iff.1 (θ4 ▸ inv_pos.2 r0)
  obtain ⟨O, OB, g, gB, KO, gO, o1, o2⟩ := m2_st na cv z (hs B) mi fk le_sup_left KB ((tower_mem_fixedField_iff T _ _).2 fun d o => (kummerRoot_pow_mem_and_fixed_by_ker z hu).2 ⟨d, KB o⟩ (e1.2.2 _ o)) (kummerRoot_pow_mem_and_fixed_by_ker z hu).1 hθ.symm θ5
  obtain ⟨E₂, ν, n1, n2, n3⟩ := o2 e'' G k'' (θ4 ▸ g'') (θ5 ▸ G2)
  have ρ0 := pow_pos (zk k k2).1 J
  obtain ⟨n, n4, n5⟩ := (n2.2.and (K.eventually_pow_mul_lt p1 (D (s O)) (mul_pos ρ0 (v.pos θ0)))).exists
  obtain ⟨w, hw⟩ := CurveTowers.U.exists_km_of_continuous_openSubgroup (T := T) z _ _ n2.1 n
  obtain ⟨E₃, w', f1, f2, f3⟩ := exists_kummerRoot_logDeriv_eq_iterate_diff z gO (dc g trivial) (kp n1 _) hw J
  have f4 := ((K.lu_holds₂ p Y T v D ζ O _ na cv z (hs O)).2.2.2 E₃ n f1.2.1).2 _ _ f2 n5
  have h1 : HasSameResidue v (p ^ n * D w / w / θ) (ν / θ) := ⟨rt n3, by rw [← sub_div, map_div₀, div_lt_one (v.pos θ0)]; exact n4 w hw⟩
  obtain ⟨h2, h3, h4⟩ := o1 _ (div_mem (logDeriv_kummerRoot_mem_and_abv_le z (hs O) hw).1 ((tower_mem_fixedField_iff T _ _).2 fun d o => (tower_mem_fixedField_iff T _ _).1 θ1 d (OB o))) (h1.le na)
  replace h2 := h2 _ (div_mem G1 θ1) ((h1.pow na _).tr na n3)
  replace h4 := (h4 J (by omega) J1 J0).2
  generalize (p : T.KK) ^ k * D (p ^ n * D w / w / θ) / θ = α at h2 h3 h4
  rw [← (show Function.Commute (· / θ) fun x => T.af g x - x from fun x => by simp only [map_div₀, (tower_mem_fixedField_iff T _ _).1 θ1 g gB, sub_div]).iterate_right J _, ← f3] at h4
  generalize (p : T.KK) ^ n * D w' / w' = Φ at f4 h4
  replace h4 : v (Φ - (ζ k - 1) ^ J • (α * θ)) < ‖ζ k - 1‖ ^ J * v θ := by
    rw [show Φ - (ζ k - 1) ^ J • (α * θ) = (ζ k - 1) ^ J • ((((ζ k - 1) ^ J)⁻¹ • (Φ / θ) - α) * θ) by
      rw [sub_mul, smul_mul_assoc, div_mul_cancel₀ _ θ0, smul_sub, smul_inv_smul₀ (pow_ne_zero _ (norm_pos_iff.1 (zk k k2).1))], abv_smul_eq_norm_mul cv, norm_pow, v.map_mul]
    exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left (v.pos θ0) h4) ρ0
  have f5 := (lead_pow_prime_pow_iff cv z b).2 (show IsLeadApproximation T v D ζ E₃ _ _ from ⟨f4.1, f4.2.mono fun j o x i => sub_add_sub_cancel (_ : T.KK) Φ _ ▸ st_lt na (o x i) h4⟩)
  rw [θ4, mul_left_comm, mul_inv_cancel₀ r0.ne', mul_one, mul_smul_comm, mul_left_comm] at f5
  refine ⟨_, xs O _ _ _ (OB.trans BU) KO (kp f1 _) (by rw [abv_smul_eq_norm_mul cv, norm_pow]; exact mul_le_of_le_one_right ρ0.le (st_mul h3 θ3.le)) f5, And.right (?_ : HasSameResidue v _ _)⟩
  have m0 : m' ≠ 0 := v.ne_zero_iff.1 (by simp [m1])
  have i1 := c'.inv na A1
  have i2 := (((b1 _ (div_mem G1 θ1) n3.1).1 _ (div_mem (lm L'').1 (lm L').1) (by
    convert c''.mul na i1 using 1
    · rw [← div_eq_mul_inv, ← div_pow, mul_div_mul_left _ _ l0]
    field_simp)).mul na (.rf (st_p1 y4.le (p ^ b)))).mul na i1
  rw [← inv_pow, ← mul_pow, ← mul_pow, show p ^ b * D (G / θ) / ω * ω * (p ^ b * θ)⁻¹ = D (G / θ) / θ by field_simp] at i2
  convert ((h2.pow na _).tr na i2).mul na ((c'.tr na (y5.mul na (.rf m1.le))).pow na (p ^ k)) using 1
  · rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, mul_comm (p ^ k)]
  rw [← pow_sub_one_mul (q0 b) ω, mul_pow, ← pow_mul, ← Nat.sub_add_cancel (zk k k2).2.le, pow_add m', Nat.add_sub_cancel, D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
end ProPGrothendieck.CurveTowers.W
