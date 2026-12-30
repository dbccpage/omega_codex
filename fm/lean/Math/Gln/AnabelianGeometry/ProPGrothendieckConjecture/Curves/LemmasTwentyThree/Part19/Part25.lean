import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part26

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology Polynomial
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
set_option maxHeartbeats 800000 in
theorem m3_two (bf : CuspidalFrameLemma) (_ : FT) (fn : NormFormsOnRadicialLayer) (nr : ClosedNormsLemma) (lg : UnramifiedClassesPairing) (_ : ClassesWithTwoPoles₂) : ForAllRetractedTowers fun p _ Y T v D _ ζ _ _ S _ t => ∀ (U : OpenNormalSubgroup Y.Q) m η η' R a X, ∀ b ≤ a, HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup m R → HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup η ⊥ → HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup η' ⊥ →
    (∀ q, ¬ R 0 q) → b = 0 ∨ R ≠ ⊥ → X = LeadsOfSize T v D ζ ((CuspidalMarkPowerSubgroup S a ⊔ Subgroup.normalClosure {cu S 0 1 ^ p}).topologicalClosure ⊔ t.range ⊓ U.toSubgroup) →
    ∀ k ≥ 2, ∃ ξ, (ζ k - 1) • ξ ∈ X ‖ζ k - 1‖ ∧ v (ξ ^ p ^ (b + k) - m ^ ((p ^ b - 1) * p ^ k) * η ^ (p ^ k - 3) * (η * D η' - η' * D η)) < 1 := by
  rintro p hp Y T v D x fl na cv xm dx ζ γ r S V z mk t re kt U m m' m'' R a _ b ba L L' L'' hR hb rfl k k2
  rw [← pow_one (ζ k - 1), norm_pow]
  have ur : ∀ W : OpenSubgroup Y.Q, t.ker ≤ W.toSubgroup → IsSmoothWithCoordinate v D (fx (Qb p) T.af W) x := fun W o => ((bf p Y T v D x fl na cv xm dx ζ γ r S V z mk).2.2.1 W (kt ▸ o)).1
  have kU : t.ker ≤ U.toSubgroup := fun d o => L.1 (kt.le o)
  have sm := ur U.toOpenSubgroup kU
  obtain ⟨-, dc, ex, -⟩ := K.lu_holds₂ p Y T v D ζ ⊤ x na cv z (ur ⊤ le_top)
  choose s hs using fun O => (ex O le_top).1
  have ct : IsClosed (t.ker : Set Y.Q) := isClosed_eq re.2.1.1 continuous_const
  have kn : (CuspidalMarkPowerSubgroup S a ⊔ Subgroup.normalClosure {cu S 0 1 ^ p}).topologicalClosure ≤ t.ker := markPower_sup_normalClosure_closure_le ct (fun i q => pow_mem (re.2.2.1 _ q) _) fun q => pow_mem (re.2.2.1 _ q) _
  have : (CuspidalMarkPowerSubgroup S a).Normal := Subgroup.is_normal_topologicalClosure _
  have : (CuspidalMarkPowerSubgroup S a ⊔ Subgroup.normalClosure {cu S 0 1 ^ p}).topologicalClosure.Normal := Subgroup.is_normal_topologicalClosure _
  have kk := fun K => markPower_sup_normalClosure_closure_le (S := S) (a := a) (K := K)
  have kz := fun O e => kills_markPower_closure_of_hasUnitResiduesAt (S := S) (a := a) (O := O) (e := e)
  generalize (CuspidalMarkPowerSubgroup S a ⊔ Subgroup.normalClosure {cu S 0 1 ^ p}).topologicalClosure = N at *
  have KU := sup_le (kn.trans kU) (inf_le_right (a := t.range))
  obtain ⟨p0, p1⟩ := (K.absoluteValue_prime_pos_le_half cv).imp_right (·.trans_lt two_inv_lt_one)
  have x1 : v (D x) = 1 := by rw [dx, v.map_one]
  have lm : ∀ {m R}, HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup m R → m ∈ fx (Qb p) T.af U.toOpenSubgroup ∧ v m ≤ 1 := fun ⟨_, _, ⟨y, k, e⟩, _⟩ => by simpa only [pow_one, ← e, x1] using logDeriv_kummerRoot_mem_and_abv_le z sm k
  have ld : ∀ {m R}, HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup m R → v (D m) ≤ 1 := fun l => (sm.2.2.2.2 _ (lm l).1).2.trans (by simpa [x1] using (lm l).2)
  have kl : ∀ {m}, HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup m ⊥ → ∃ l : U.toSubgroup →* Multiplicative ℤ_[p], HasUnitResiduesAt S ∅ l ∧ IsLeadApproximation T v D ζ l m 1 ∧ ∃ y, Km T ζ l 1 y ∧ m = p ^ 1 * D y / y := fun ⟨_, l, y, g, h⟩ => ⟨l, hasUnitResiduesAt_empty_iff.2 ⟨g.1, fun i q x d w =>
    (Subgroup.mem_map_iff_mem Subtype.val_injective).1 (show d.1 ∈ l.ker.map U.toSubgroup.subtype from w ▸ conj_cusp_mem_of_isClosed (K := l.ker.map U.toSubgroup.subtype) (i := i) (q := q) (U.isClosed.isClosedMap_subtype_val _ (isClosed_eq g.1 continuous_const)) ⟨⟨_, kU (re.2.2.1 i q)⟩, (h i q _ rfl).2 id, rfl⟩ x)⟩, g, by rwa [pow_one]⟩
  have xs : ∀ (O : OpenSubgroup Y.Q) (e : O.toSubgroup →* Multiplicative ℤ_[p]) ξ ρ, O ≤ U.toOpenSubgroup → N ⊔ t.range ⊓ U.toSubgroup ≤ O.toSubgroup → ClassKillsSubgroup N e → v ξ ≤ ρ → IsLeadApproximation T v D ζ e ξ ρ →
      ξ ∈ LeadsOfSize T v D ζ (N ⊔ t.range ⊓ U.toSubgroup) ρ := fun O e ξ ρ u w k l g => (exists_lead_killing_sup_range_inf na cv z (hs O) re.2.1 kU ur u (le_sup_right.trans w) kn k g).elim fun E h => ⟨O, E, w, le_top, h.1, fun _ => ⟨l, (one_mul ρ).symm ▸ h.2⟩⟩
  have kp : ∀ {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]}, ClassKillsSubgroup N e → ∀ n : ℕ, ClassKillsSubgroup N (e ^ n) := fun k n => ⟨k.1, k.2.1.pow n, fun d o => (congrArg (· ^ n) (k.2.2 d o)).trans (one_pow n)⟩
  have x0 : ∀ ρ > 0, 0 ∈ LeadsOfSize T v D ζ (N ⊔ t.range ⊓ U.toSubgroup) ρ := fun ρ o => xs _ 1 0 ρ le_rfl KU ⟨kn.trans kU, continuous_const, fun _ _ => rfl⟩ (v.map_zero.trans_le o.le)
    (w_ex na cv z sm continuous_const (.of_forall fun n => ⟨1, ⟨one_ne_zero, fun d => by rw [pow_appr_eq_pow_of_toZModPow_eq (a := 0) (z n).1.pow_eq_one (by simp)]; simp⟩, by simpa⟩))
  have zk : ∀ k, 2 ≤ k → 0 < ‖ζ k - 1‖ ∧ 3 < p ^ k := fun k o => ⟨norm_pos_iff.2 (sub_ne_zero.2 ((z k).1.ne_one (one_lt_pow₀ hp.1.one_lt (by omega)))),
    (show 3 < 2 ^ 2 by decide).trans_le ((Nat.pow_le_pow_left hp.1.two_le 2).trans (Nat.pow_le_pow_right hp.1.pos o))⟩
  have q0 := fun n => pow_ne_zero n hp.1.ne_zero
  have wr : v (m' * D m'' - m'' * D m') ≤ 1 := abv_sub_le_of_le_of_le na (st_mul (lm L').2 (ld L'')) (st_mul (lm L'').2 (ld L'))
  have sml : ∀ {c d : T.KK} {n}, v c < 1 → n ≠ 0 → v d ≤ 1 → v (d * c ^ n) < 1 := fun u n w => (st_mul w (v.map_pow _ _).le).trans_lt (pow_lt_one₀ (v.nonneg _) u n)
  have z2 : ∀ k J c, 2 ≤ k → v c < 1 → ∃ ξ, (ζ k - 1) ^ J • ξ ∈ LeadsOfSize T v D ζ (N ⊔ t.range ⊓ U.toSubgroup) (‖ζ k - 1‖ ^ J) ∧ v (ξ ^ p ^ (b + k) - c) < 1 := fun k J c o u =>
    ⟨0, by rw [smul_zero]; exact x0 _ (pow_pos (zk k o).1 J), by rwa [zero_pow (q0 _), zero_sub, v.map_neg]⟩
  by_cases dg : b ≠ 0 ∧ v m < 1
  · exact z2 k 1 _ k2 (by rw [mul_assoc, mul_comm]; exact sml dg.2 (mul_ne_zero (Nat.sub_ne_zero_of_lt (one_lt_pow₀ hp.1.one_lt dg.1)) (q0 k)) (st_mul (st_p1 (lm L').2 _) wr))
  refine (lm L').2.eq_or_lt.elim (fun m1 => ?_) fun o => z2 k 1 _ k2 (by rw [mul_right_comm]; exact sml o (Nat.sub_ne_zero_of_lt (zk k k2).2) (st_mul (st_p1 (lm L).2 _) wr))
  obtain ⟨A, y, ω, y1, ⟨y0, y2, i, q, yc⟩, y3, y4, y5⟩ : ∃ (A : U.toSubgroup →* Multiplicative ℤ_[p]) (y ω : _), Km T ζ A b y ∧ ((∀ q (d : U.toSubgroup), d = cu S 0 q → A d = 1) ∧ (∀ d : U.toSubgroup, d.1 ∈ t.range → A d = 1) ∧
      ∃ i q, SubgroupPairCondition₂ {d | ∃ x, d = q * S.c i x * q⁻¹} (CurveTowers.T.B.CharacterLevelSubgroup₂ A b) U.toSubgroup) ∧ ω = p ^ b * D y / y ∧ v ω = 1 ∧ HasSameResidue v (ω ^ (p ^ b - 1)) (m ^ (p ^ b - 1)) := by
    rcases eq_or_ne b 0 with rfl | b0
    · have x2 : v x = 1 := le_antisymm sm.1.2.1 (by simpa [hp.1.ne_zero] using sm.1.2.2 0 (zero_mem _))
      exact ⟨1, x, _, ⟨v.ne_zero_iff.1 (by simp [x2]), fun d => by rw [show ζ 0 = 1 by simpa using (z 0).1.pow_eq_one, one_pow, one_smul]; exact (tower_mem_fixedField_iff T _ _).1 xm _ trivial⟩,
        ⟨fun _ _ _ => rfl, fun _ _ => rfl, 0, 1, fun u o => ⟨1, ⟨1, by simp⟩, (mem_mapsIntoFinitePadicExtension_iff_dvd (⟨u, o⟩ * 1⁻¹)).2 (by simp)⟩⟩, rfl, by simp [dx, x2], by simp [HasSameResidue]⟩
    have m0 := (lm L).2
    obtain ⟨-, l, -, g, h⟩ := L
    obtain ⟨f, f1, f2⟩ := exists_div_comp_eq_one_on_range re.2.1 kU le_rfl inf_le_right g.1
    have e2 := lead_div_comp_inclusion na cv z sm ur le_rfl f1 g
    have e3 : ∀ i q (d : U.toSubgroup), d = cu S i q → (l / f.comp (Subgroup.inclusion le_rfl)) d = l d := fun i q d o => (congrArg (l d / ·) (f1.2.2 d (o ▸ re.2.2.1 i q))).trans (div_one _)
    generalize l / f.comp (Subgroup.inclusion le_rfl) = E at f2 e2 e3
    obtain ⟨y, w⟩ := CurveTowers.U.exists_km_of_continuous_openSubgroup (T := T) z _ E e2.1 b
    have c : HasSameResidue v _ m := ⟨m0, abv_logDeriv_kummerRoot_sub_lead_lt na cv z sm e2 w (mul_comm (D x) _ ▸ sml p1 b0 x1.le)⟩
    obtain ⟨i, q, o⟩ : ∃ i q, R i q := by_contra fun o => hb.resolve_left b0 (funext₂ fun i q => eq_false fun u => o ⟨i, q, u⟩)
    let d : U.toSubgroup := ⟨_, kU (re.2.2.1 i q)⟩
    obtain ⟨j, hj⟩ := ((h i q d rfl).1 o).exists_left_inv
    refine ⟨E, y, _, w, ⟨fun q d o => (e3 _ q d o).trans ((h 0 q d o).2 (hR q)), f2, i, q, fun u o => ⟨_, ⟨_, cuspGenerator_pow_eq_conj i q (((E ⟨u, o⟩).toAdd * j).appr b)⟩, (mem_mapsIntoFinitePadicExtension_iff_dvd (⟨u, o⟩ * (d ^ _)⁻¹)).2 ?_⟩⟩, rfl,
      c.one na (m0.antisymm (not_lt.1 fun o => dg ⟨b0, o⟩)), c.pow na _⟩
    convert (Ideal.mem_span_singleton.1 (PadicInt.appr_spec b ((E ⟨u, o⟩).toAdd * j))).mul_right (l d).toAdd using 1
    rw [map_mul, map_inv, map_pow, e3 i q d rfl, toAdd_mul, toAdd_inv, toAdd_pow, nsmul_eq_mul, sub_mul, mul_assoc, hj, mul_one, sub_eq_add_neg]
  obtain ⟨oB, _, -, -, b1, b2⟩ := exists_lead_hasSameResidue_in_layer na cv z sm fn y1 y3 (y4.trans x1.symm)
  let B : OpenSubgroup Y.Q := ⟨_, oB⟩
  have BU : B.toSubgroup ≤ U.toSubgroup := Subgroup.map_subtype_le _
  have KB : N ⊔ t.range ⊓ U.toSubgroup ≤ B.toSubgroup := sup_le (kk _ B.isClosed (fun i q => (mem_mapsIntoFinitePadicExtension_iff_dvd (⟨_, kU (re.2.2.1 _ q)⟩ ^ p ^ a)).2 (by rw [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_pow]; exact (pow_dvd_pow _ ba).mul_right _))
    fun q => pow_mem ((mem_mapsIntoFinitePadicExtension_iff_dvd ⟨_, kU (re.2.2.1 _ q)⟩).2 (by rw [y0 q _ rfl]; simp)) _) fun d o => (mem_mapsIntoFinitePadicExtension_iff_dvd ⟨d, o.2⟩).2 (by rw [y2 _ o.1]; simp)
  have nB := fun e h => (nr p Y γ r S t re U.toOpenSubgroup e h).1 B i q BU ⟨fun d o g => (mem_mapsIntoFinitePadicExtension_iff_dvd (g * d * g⁻¹)).2 (by simpa using (mem_mapsIntoFinitePadicExtension_iff_dvd (e := A) d).1 o)⟩ yc
  rw [y4] at b2
  have ω0 : ω ≠ 0 := v.ne_zero_iff.1 (by simp [y4])
  obtain ⟨l', j', g', y', i1, i2⟩ := kl L'
  obtain ⟨e', k', n'⟩ := nB l' j'
  obtain ⟨μ', g', c'⟩ := b2 l' m' e' k'.1.2.1 (isNorm_mod_prime_of_isNorm n') g' (lm L').2
  obtain ⟨l'', j'', g'', -⟩ := kl L''
  obtain ⟨e'', j'', n''⟩ := nB l'' j''
  have k'' := j''.1
  obtain ⟨μ'', g'', c''⟩ := b2 l'' m'' e'' k''.2.1 (isNorm_mod_prime_of_isNorm n'') g'' (lm L'').2
  have rt : ∀ {c d : T.KK} {n}, HasSameResidue v (c ^ p ^ n) d → v c ≤ 1 := fun h => (pow_le_one_iff_of_nonneg (v.nonneg _) (q0 _)).1 (v.map_pow _ _ ▸ h.le na)
  have up : ∀ {μ m}, HasSameResidue v ((μ / ω) ^ p ^ b) (m / ω) → HasSameResidue v (μ ^ p ^ b) (ω ^ (p ^ b - 1) * m) := fun {μ m} h => by
    convert h.mul na (.rf (st_p1 y4.le (p ^ b))) using 1
    · rw [← mul_pow, div_mul_cancel₀ _ ω0]
    rw [← pow_sub_one_mul (q0 b) ω]; field_simp
  replace c' := up c'
  replace c'' := up c''
  have r0 := pow_pos p0 b
  have l0 : (p : T.KK) ^ b ≠ 0 := pow_ne_zero _ (v.pos_iff.1 p0)
  have sc : ∀ c, v c < (v p ^ b)⁻¹ ↔ v (p ^ b * c) < 1 := fun c => by rw [v.map_mul, v.map_pow, ← one_div, lt_div_iff₀' r0]
  have sB : v (p ^ b * D (s B)) ≤ 1 := by simpa only [map_div₀, y4, div_one] using (b1 _ (hs B).1.1 (hs B).1.2.1).2.1
  have sk : v (p ^ k * D (s B)) < (v p ^ b)⁻¹ := (sc _).2 (by rw [mul_left_comm, mul_comm]; exact sml p1 (by omega) sB)
  have dn : ∀ {e : B.toSubgroup →* Multiplicative ℤ_[p]} {μ}, IsLeadApproximation T v D ζ (e ^ p ^ b) μ 1 → IsLeadApproximation T v D ζ e (μ / p ^ b) (v p ^ b)⁻¹ := fun g => (lead_pow_prime_pow_iff cv z b).1 (by rwa [mul_div_cancel₀ _ l0, mul_inv_cancel₀ r0.ne'])
  have fm : ∀ {e : B.toSubgroup →* Multiplicative ℤ_[p]} {μ u}, v μ ≤ 1 → IsLeadApproximation T v D ζ e (μ / p ^ b) (v p ^ b)⁻¹ → Km T ζ e k u → HasSameResidue v (p ^ b * (p ^ k * D u / u)) μ := fun l g h =>
    ⟨l, by simpa only [mul_sub, mul_div_cancel₀ _ l0] using (sc _).1 (abv_logDeriv_kummerRoot_sub_lead_lt na cv z (hs B) g h sk)⟩
  obtain ⟨f, f1, f2⟩ := exists_div_comp_eq_one_on_range re.2.1 kU BU (le_sup_right.trans KB) k'.1.2.1
  have e2 := lead_div_comp_inclusion na cv z (hs B) ur BU f1 (dn g')
  have fc : ∀ i q x (d : U.toSubgroup), d.1 = q * S.c i x * q⁻¹ → f d = 1 := fun i q x d o => f1.2.2 d (o ▸ conj_cusp_mem_of_isClosed ct (re.2.2.1 i q) x)
  have e1 := hasUnitResiduesAt_empty_iff.2 ⟨e2.1, fun i q x d o => div_eq_one.2 (((hasUnitResiduesAt_empty_iff.1 k').2 i q x d o).trans (fc i q x _ o).symm)⟩
  obtain ⟨-, d, d1, d2, -⟩ := exists_lead_hasSameResidue_in_layer na cv z sm fn i1 i2 (m1.trans x1.symm)
  obtain ⟨σ, g₀, s1, s2, -, s3⟩ := lg p Y γ r S t re U.toOpenSubgroup (l' / f ^ B.toSubgroup.relIndex U.toSubgroup) kU (hasUnitResiduesAt_empty_iff.2 ⟨j'.1.2.1.div' (f1.2.1.pow _), fun i q x d o => by
    simp [(hasUnitResiduesAt_empty_iff.1 j').2 i q x d o, fc i q x d o]⟩) ⟨d, kt.ge d1, by
      rw [MonoidHom.div_apply, MonoidHom.pow_apply, f1.2.2 d (kt.ge d1), one_pow, div_one]
      exact by_contra fun o => (PadicInt.prime_p (p := p)).not_dvd_one (sub_sub_cancel (l' d).toAdd 1 ▸ ((PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.not_isUnit_iff.1 o)).sub (pow_one (p : ℤ_[p]) ▸ d2))⟩
  obtain ⟨j, E₂, n0, n1⟩ := (nr p Y γ r S t re B e'' j'').2 _ _ _ k (s3 B BU _ ⟨_, KB (Subgroup.mem_sup_right ⟨s2, g₀.2⟩)⟩ rfl e1 (isNorm_div_pow_relIndex n' BU f))
  generalize e' / f.comp (Subgroup.inclusion BU) = E at f2 e1 e2 E₂ n0 n1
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
  obtain ⟨oO, ⟨g, gB⟩, -, -, o1, o2⟩ := exists_lead_hasSameResidue_in_layer na cv z (hs B) fn hu hθ.symm θ5
  let O : OpenSubgroup Y.Q := ⟨_, oO⟩
  have OB : O.toSubgroup ≤ B.toSubgroup := Subgroup.map_subtype_le _
  have KO : N ⊔ t.range ⊓ U.toSubgroup ≤ O.toSubgroup := sup_le (fun d o => (mem_mapsIntoFinitePadicExtension_iff_dvd ⟨d, KB (Subgroup.mem_sup_left o)⟩).2 (by rw [(kz B E (le_sup_left.trans KB) e1).2.2 _ o]; simp))
    fun d o => (mem_mapsIntoFinitePadicExtension_iff_dvd ⟨d, KB (Subgroup.mem_sup_right o)⟩).2 (by rw [f2 _ o.1]; simp)
  have gO : ∀ d ∈ O, g⁻¹ * d * g ∈ O := fun d o => (mem_mapsIntoFinitePadicExtension_iff_dvd ((⟨g, gB⟩ : B.toSubgroup)⁻¹ * ⟨d, OB o⟩ * ⟨g, gB⟩)).2 (by simpa only [map_mul, map_inv, inv_mul_cancel_comm] using (mem_mapsIntoFinitePadicExtension_iff_dvd ⟨d, OB o⟩).1 o)
  obtain ⟨ν, n2, n3⟩ := o2 _ G E₂ n0.1.2.1 (isNorm_mod_prime_of_isNorm n1) (by
    convert lead_div_comp_inclusion na cv z (hs B) ur BU (f := (σ ^ j)⁻¹) ⟨kU, (s1.2.1.pow j).inv, fun d o => by simp [s1.2.2 d o]⟩ (θ4 ▸ g'') using 1
    exact MonoidHom.ext fun d => (div_inv_eq_mul _ _).symm) (θ5 ▸ G2)
  replace n1 := kz O E₂ (le_sup_left.trans KO) n0
  have ρ0 := pow_pos (zk k k2).1 1
  obtain ⟨n, n4, n5⟩ := (n2.2.and (K.eventually_pow_mul_lt p1 (D (s O)) (mul_pos ρ0 (v.pos θ0)))).exists
  obtain ⟨w, hw⟩ := CurveTowers.U.exists_km_of_continuous_openSubgroup (T := T) z O _ n2.1 n
  obtain ⟨E₃, w', f1, f2, f3⟩ := exists_kummerRoot_logDeriv_eq_iterate_diff z gO (dc g trivial) (kp n1 _) hw 1
  have f4 := ((K.lu_holds₂ p Y T v D ζ O _ na cv z (hs O)).2.2.2 E₃ n f1.2.1).2 _ _ f2 n5
  have h1 : HasSameResidue v (p ^ n * D w / w / θ) (ν / θ) := ⟨rt n3, by rw [← sub_div, map_div₀, div_lt_one (v.pos θ0)]; exact n4 w hw⟩
  obtain ⟨h2, h3, h4⟩ := o1 _ (div_mem (logDeriv_kummerRoot_mem_and_abv_le z (hs O) hw).1 ((tower_mem_fixedField_iff T _ _).2 fun d o => (tower_mem_fixedField_iff T _ _).1 θ1 d (OB o))) (h1.le na)
  replace h2 := h2 _ (div_mem G1 θ1) ((h1.pow na _).tr na n3)
  replace h4 := (h4 1 (by omega) rfl one_ne_zero).2
  generalize (p : T.KK) ^ k * D (p ^ n * D w / w / θ) / θ = α at h2 h3 h4
  rw [← (show Function.Commute (· / θ) fun x => T.af g x - x from fun x => by simp only [map_div₀, (tower_mem_fixedField_iff T _ _).1 θ1 g gB, sub_div]).iterate_right 1 _, ← f3] at h4
  generalize (p : T.KK) ^ n * D w' / w' = Φ at f4 h4
  replace h4 : v (Φ - (ζ k - 1) ^ 1 • (α * θ)) < ‖ζ k - 1‖ ^ 1 * v θ := by
    rw [show Φ - (ζ k - 1) ^ 1 • (α * θ) = (ζ k - 1) ^ 1 • ((((ζ k - 1) ^ 1)⁻¹ • (Φ / θ) - α) * θ) by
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
