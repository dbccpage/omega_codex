import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part24

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology Polynomial
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
set_option maxHeartbeats 800000 in
theorem m3_one (bf : CuspidalFrameLemma) (fn : NormFormsOnRadicialLayer) (nr : ClosedNormsLemma) (rc : ClassesWithTwoPoles₂) : ForAllRetractedTowers fun p _ Y T v D _ ζ _ _ S _ t => ∀ (U : OpenNormalSubgroup Y.Q) m m' η R R' a X, ∀ b ≤ a, HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup m R → HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup m' R' → HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup η ⊥ →
    (∀ i q, (R' i q → i = 0) ∧ ¬ R 0 q) → b = 0 ∨ R ≠ ⊥ → X = LeadsOfSize T v D ζ ((CuspidalMarkPowerSubgroup S a ⊔ Subgroup.normalClosure {cu S 0 1 ^ p}).topologicalClosure ⊔ t.range ⊓ U.toSubgroup) → m' = η ∨ R' ≠ ⊥ →
    ∃ ξ ∈ X 1, v (ξ ^ p ^ (b + 1) - m ^ ((p ^ b - 1) * p) * m' ^ (p - 1) * η) < 1 := by
  rintro p hp Y T v D x fl na cv xm dx ζ γ r S V z mk t re kt U m m' m'' R R' a _ b ba L L' L'' hR hb rfl hc
  have ur : ∀ W : OpenSubgroup Y.Q, t.ker ≤ W.toSubgroup → IsSmoothWithCoordinate v D (fx (Qb p) T.af W) x := fun W o => ((bf p Y T v D x fl na cv xm dx ζ γ r S V z mk).2.2.1 W (kt ▸ o)).1
  have kU : t.ker ≤ U.toSubgroup := fun d o => L.1 (kt.le o)
  have sm := ur U.toOpenSubgroup kU
  obtain ⟨-, dc, ex, -⟩ := K.lu_holds₂ p Y T v D ζ ⊤ x na cv z (ur ⊤ le_top)
  choose s hs using fun O => (ex O le_top).1
  have fk := (rc p Y γ r S ⊤ (by have := re.1; omega)).1 a
  have ct : IsClosed (t.ker : Set Y.Q) := isClosed_eq re.2.1.1 continuous_const
  have kn : (CuspidalMarkPowerSubgroup S a ⊔ Subgroup.normalClosure {cu S 0 1 ^ p}).topologicalClosure ≤ t.ker := markPower_sup_normalClosure_closure_le ct (fun i q => pow_mem (re.2.2.1 _ q) _) fun q => pow_mem (re.2.2.1 _ q) _
  have kN : CuspidalMarkPowerSubgroup S a ≤ (CuspidalMarkPowerSubgroup S a ⊔ Subgroup.normalClosure {cu S 0 1 ^ p}).topologicalClosure := le_sup_left.trans (Subgroup.le_topologicalClosure _)
  have kk := fun K => markPower_sup_normalClosure_closure_le (S := S) (a := a) (K := K)
  have kz := fun O e => kills_markPower_closure_of_hasUnitResiduesAt (S := S) (a := a) (O := O) (e := e)
  generalize (CuspidalMarkPowerSubgroup S a ⊔ Subgroup.normalClosure {cu S 0 1 ^ p}).topologicalClosure = N at *
  have KU := sup_le (kn.trans kU) (inf_le_right (a := t.range))
  obtain ⟨p0, p1⟩ := (K.absoluteValue_prime_pos_le_half cv).imp_right (·.trans_lt two_inv_lt_one)
  have x1 : v (D x) = 1 := by rw [dx, v.map_one]
  have lm : ∀ {m R}, HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup m R → m ∈ fx (Qb p) T.af U.toOpenSubgroup ∧ v m ≤ 1 := fun ⟨_, _, ⟨y, k, e⟩, _⟩ => by simpa only [pow_one, ← e, x1] using logDeriv_kummerRoot_mem_and_abv_le z sm k
  have kl : ∀ {m}, HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup m ⊥ → ∃ l : U.toSubgroup →* Multiplicative ℤ_[p], HasUnitResiduesAt S ∅ l ∧ IsLeadApproximation T v D ζ l m 1 := fun ⟨_, l, y, g, h⟩ => ⟨l, hasUnitResiduesAt_empty_iff.2 ⟨g.1, fun i q x d w =>
    (Subgroup.mem_map_iff_mem Subtype.val_injective).1 (show d.1 ∈ l.ker.map U.toSubgroup.subtype from w ▸ conj_cusp_mem_of_isClosed (K := l.ker.map U.toSubgroup.subtype) (i := i) (q := q) (U.isClosed.isClosedMap_subtype_val _ (isClosed_eq g.1 continuous_const)) ⟨⟨_, kU (re.2.2.1 i q)⟩, (h i q _ rfl).2 id, rfl⟩ x)⟩, g⟩
  have xs : ∀ (O : OpenSubgroup Y.Q) (e : O.toSubgroup →* Multiplicative ℤ_[p]) ξ ρ, O ≤ U.toOpenSubgroup → N ⊔ t.range ⊓ U.toSubgroup ≤ O.toSubgroup → ClassKillsSubgroup N e → v ξ ≤ ρ → IsLeadApproximation T v D ζ e ξ ρ →
      ξ ∈ LeadsOfSize T v D ζ (N ⊔ t.range ⊓ U.toSubgroup) ρ := fun O e ξ ρ u w k l g => (exists_lead_killing_sup_range_inf na cv z (hs O) re.2.1 kU ur u (le_sup_right.trans w) kn k g).elim fun E h => ⟨O, E, w, le_top, h.1, fun _ => ⟨l, (one_mul ρ).symm ▸ h.2⟩⟩
  have kp : ∀ {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]}, ClassKillsSubgroup N e → ∀ n : ℕ, ClassKillsSubgroup N (e ^ n) := fun k n => ⟨k.1, k.2.1.pow n, fun d o => (congrArg (· ^ n) (k.2.2 d o)).trans (one_pow n)⟩
  have x0 : ∀ ρ > 0, 0 ∈ LeadsOfSize T v D ζ (N ⊔ t.range ⊓ U.toSubgroup) ρ := fun ρ o => xs _ 1 0 ρ le_rfl KU ⟨kn.trans kU, continuous_const, fun _ _ => rfl⟩ (v.map_zero.trans_le o.le)
    (w_ex na cv z sm continuous_const (.of_forall fun n => ⟨1, ⟨one_ne_zero, fun d => by rw [pow_appr_eq_pow_of_toZModPow_eq (a := 0) (z n).1.pow_eq_one (by simp)]; simp⟩, by simpa⟩))
  have q0 := fun n => pow_ne_zero n hp.1.ne_zero
  have sml : ∀ {c d : T.KK} {n}, v c < 1 → n ≠ 0 → v d ≤ 1 → v (d * c ^ n) < 1 := fun u n w => (st_mul w (v.map_pow _ _).le).trans_lt (pow_lt_one₀ (v.nonneg _) u n)
  have z2 : ∀ c, v c < 1 → ∃ ξ ∈ LeadsOfSize T v D ζ (N ⊔ t.range ⊓ U.toSubgroup) 1, v (ξ ^ p ^ (b + 1) - c) < 1 := fun c u => ⟨0, x0 1 one_pos, by rwa [zero_pow (q0 _), zero_sub, v.map_neg]⟩
  have P1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.1.one_lt
  by_cases dg : b ≠ 0 ∧ v m < 1
  · exact z2 _ (by rw [mul_assoc, mul_comm]; exact sml dg.2 (mul_ne_zero (Nat.sub_ne_zero_of_lt (one_lt_pow₀ hp.1.one_lt dg.1)) hp.1.ne_zero) (st_mul (st_p1 (lm L').2 _) (lm L'').2))
  refine (lm L').2.eq_or_lt.elim (fun m1 => ?_) fun o => z2 _ (by rw [mul_right_comm]; exact sml o P1 (st_mul (st_p1 (lm L).2 _) (lm L'').2))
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
    exact ⟨E, y, _, w, ⟨fun q d o => (e3 _ q d o).trans ((h 0 q d o).2 (hR 0 q).2), f2, i, q, cusp_totally_ramified_of_isUnit E b (kU (re.2.2.1 i q)) (by rw [e3 i q _ rfl]; exact (h i q _ rfl).1 o)⟩, rfl,
      c.one na (m0.antisymm (not_lt.1 fun o => dg ⟨b0, o⟩)), c.pow na _⟩
  obtain ⟨oB, _, -, -, b1, b2⟩ := exists_lead_hasSameResidue_in_layer na cv z sm fn y1 y3 (y4.trans x1.symm)
  let B : OpenSubgroup Y.Q := ⟨_, oB⟩
  have BU : B.toSubgroup ≤ U.toSubgroup := Subgroup.map_subtype_le _
  have c0 : ∀ q, cu S 0 q ∈ B.toSubgroup := fun q => (mem_mapsIntoFinitePadicExtension_iff_dvd ⟨_, kU (re.2.2.1 _ q)⟩).2 (by rw [y0 q _ rfl]; simp)
  have KB : N ⊔ t.range ⊓ U.toSubgroup ≤ B.toSubgroup := sup_le (kk _ B.isClosed (fun i q => (mem_mapsIntoFinitePadicExtension_iff_dvd (⟨_, kU (re.2.2.1 _ q)⟩ ^ p ^ a)).2 (by rw [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_pow]; exact (pow_dvd_pow _ ba).mul_right _))
    fun q => pow_mem (c0 q) _) fun d o => (mem_mapsIntoFinitePadicExtension_iff_dvd ⟨d, o.2⟩).2 (by rw [y2 _ o.1]; simp)
  rw [y4] at b2
  have ω0 : ω ≠ 0 := v.ne_zero_iff.1 (by simp [y4])
  obtain ⟨l'', j₀, g₀⟩ := kl L''
  obtain ⟨e'', j'', n''⟩ := (nr p Y γ r S t re U.toOpenSubgroup l'' j₀).1 B i q BU (mapsIntoFinitePadicExtension_subgroupOf_normal A b) yc
  obtain ⟨μ'', g'', c''⟩ := b2 l'' m'' e'' j''.1.2.1 (isNorm_mod_prime_of_isNorm n'') g₀ (lm L'').2
  have rt : ∀ {c d : T.KK} {n}, HasSameResidue v (c ^ p ^ n) d → v c ≤ 1 := fun h => (pow_le_one_iff_of_nonneg (v.nonneg _) (q0 _)).1 (v.map_pow _ _ ▸ h.le na)
  have up : ∀ {μ m}, HasSameResidue v ((μ / ω) ^ p ^ b) (m / ω) → HasSameResidue v (μ ^ p ^ b) (ω ^ (p ^ b - 1) * m) := fun {μ m} h => by
    convert h.mul na (.rf (st_p1 y4.le (p ^ b))) using 1
    · rw [← mul_pow, div_mul_cancel₀ _ ω0]
    rw [← pow_sub_one_mul (q0 b) ω]; field_simp
  replace c'' := up c''
  by_cases hR' : R' = ⊥
  · obtain rfl := hc.resolve_right (not_not.2 hR')
    refine ⟨μ'', xs B _ _ 1 BU KB (kp (kz B e'' (le_sup_left.trans KB) j'') _) (rt c'') g'', ?_⟩
    convert ((c''.tr na (y5.mul na (.rf (lm L'').2))).pow na p).2 using 3
    · rw [pow_succ, pow_mul]
    · rw [mul_pow, ← pow_mul, mul_assoc, pow_sub_one_mul hp.1.ne_zero]
  have kn' : CuspidalMarkPowerSubgroup S a ≤ t.ker := kN.trans kn
  obtain ⟨-, l', -, g', h'⟩ := L'
  have kl' : ClassKillsSubgroup (CuspidalMarkPowerSubgroup S a) l' := ⟨kn'.trans kU, g'.1, fun d w => (Subgroup.mem_map_iff_mem Subtype.val_injective).1 (cuspidalMarkPowerSubgroup_le_of_isClosed (K := l'.ker.map U.toSubgroup.subtype) (U.isClosed.isClosedMap_subtype_val _ (isClosed_eq g'.1 continuous_const))
    (fun i q => pow_mem (Subgroup.mem_map_of_mem U.toSubgroup.subtype (K := l'.ker) (x := ⟨_, kU (re.2.2.1 _ q)⟩) ((h' _ q _ rfl).2 fun u => i.succ_ne_zero ((hR _ q).1 u))) _) w)⟩
  obtain ⟨e', ce', ke', n'⟩ := exists_continuousHom_norm_lift fk BU (kN.trans (le_sup_left.trans KB)) kl'
  obtain ⟨μ', g', c'⟩ := b2 l' m' e' ce' (isNorm_mod_prime_of_isNorm n') g' m1.le
  replace c' := up c'
  obtain ⟨i₁, q₁, o₁⟩ : ∃ i q, R' i q := by_contra fun o => hR' (funext₂ fun i q => eq_false fun u => o ⟨i, q, u⟩)
  obtain rfl := (hR i₁ q₁).1 o₁
  obtain ⟨g₁, -, hB, u₁⟩ := exists_conj_isUnit_of_isUnit_norm (isNorm_mod_prime_of_isNorm n') (mapsIntoFinitePadicExtension_subgroupOf_normal A b) (c0 q₁) (kU (re.2.2.1 0 q₁)) ((h' 0 q₁ _ rfl).1 o₁)
  have r0 := pow_pos p0 b
  have l0 : (p : T.KK) ^ b ≠ 0 := pow_ne_zero _ (v.pos_iff.1 p0)
  have sc : ∀ c, v c < (v p ^ b)⁻¹ ↔ v (p ^ b * c) < 1 := fun c => by rw [v.map_mul, v.map_pow, ← one_div, lt_div_iff₀' r0]
  have sB : v (p ^ b * D (s B)) ≤ 1 := by simpa only [map_div₀, y4, div_one] using (b1 _ (hs B).1.1 (hs B).1.2.1).2.1
  have sk : v (p ^ 1 * D (s B)) < (v p ^ b)⁻¹ := (sc _).2 (by rw [mul_left_comm, mul_comm]; exact sml p1 one_ne_zero sB)
  have dn : ∀ {e : B.toSubgroup →* Multiplicative ℤ_[p]} {μ}, IsLeadApproximation T v D ζ (e ^ p ^ b) μ 1 → IsLeadApproximation T v D ζ e (μ / p ^ b) (v p ^ b)⁻¹ := fun g => (lead_pow_prime_pow_iff cv z b).1 (by rwa [mul_div_cancel₀ _ l0, mul_inv_cancel₀ r0.ne'])
  have fm : ∀ {e : B.toSubgroup →* Multiplicative ℤ_[p]} {μ u}, v μ ≤ 1 → IsLeadApproximation T v D ζ e (μ / p ^ b) (v p ^ b)⁻¹ → Km T ζ e 1 u → HasSameResidue v (p ^ b * (p ^ 1 * D u / u)) μ := fun l g h =>
    ⟨l, by simpa only [mul_sub, mul_div_cancel₀ _ l0] using (sc _).1 (abv_logDeriv_kummerRoot_sub_lead_lt na cv z (hs B) g h sk)⟩
  obtain ⟨f, f1, f2⟩ := exists_div_comp_eq_one_on_range re.2.1 kU BU (le_sup_right.trans KB) ce'
  have e2 := lead_div_comp_inclusion na cv z (hs B) ur BU f1 (dn g')
  have e3 : ∀ d : B.toSubgroup, t d.1 = 1 → (e' / f.comp (Subgroup.inclusion BU)) d = e' d := fun d o => (congrArg (e' d / ·) (f1.2.2 (Subgroup.inclusion BU d) o)).trans (div_one _)
  generalize e' / f.comp (Subgroup.inclusion BU) = E at f2 e2 e3
  obtain ⟨u, hu⟩ := CurveTowers.U.exists_km_of_continuous_openSubgroup (T := T) z _ E e2.1 1
  replace c' := ((fm (rt c') e2 hu).pow na _).tr na c'
  obtain ⟨θ1, θ2⟩ := logDeriv_kummerRoot_mem_and_abv_le z (hs B) hu
  generalize hθ : (p : T.KK) ^ 1 * D u / u = θ at c' θ1 θ2
  have A1 : v (ω ^ (p ^ b - 1) * m') = 1 := by simp [y4, m1]
  have θ3 : v (p ^ b * θ) = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (q0 b)).1 (v.map_pow _ _ ▸ c'.one na A1)
  have θ4 : v θ = (v p ^ b)⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← v.map_pow, ← v.map_mul, θ3])
  have θ5 : v θ = v (D (s B)) := θ2.antisymm (le_of_mul_le_mul_left (by rw [← v.map_pow, ← v.map_mul, ← v.map_mul, θ3]; exact sB) r0)
  have θ0 : θ ≠ 0 := v.pos_iff.1 (θ4 ▸ inv_pos.2 r0)
  obtain ⟨oO, -, -, -, -, o2⟩ := exists_lead_hasSameResidue_in_layer na cv z (hs B) fn hu hθ.symm θ5
  let O : OpenSubgroup Y.Q := ⟨_, oO⟩
  have OB : O.toSubgroup ≤ B.toSubgroup := Subgroup.map_subtype_le _
  have KO : N ⊔ t.range ⊓ U.toSubgroup ≤ O.toSubgroup := sup_le (kk _ O.isClosed (fun i q => (mem_mapsIntoFinitePadicExtension_iff_dvd ⟨_, KB (Subgroup.mem_sup_left (kN (cusp_pow_mem_cuspidalMarkPowerSubgroup i q a)))⟩).2 (by rw [e3 _ (kn' (cusp_pow_mem_cuspidalMarkPowerSubgroup i q a)), ke' _ (cusp_pow_mem_cuspidalMarkPowerSubgroup i q a)]; simp))
    fun q => (mem_mapsIntoFinitePadicExtension_iff_dvd (⟨_, c0 q⟩ ^ p)).2 (by rw [map_pow, toAdd_pow, nsmul_eq_mul, pow_one]; exact dvd_mul_right _ _)) fun d o => (mem_mapsIntoFinitePadicExtension_iff_dvd ⟨d, KB (Subgroup.mem_sup_right o)⟩).2 (by rw [f2 _ o.1]; simp)
  have u₂ : IsUnit (E ⟨_, c0 (g₁ * q₁)⟩).toAdd := by
    rw [e3 _ (re.2.2.1 0 _)]
    convert u₁ using 4
    simp [cu, mul_assoc]
  obtain ⟨E₂, n0, n1⟩ := (nr p Y γ r S t re B e'' j'').1 O 0 (g₁ * q₁) OB (mapsIntoFinitePadicExtension_subgroupOf_normal E 1) (cusp_totally_ramified_of_isUnit E 1 (c0 _) u₂)
  obtain ⟨ν, n2, n3⟩ := o2 e'' (μ'' / p ^ b) E₂ n0.1.2.1 (isNorm_mod_prime_of_isNorm n1) (θ4 ▸ dn g'') (by rw [θ4, map_div₀, v.map_pow, div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_pos.2 r0).le (rt c''))
  have f5 := (lead_pow_prime_pow_iff (O := O) cv z b).2 n2
  rw [θ4, mul_inv_cancel₀ r0.ne'] at f5
  have H1 : HasSameResidue v ((p ^ b * ν) ^ p) (μ'' * (p ^ b * θ) ^ (p - 1)) := by
    convert n3.mul na (.rf (st_p1 θ3.le p)) using 1
    · rw [pow_one, ← mul_pow]
      congr 1
      field_simp
    · rw [← pow_sub_one_mul hp.1.ne_zero (p ^ b * θ)]
      field_simp
  have E1 : ((p ^ b * ν) ^ p) ^ p ^ b = (p ^ b * ν) ^ p ^ (b + 1) := by rw [← pow_mul, pow_succ']
  have E2 : (μ'' * (p ^ b * θ) ^ (p - 1)) ^ p ^ b = μ'' ^ p ^ b * ((p ^ b * θ) ^ p ^ b) ^ (p - 1) := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (p - 1)]
  have E3 : m ^ (p ^ b - 1) * m'' * (m ^ (p ^ b - 1) * m') ^ (p - 1) = m ^ ((p ^ b - 1) * p) * m' ^ (p - 1) * m'' := by
    rw [pow_mul, ← pow_sub_one_mul hp.1.ne_zero (m ^ (p ^ b - 1)), mul_pow]
    ring
  have H2 : HasSameResidue v ((p ^ b * ν) ^ p ^ (b + 1)) (m ^ ((p ^ b - 1) * p) * m' ^ (p - 1) * m'') := by
    rw [← E1, ← E3]
    refine HasSameResidue.tr na (HasSameResidue.tr na ?_ (c''.mul na (c'.pow na (p - 1)))) ((y5.mul na (.rf (lm L'').2)).mul na ((y5.mul na (.rf m1.le)).pow na (p - 1)))
    rw [← E2]
    exact H1.pow na (p ^ b)
  exact ⟨_, xs O _ _ 1 (OB.trans BU) KO (kp (kp (kz O E₂ (le_sup_left.trans KO) n0) _) _) (rt H2) f5, H2.2⟩
end ProPGrothendieck.CurveTowers.W
