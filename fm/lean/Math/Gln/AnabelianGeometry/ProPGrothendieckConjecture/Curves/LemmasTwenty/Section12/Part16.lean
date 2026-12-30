import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Lemmas

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.C (c3H c5_ad val_sub_le_of_le val_add_lt_of_lt pow_prime_pow_add_of_compatible_roots inv_prime_lt_one₄)
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_subring_localDiscRegularFunctions (pt : LocalDiscPointsLemma) : AW fun p _ _ T v D _ _ => ∀ W s, IsUnbranchedDiscParameter₂ T v D W s → ∃ R : Subring T.KK, (∀ a, a ∈ LocalDiscRegularFunctions T W ↔ a ∈ R) ∧ s ∈ R ∧ (∀ a ∈ R, D a / D s ∈ R) ∧ ∀ z, IsLocalDiscPoint T W z → c3H v R z ∧ ‖z s‖ < 1 := by
  intro p _ Y T v D x ζ O na vc sx dx iv inn hz W s co
  obtain ⟨p1, -, p2, p3⟩ := pt p Y T v D x ζ O na vc sx dx iv inn hz W s co
  obtain ⟨R, e⟩ : ∃ R : Subring T.KK, ∀ a, a ∈ LocalDiscRegularFunctions T W ↔ a ∈ R := ⟨⨅ V ∈ {V | PlaceLiesInLocalDisc p W V}, V.toSubring, fun a => by simp [p2, Subring.mem_iInf]⟩
  obtain ⟨-, un, -, -, -, m, -⟩ := co.dk
  exact ⟨R, e, (e s).1 ⟨1, one_ne_zero, by rw [one_smul]; exact isIntegral_algebraMap (x := (⟨s, m⟩ : W.A))⟩, by simpa only [e] using p1,
    fun z n => ⟨⟨fun c => (e _).1 ((p2 _).2 fun V h => h.1.2 _ (isAlgebraic_algebraMap c)), n.1, fun a b => (n.2.1 _ ((e _).2 a) _ ((e _).2 b)).1, fun a b => (n.2.1 _ ((e _).2 a) _ ((e _).2 b)).2,
      fun a => (p3 z n).1 _ ((e _).2 a)⟩, n.2.2 s m un.2.1⟩⟩
theorem exists_isLocalFormApproximation (mx : LocalPoleRemovalLemma) (ky : LocalKummerRootsExist) : AW fun p _ _ T v D ζ H => ∀ W s, IsUnbranchedDiscParameter₂ T v D W s → ∀ (l : H →* Multiplicative ℤ_[p]), Continuous l → ∀ r > 0, ∃ a, IsLocalFormApproximation T v D ζ W s l a r := by
  intro p hp Y T v D x ζ O na vc sx dx iv inn hz W s co l cl r r0
  obtain ⟨_, -, C, mx⟩ := mx p Y T v D x ζ O na vc sx dx iv inn hz W s co
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt (C / r) (show (1 : ℝ) < p by exact_mod_cast hp.out.one_lt)
  obtain ⟨y, km⟩ := (ky p Y T v D x ζ O na vc sx dx iv inn hz n).1 l cl
  obtain ⟨a, ⟨a1, a2, a3, a4⟩, -⟩ := mx l n y cl km
  have := hp.out.pos
  exact ⟨a, a1, a2, a3, a4.mono fun m k y o => (k y o).trans ((div_lt_comm₀ r0 (by positivity)).1 h)⟩
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} (T : LocalGaloisTower (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (ζ : ℕ → Qb p)
def isFormNearOnSubgroup (O : Subgroup Y.Q) (G : Y.Q → ℤ_[p]) (ξ : T.KK) (r : ℝ) : Prop := ∀ᶠ m in atTop, ∃ y ≠ 0, (∀ d ∈ O, T.af d y = ζ m ^ (G d).appr m • y) ∧ v (p ^ m * D y / y - ξ) ≤ r
def towerActionEndomorphism (t : Y.Q) : Module.End (Qb p) T.KK := ⟨⟨T.af t, map_add _⟩, section12_lemma23 T t⟩
theorem towerActionEndomorphism_pow (t : Y.Q) (n : ℕ) (a) : (towerActionEndomorphism T t ^ n) a = T.af (t ^ n) a := by
  induction n with
  | zero => simp
  | succ n i => rw [pow_succ', pow_succ', Module.End.mul_apply, i, map_mul]; rfl
def characterLevelOpenSubgroup {τ : Y.Q →* Multiplicative ℤ_[p]} (c : Continuous τ) (k : ℕ) : OpenSubgroup Y.Q := ⟨CyclicTowerLevel₂ τ k, by
  convert (FreeQuotientUniqueCurveFinGen.a2_op k).preimage (continuous_toAdd.comp c) using 1
  exact Set.ext fun d => Ideal.mem_span_singleton⟩
theorem exists_character_of_localSubgroupMap {H : Subgroup Y.Q} {G : Y.Q → ℤ_[p]} (h : LocalSubgroupMapCondition H G) : ∃ g : H →* Multiplicative ℤ_[p], Continuous g ∧ ∀ d, (g d).toAdd = G d :=
  ⟨MonoidHom.mk' (fun d => ofAdd (G d)) fun a b => congrArg ofAdd (h.2 _ a.2 _ b.2), continuous_ofAdd.comp h.1.domRestrict, fun _ => rfl⟩
theorem exists_eq_conj_sub_add_prime_smul {H : Subgroup Y.Q} [n : H.Normal] {w e : Y.Q → ℤ_[p]} {t : Y.Q} (h : LocalSubgroupMapCondition H w) (k : LocalSubgroupMapCondition H e) (o : ∀ d ∈ H, (p : ℤ_[p]) ∣ w d - (cj t - 1) e d) :
    ∃ g, LocalSubgroupMapCondition H g ∧ ∀ d ∈ H, w d = (cj t e + (-1 : ℤ) • e + (p : ℤ) • g) d := by
  choose! g hg using o
  replace hg : ∀ d ∈ H, w d - (e (t⁻¹ * d * t) - e d) = p * g d := hg
  refine ⟨g, ⟨Topology.IsInducing.subtypeVal.continuousOn_iff.2 (((continuous_subtype_val.comp_continuousOn (h.1.sub ((k.1.comp (f := fun d => t⁻¹ * d * t) (by fun_prop) fun d m => n.conj_mem' d m t).sub k.1))).div_const
    (p : ℚ_[p])).congr fun d m => eq_div_of_mul_eq (NeZero.ne _) ?_), fun a i b j => mul_left_cancel₀ (NeZero.ne (p : ℤ_[p])) ?_⟩, fun d m => ?_⟩
  · exact (mul_comm _ _).trans (Eq.trans (by rw [PadicInt.coe_mul, PadicInt.coe_natCast]; rfl) (congrArg Subtype.val (hg d m).symm))
  · rw [mul_add, ← hg a i, ← hg b j, ← hg _ (mul_mem i j), h.2 a i b j, k.2 a i b j, show t⁻¹ * (a * b) * t = t⁻¹ * a * t * (t⁻¹ * b * t) by group, k.2 _ (n.conj_mem' a i t) _ (n.conj_mem' b j t)]
    ring
  · change _ = e (t⁻¹ * d * t) + (-1 : ℤ) • e d + (p : ℤ) • g d
    rw [neg_one_zsmul, natCast_zsmul, nsmul_eq_mul, ← hg d m]
    ring
variable {T v D ζ} {O O' : Subgroup Y.Q} {G G' : Y.Q → ℤ_[p]} {ξ η μ : T.KK} {r r' : ℝ} {e : O →* Multiplicative ℤ_[p]} {t : Y.Q}
theorem isFormNearOnSubgroup.of (ky : ∀ m, ∃ y, Km T ζ e m y) (h : IsLocalLeadApproximation T v D ζ e ξ r) (k : ∀ d, (e d).toAdd = G d) : isFormNearOnSubgroup T v D ζ O G ξ r :=
  h.2.mono fun m o => (ky m).imp fun y i => ⟨i.1, fun d j => k ⟨d, j⟩ ▸ i.2 ⟨d, j⟩, (o y i).le⟩
theorem isFormNearOnSubgroup.res (h : isFormNearOnSubgroup T v D ζ O G ξ r) (l : O' ≤ O) (k : ∀ d ∈ O', G' d = G d) (o : r ≤ r') : isFormNearOnSubgroup T v D ζ O' G' ξ r' :=
  Eventually.mono h fun _ => Exists.imp fun _ i => ⟨i.1, fun d j => k d j ▸ i.2.1 d (l j), i.2.2.trans o⟩
theorem isFormNearOnSubgroup.cj [n : O.Normal] (dc : ∀ d a, D (T.af d a) = T.af d (D a)) (iv : ∀ d a, v (T.af d a) = v a) (h : isFormNearOnSubgroup T v D ζ O G ξ r) : isFormNearOnSubgroup T v D ζ O (cj t G) (T.af t ξ) r :=
  Eventually.mono h fun m ⟨y, a, b, c⟩ => ⟨T.af t y, (map_ne_zero _).2 a, fun d j => by
    have := congrArg (T.af t) (b _ (n.conj_mem' d j t))
    rwa [section12_lemma23, ← RingAut.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left, map_mul, RingAut.mul_apply] at this, by
      rw [← iv t] at c
      simpa only [map_sub, map_div₀, map_mul, map_pow, map_natCast, dc] using c⟩
variable (na : IsNonarchimedean v) (hz : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m)
include hz in
theorem isFormNearOnSubgroup.zs (h : isFormNearOnSubgroup T v D ζ O G ξ r) (a : ℤ) : isFormNearOnSubgroup T v D ζ O (a • G) (a • ξ) (v a * r) := Eventually.mono h fun m ⟨y, i, j, k⟩ => ⟨y ^ a, zpow_ne_zero _ i, fun d o => by
  let χ : Multiplicative ℤ_[p] →* Qb p := ⟨⟨fun a => ζ m ^ a.toAdd.appr m, by rw [pow_appr_eq_pow_of_toZModPow_eq (a := 0) (hz m).1.pow_eq_one (by simp), pow_zero]⟩, fun a b => xa_appr (hz m).1.pow_eq_one _ _⟩
  rw [map_zpow₀, j d o, show ζ m ^ ((a • G) d).appr m = _ from map_zpow χ (ofAdd (G d)) a, Algebra.smul_def, Algebra.smul_def, mul_zpow, map_zpow₀]
  rfl, le_of_eq_of_le ((congrArg v (by
    have := zpow_ne_zero a i
    rw [D.leibniz_zpow, zsmul_eq_mul, zsmul_eq_mul, smul_eq_mul, zpow_sub_one₀ i]
    field_simp)).trans (map_mul v _ _)) (mul_le_mul_of_nonneg_left k (v.nonneg _))⟩
include na
theorem absoluteValue_one_add_eq_one {a : T.KK} (h : v a < 1) : v (1 + a) = 1 := (c5_ad na (map_one v).le h.le).antisymm (not_lt.1 fun o => by simpa using val_add_lt_of_lt na o ((v.map_neg a).trans_lt h))
theorem isLocalLeadApproximation_unique (ky : ∀ m, ∃ y, Km T ζ e m y) (h : IsLocalLeadApproximation T v D ζ e ξ r) (k : IsLocalLeadApproximation T v D ζ e η r') (l : r' ≤ r) : v (ξ - η) < r := by
  obtain ⟨m, h, k⟩ := (h.2.and k.2).exists
  obtain ⟨y, o⟩ := ky m
  exact lt_of_eq_of_lt (congrArg v (by ring)) (val_add_lt_of_lt na ((v.map_sub _ _).trans_lt (h y o)) ((k y o).trans_le l))
theorem isFormNearOnSubgroup.fin (h : isFormNearOnSubgroup T v D ζ O G ξ r) (k : IsLocalLeadApproximation T v D ζ e η r) (o : ∀ d, (e d).toAdd = G d) : v (η - ξ) ≤ r := by
  obtain ⟨m, ⟨y, a, b, c⟩, k⟩ := (Eventually.and h k.2).exists
  simpa using val_sub_le_of_le na c (k y ⟨a, fun d => o d ▸ b d d.2⟩).le
include hz
theorem isFormNearOnSubgroup.add (h : isFormNearOnSubgroup T v D ζ O G ξ r) (k : isFormNearOnSubgroup T v D ζ O G' η r) : isFormNearOnSubgroup T v D ζ O (G + G') (ξ + η) r := (Eventually.and h k).mono fun m ⟨⟨y, a, b, c⟩, z, i, j, l⟩ =>
  ⟨y * z, mul_ne_zero a i, fun d o => by rw [map_mul, b d o, j d o, smul_mul_smul_comm, Pi.add_apply, xa_appr (hz m).1.pow_eq_one], le_of_eq_of_le (congrArg v (by
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring)) (c5_ad na c l)⟩
theorem isFormNearOnSubgroup.aeval [O.Normal] (dc : ∀ d a, D (T.af d a) = T.af d (D a)) (iv : ∀ d a, v (T.af d a) = v a) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (f : T.af t μ = μ) (h : isFormNearOnSubgroup T v D ζ O G (ξ * μ) 1)
    (P : Polynomial ℤ) : isFormNearOnSubgroup T v D ζ O (P.aeval (L.cj t) G) (P.aeval (towerActionEndomorphism T t) ξ * μ) 1 := by
  induction P using Polynomial.induction_on' with
  | add a b i j => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, add_mul]; exact i.add na hz j
  | monomial n a =>
    have : isFormNearOnSubgroup T v D ζ O ((L.cj t ^ n) G) ((towerActionEndomorphism T t ^ n) ξ * μ) 1 := by
      induction n with
      | zero => exact h
      | succ n i =>
        have := i.cj (t := t) dc iv
        rw [map_mul, f] at this
        rwa [pow_succ', pow_succ']
    simp only [Polynomial.aeval_monomial, eq_intCast, ← zsmul_eq_mul, LinearMap.smul_apply, smul_mul_assoc]
    exact (this.zs hz a).res le_rfl (fun _ _ => rfl) (by rw [mul_one, ← map_intCast (algebraMap (Qb p) T.KK), vc]; exact IsUltrametricDist.norm_intCast_le_one _ _)
end
theorem exists_form_near_level_of_tower (ls : AllLocalLayersSmooth) (pt : LocalDiscPointsLemma) (mx : LocalPoleRemovalLemma) (ky : LocalKummerRootsExist) (c2 : C2) (c3 : C3) : ForAllLocalCyclicData fun p _ _ T v D ζ ϱ τ T₀ _ W _ => ‖ϱ 0‖ < 1 → ∀ k U y L, IsLocalLevelParameter T ζ ϱ τ W k U → y = 1 + ϱ k • (U - 1) → L = fx (Qb p) T.af (CyclicTowerLevel₂ τ k) →
    v y = 1 ∧ T.af T₀ (D U / y) = D U / y ∧ hasOperatorNormLE v L (towerActionEndomorphism T T₀) 1 ∧ (∃ θ, (∀ a, θ a = dh T D (ϱ k) U a) ∧ hasOperatorNormLE v L θ 1 ∧ hasOperatorNormLE v L (θ ^ p - ϱ k ^ (p - 1) • θ) (p : ℝ)⁻¹ ∧
      ∀ i < k, hasOperatorNormLE v L (towerActionEndomorphism T T₀ ^ p ^ i - 1 - ((ζ (k - i) - 1) / ϱ k) • θ) (‖(ζ (k - i) - 1) / ϱ k‖ ^ 2)) ∧ ∀ G, LocalSubgroupMapCondition (CyclicTowerLevel₂ τ k) G → ∃ φ ∈ L, dh T D (ϱ k) U φ ∈ LocalDiscRegularFunctions T W ∧ v φ ≤ 1 ∧
        IsFormNearOnSubgroup₂ T v D ζ (CyclicTowerLevel₂ τ k) G (φ * D U / y) 1 ∧ isFormNearOnSubgroup T v D ζ (CyclicTowerLevel₂ τ k) G (φ * (D U / y)) 1 := by
  intro p hp Y T v D x ζ O na vc sx dx iv inn hz ϱ τ T₀ m r1 r2 r3 mL vm ld t1 W s co wm r4 k U y L uk hy hL
  obtain ⟨R, eR, -, dR, zR⟩ := exists_subring_localDiscRegularFunctions pt p Y T v D x ζ O na vc sx dx iv inn hz W s co
  obtain ⟨u1, u2, u3, u4, -⟩ := ((c3 p Y T v D x ζ O na vc sx dx iv inn hz ϱ τ T₀ m r1 r2 r3 mL vm ld t1 W s co wm).2 k uk.1).2 U uk
  obtain ⟨z, pz, -⟩ := (u4 1).1 (by simp)
  have cm := (zR z pz.1).1.cm
  have dc := (ls p Y T v D x ζ O na vc sx dx iv inn hz).1
  have cτ : Continuous τ := ld.1.comp (continuous_id.subtype_mk fun _ => trivial)
  have nm : (CyclicTowerLevel₂ τ k).Normal := Subgroup.Normal.comap inferInstance _
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.out.pos)
  have r5 : (p : ℝ)⁻¹ ≤ ‖ϱ 0‖ := r2.trans (pow_le_of_le_one (norm_nonneg _) r1 (NeZero.ne _))
  have r6 : ‖ϱ k‖ < 1 := by rwa [← pow_prime_pow_add_of_compatible_roots (fun n => (r3 n).1) 0 k, zero_add, norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)] at r4
  have r7 : ϱ k ≠ 0 := fun o => (p0.trans_le r5).ne (by rw [← u3, o, norm_zero, mul_zero])
  have vy : v y = 1 := hy ▸ absoluteValue_one_add_eq_one na (by rw [absoluteValue_smul_field vc]; exact (mul_le_of_le_one_right (norm_nonneg _) (val_sub_le_of_le na u1.le (map_one v).le)).trans_lt r6)
  have y0 : y ≠ 0 := hy ▸ uk.2.1.1
  have vU : 1 ≤ v (D U) := by
    rw [← u3, map_mul, map_pow, absoluteValue_prime_eq_inv₂ vc] at r5
    exact (le_mul_iff_one_le_right p0).1 ((r5.trans (mul_le_of_le_one_right (by positivity) r6.le)).trans (mul_le_mul_of_nonneg_right (pow_le_of_le_one p0.le inv_prime_lt_one₄.le uk.1) (v.nonneg _)))
  have U0 : D U ≠ 0 := v.pos_iff.1 (one_pos.trans_le vU)
  have d0 : D s ≠ 0 := fun o => by simp [o] at wm
  have fU (d) : T.af d (D U / y) = D U / y := by
    have a : D U = (ϱ k)⁻¹ • D y := by simp [hy, r7]
    have b : T.af d y = _ • y := hy ▸ uk.2.1.2 ⟨d, trivial⟩
    rw [a, map_div₀, section12_lemma23, ← dc, b, D.map_smul, smul_comm, Algebra.smul_def, Algebra.smul_def _ y, mul_div_mul_left _ _ ((map_ne_zero _).2 (pow_ne_zero _ ((hz k).1.ne_zero (NeZero.ne _))))]
  have mem (a) : a ∈ L ↔ ∀ d ∈ CyclicTowerLevel₂ τ k, T.af d a = a := hL ▸ section12_lemma19 T _ a
  obtain ⟨sm, c2⟩ := c2 p Y T v D x ζ O na vc sx dx iv inn hz ϱ τ T₀ m r1 r2 r3 mL vm ld t1 U k uk.1 uk.2.1 u1.le (hy ▸ vy)
  rw [← hL] at sm c2
  have te (a) : dh T D (ϱ k) U a = D a / (D U / y) := by rw [dh, ← hy, div_div_eq_mul_div, mul_comm]
  have μL : D U / y ∈ L := (mem _).2 fun d _ => fU d
  have vμ : v (D U / y) = v (D U) := by rw [map_div₀, vy, div_one]
  have mR (a) (o : a ∈ R) : a * D s / (D U / y) ∈ R := by
    rw [div_div_eq_mul_div, mul_div_right_comm, mul_div_assoc, hy, Algebra.smul_def]
    exact mul_mem (mul_mem o ((eR _).1 u2)) (add_mem (one_mem _) (mul_mem (cm _) (sub_mem ((eR _).1 uk.2.2.1) (one_mem _))))
  have nT : hasOperatorNormLE v L (towerActionEndomorphism T T₀) 1 := ⟨zero_le_one, fun a o => ⟨(mem _).2 fun d j => by
    have := congrArg (T.af T₀) ((mem a).1 o _ (nm.conj_mem' d j T₀))
    rwa [← RingAut.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left, map_mul, RingAut.mul_apply] at this, ((iv _ a).trans (one_mul _).symm).le⟩⟩
  have eθ (a) : ((D U / y)⁻¹ • D).toLinearMap a = dh T D (ϱ k) U a := by rw [te, div_eq_inv_mul (D a)]; rfl
  have nθ : hasOperatorNormLE v L ((D U / y)⁻¹ • D).toLinearMap 1 := ⟨zero_le_one, fun a o => by
    rw [eθ, te, map_div₀, vμ, one_mul, div_le_iff₀ (one_pos.trans_le vU)]
    exact ⟨div_mem (sm.2.2.2.2 a o).1 μL, (sm.2.2.2.2 a o).2⟩⟩
  refine ⟨vy, fU _, nT, ⟨_, eθ, nθ, hasOperatorNormLE_derivation_pow_prime_sub na vc Y.odd sm nθ r7 r6.le ((eθ U).trans (mul_div_cancel_right₀ _ U0)), fun i l => ⟨by positivity, fun a o => ?_⟩⟩, fun G h => ?_⟩
  · refine ⟨sub_mem (sub_mem ((nT.pow _).2 a o).1 o) (L.smul_mem (nθ.2 a o).1), ?_⟩
    rw [LinearMap.sub_apply, LinearMap.sub_apply, towerActionEndomorphism_pow, LinearMap.smul_apply, eθ]
    exact c2 a o i l
  obtain ⟨g, g1, g2⟩ := exists_character_of_localSubgroupMap h
  obtain ⟨a, a1, a2, a3⟩ := exists_isLocalFormApproximation mx ky p Y T v D x ζ (characterLevelOpenSubgroup cτ k) na vc sx dx iv inn hz W s co g g1 1 one_pos
  replace ky := fun n => (ky p Y T v D x ζ (characterLevelOpenSubgroup cτ k) na vc sx dx iv inn hz n).1 g g1
  have e := div_mul_cancel₀ (a * D s) (div_ne_zero U0 y0)
  refine ⟨a * D s / (D U / y), div_mem (mul_mem (hL ▸ a2) ((mem _).2 fun d _ => by rw [← dc, (section12_lemma19 T _ s).1 co.dk.2.1.1 d trivial])) μL, (eR _).2 ?_, ?_, ⟨g, g2, by rwa [mul_div_assoc, e]⟩, e.symm ▸ isFormNearOnSubgroup.of ky a3 g2⟩
  · simpa only [te, div_mul_cancel₀ _ d0] using mR _ (dR _ (mR a ((eR a).1 a1)))
  obtain ⟨n, o⟩ := a3.2.exists
  obtain ⟨w, j⟩ := ky n
  have := kummerBound_le sm ((mem (w ^ p ^ n)).2 fun d i => by
    rw [map_pow, show T.af d w = _ from j.2 ⟨d, i⟩, smul_pow, pow_right_comm, (hz n).1.pow_eq_one, one_pow, one_smul]) (pow_ne_zero _ j.1) 1
  rw [one_mul, one_mul, D.leibniz_pow, ← pow_sub_one_mul (NeZero.ne (p ^ n)) w, nsmul_eq_mul, smul_eq_mul, mul_left_comm, mul_div_mul_left _ _ (pow_ne_zero _ j.1), Nat.cast_pow] at this
  rw [map_div₀, vμ, div_le_one (one_pos.trans_le vU)]
  simpa using val_sub_le_of_le na this ((o w j).le.trans vU)
end ProPGrothendieck.CurveTowers.T.L
