import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Kita
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part15

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter IntermediateField Multiplicative
open ProPGrothendieck.CurveTowers.F (IsSmoothWithCoordinate st_le st_lt st_mul st_p1 st_pow st_O abv_sub_le_of_le g2_nz g2_ap g2_as g2_op derivation_mul_div_mul_eq_add g2_dp abv_mul_logDeriv_le_abv_mul_deriv g2_one s0_holds y_ST)
open ProPGrothendieck.CurveTowers.C (c2S exists_val_eq_norm_of_mem norm_natCast_prime_eq_inv₂ norm_prime_eq_norm_primitiveRoot_sub_one_pow)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime]
theorem c2_num (odd : p ≠ 2) {ϱ : ℕ → Qb p} (h0 : ‖ϱ 0‖ ≤ 1) (h1 : (p : ℝ)⁻¹ ≤ ‖ϱ 0‖ ^ p ^ 2) (h2 : ∀ k, ϱ (k + 1) ^ p = ϱ k) {ζ : Qb p} (z : IsPrimitiveRoot ζ p) :
    (∀ k, ‖ϱ 0‖ ≤ ‖ϱ k‖ ∧ ‖ϱ k‖ ≤ 1 ∧ ‖ζ - 1‖ < ‖ϱ (k + 1)‖) ∧ 0 < ‖(p : Qb p)‖ ∧ ‖(p : Qb p)‖ < ‖ϱ 0‖ ∧ ‖(p : Qb p)‖ ≤ ‖ζ - 1‖ * ‖ϱ 0‖ := by
  have p2 := hp.1.two_le
  have P0 : 0 < ‖(p : Qb p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.1.ne_zero)
  have z1 := (g2_nz z).1
  have z0 := norm_nonneg (ζ - 1)
  have r0 := norm_nonneg (ϱ 0)
  have a : ‖(p : Qb p)‖ ≤ ‖ϱ 0‖ ^ 2 := by rw [norm_natCast_prime_eq_inv₂]; exact h1.trans (pow_le_pow_of_le_one r0 h0 (by nlinarith))
  have b : ‖(p : Qb p)‖ ≤ ‖ζ - 1‖ ^ 2 := by rw [norm_prime_eq_norm_primitiveRoot_sub_one_pow z]; exact pow_le_pow_of_le_one z0 z1.le (by omega)
  have c : ‖(p : Qb p)‖ < ‖ϱ 0‖ := by
    by_contra! h
    have : ‖(p : Qb p)‖ < 1 := b.trans_lt (pow_lt_one₀ z0 z1 two_ne_zero)
    nlinarith
  have d : ∀ k, ‖ϱ 0‖ ≤ ‖ϱ k‖ ∧ ‖ϱ k‖ ≤ 1 := fun k => by
    induction k with
    | zero => exact ⟨le_rfl, h0⟩
    | succ k ih =>
      rw [← h2 k, norm_pow] at ih
      have := (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.1.ne_zero).1 ih.2
      exact ⟨ih.1.trans (pow_le_of_le_one (norm_nonneg _) this hp.1.ne_zero), this⟩
  refine ⟨fun k => ⟨(d k).1, (d k).2, lt_of_pow_lt_pow_left₀ p (norm_nonneg _) ?_⟩, P0, c, le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_⟩
  · rw [← norm_pow (ϱ _), h2]
    exact ((pow_le_pow_of_le_one z0 z1.le (Nat.sub_le p 1)).trans_eq (norm_prime_eq_norm_primitiveRoot_sub_one_pow z).symm).trans_lt (c.trans_le (d k).1)
  · rw [mul_pow, sq ‖(p : Qb p)‖]
    exact mul_le_mul b a P0.le (sq_nonneg _)
theorem c2_low {F : Type} [Field F] [Algebra (Qb p) F] (S : Subsemiring F) (hS : ∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ S) {η : Qb p} (h1 : ‖η‖ ≤ 1) (h2 : ‖(p : Qb p)‖ < ‖η ^ p‖)
    {y : F} (h : η⁻¹ • (y - 1) ∈ S) : (η ^ p)⁻¹ • (y ^ p - 1) ∈ S := by
  have e0 : η ^ p ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h2)
  have e1 : η ≠ 0 := ne_zero_pow hp.1.ne_zero e0
  have hw : y - 1 ∈ S := by
    have := mul_mem (hS η h1) h
    rwa [← Algebra.smul_def, smul_inv_smul₀ e1] at this
  obtain ⟨r, e⟩ := exists_add_pow_prime_eq hp.1 (1 : S) ⟨_, hw⟩
  have e' : (1 + (y - 1)) ^ p = 1 ^ p + (y - 1) ^ p + p * 1 * (y - 1) * r := congrArg Subtype.val e
  rw [add_sub_cancel, one_pow] at e'
  have : (η ^ p)⁻¹ • (y ^ p - 1) = (η⁻¹ • (y - 1)) ^ p + algebraMap _ F ((η ^ p)⁻¹ * p) * ((y - 1) * r) := by
    rw [e', smul_pow, inv_pow, map_mul, map_natCast, Algebra.smul_def, Algebra.smul_def]; ring
  rw [this]
  refine add_mem (pow_mem h _) (mul_mem (hS _ ?_) (mul_mem hw r.2))
  rw [norm_mul, norm_inv]
  exact inv_mul_le_one_of_le₀ h2.le (norm_nonneg _)
end
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : LocalGaloisTower (Qb p) Y.Q} {ζ : ℕ → Qb p} {τ : Y.Q →* Multiplicative ℤ_[p]} {T₀ : Y.Q}
theorem mem_iff_pow_dvd {d : Y.Q} {k : ℕ} : d ∈ CyclicTowerLevel₂ τ k ↔ (p : ℤ_[p]) ^ k ∣ (τ d).toAdd := Ideal.mem_span_singleton
theorem c2_o0 : CyclicTowerLevel₂ τ 0 = ⊤ := eq_top_iff.2 fun d _ => mem_iff_pow_dvd.2 (by simp)
theorem conj_mem_levelSubgroup₅ {d : Y.Q} {k : ℕ} (h : d ∈ CyclicTowerLevel₂ τ k) (g : Y.Q) : g⁻¹ * d * g ∈ CyclicTowerLevel₂ τ k := mem_iff_pow_dvd.2 (by simpa using mem_iff_pow_dvd.1 h)
theorem c2_op (c : Continuous (τ.comp (⊤ : Subgroup _).subtype)) (k : ℕ) : IsOpen (CyclicTowerLevel₂ τ k : Set Y.Q) := by
  obtain ⟨U, h, h'⟩ := g2_op (e := τ) (c.comp (continuous_id.subtype_mk fun _ => trivial)) k
  rwa [show CyclicTowerLevel₂ τ k = U from Subgroup.ext fun d => mem_iff_pow_dvd.trans (h' d).symm]
section
variable (t1 : τ T₀ = ofAdd 1)
include t1
theorem character_generator_pow_toAdd (n : ℕ) : (τ (T₀ ^ n)).toAdd = n := by simp [t1]
theorem c2_sup (k : ℕ) : Subgroup.zpowers (T₀ ^ p ^ k) ⊔ CyclicTowerLevel₂ τ (k + 1) = CyclicTowerLevel₂ τ k := by
  refine le_antisymm (sup_le (Subgroup.zpowers_le.2 (mem_iff_pow_dvd.2 (by rw [character_generator_pow_toAdd t1, Nat.cast_pow]))) fun d o => mem_iff_pow_dvd.2 ((pow_dvd_pow _ k.le_succ).trans (mem_iff_pow_dvd.1 o))) fun d o => ?_
  obtain ⟨t, ht⟩ := mem_iff_pow_dvd.1 o
  rw [← mul_inv_cancel_left ((T₀ ^ p ^ k) ^ t.appr 1) d]
  refine Subgroup.mul_mem_sup (Subgroup.npow_mem_zpowers _ _) (mem_iff_pow_dvd.2 ?_)
  rw [map_mul, map_inv, ← pow_mul, toAdd_mul, toAdd_inv, character_generator_pow_toAdd t1, ht, Nat.cast_mul, Nat.cast_pow, neg_add_eq_sub, ← mul_sub, pow_add]
  exact mul_dvd_mul_left _ (g2_as t 1)
theorem generator_pow_pow_mem_levelSubgroup_succ₃ (k : ℕ) : (T₀ ^ p ^ k) ^ p ∈ CyclicTowerLevel₂ τ (k + 1) := mem_iff_pow_dvd.2 (by rw [← pow_mul, character_generator_pow_toAdd t1, pow_succ]; simp)
end
variable (hz : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m)
include hz
theorem rootOfUnity_add_pow_prime_pow (k j : ℕ) : ζ (k + j) ^ p ^ j = ζ k := by
  induction j with
  | zero => simp
  | succ j i => rw [pow_succ', pow_mul, ← add_assoc, (hz _).2, i]
theorem c2_act (t1 : τ T₀ = ofAdd 1) {k j : ℕ} {y : T.KK} (h : Km T ζ (τ.comp (⊤ : Subgroup _).subtype) (k + j) y) : T.af (T₀ ^ p ^ j) y = ζ k • y :=
  (h.2 ⟨_, trivial⟩).trans (by rw [g2_ap (hz _).1.1 (a := p ^ j) (by simp [t1]), rootOfUnity_add_pow_prime_pow hz])
theorem isLocalKummerRoot_mem_fixedField_level {k : ℕ} {y : T.KK} (h : Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k y) : y ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) :=
  (section12_lemma19 T _ _).2 fun d o => (section12_lemma11 hz h ⟨d, trivial⟩).2 (mem_iff_pow_dvd.1 o)
theorem c2_quo {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} {k : ℕ} {y y' : T.KK} (h : Km T ζ e k y) (h' : Km T ζ e k y') : y / y' ∈ fx (Qb p) T.af O := (section12_lemma19 T _ _).2 fun d o => by
  rw [map_div₀, h.2 ⟨d, o⟩, h'.2 ⟨d, o⟩, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero _).2 (pow_ne_zero _ ((hz k).1.ne_zero (pow_ne_zero _ hp.1.ne_zero))))]
theorem isLocalKummerRoot_pow_prime_pow_of_add {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} {k j : ℕ} {y : T.KK} (h : Km T ζ e (k + j) y) : Km T ζ e k (y ^ p ^ j) := ⟨pow_ne_zero _ h.1, fun d => by
  rw [map_pow, h.2, smul_pow, pow_right_comm, rootOfUnity_add_pow_prime_pow hz, g2_ap (hz k).1.1 ((pow_dvd_pow _ (Nat.le_add_right k j)).trans (g2_as _ _))]⟩
theorem c2_st {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖)
    (c : Continuous (τ.comp (⊤ : Subgroup _).subtype)) (t1 : τ T₀ = ofAdd 1) {k : ℕ} {y : T.KK} (h : Km T ζ (τ.comp (⊤ : Subgroup _).subtype) (k + 1) y) {η : Qb p} (h1 : ‖ζ 1 - 1‖ < ‖η‖) (h2 : ‖η‖ ≤ 1)
    (s : IsSmoothWithCoordinate v D (fx _ T.af (CyclicTowerLevel₂ τ k)) ((η ^ p)⁻¹ • (y ^ p - 1))) : IsSmoothWithCoordinate v D (fx _ T.af (CyclicTowerLevel₂ τ (k + 1))) (η⁻¹ • (y - 1)) ∧ ∀ a ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ (k + 1)),
    ∃ b : Fin p → fx (Qb p) T.af (CyclicTowerLevel₂ τ k), a = ∑ i, (b i).1 * (η⁻¹ • (y - 1)) ^ i.1 ∧ ∀ i, v (b i) ≤ v a := by
  have hζ : IsPrimitiveRoot (ζ 1) p := by simpa only [pow_one] using (hz 1).1
  have e0 : η ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h1)
  have a1 : T.af (T₀ ^ p ^ k) y = ζ 1 • y := c2_act hz t1 (by rwa [add_comm])
  have e4 := section12_lemma2 T (c2_op c (k + 1)) (Subgroup.mem_normalizer_iff''.2 fun d => ⟨fun o => conj_mem_levelSubgroup₅ o _, fun o => mem_iff_pow_dvd.2 (by simpa using mem_iff_pow_dvd.1 o)⟩) (generator_pow_pow_mem_levelSubgroup_succ₃ t1 k) hζ (isLocalKummerRoot_mem_fixedField_level hz h) h.1 a1
  rw [c2_sup t1] at e4
  let σ : T.KK ≃ₐ[fx _ T.af (CyclicTowerLevel₂ τ k)] T.KK := AlgEquiv.ofRingEquiv (f := T.af (T₀ ^ p ^ k)) fun z => (section12_lemma19 T _ _).1 z.2 _ (mem_iff_pow_dvd.2 (by rw [character_generator_pow_toAdd t1, Nat.cast_pow]))
  obtain ⟨a1, -, -, a2⟩ := y_ST p T.KK v D _ Y.odd hv hc (ζ 1) η _ y (η⁻¹ • (y - 1)) σ _ _
    ⟨hζ, h1, h2, s, by rw [smul_inv_smul₀ (pow_ne_zero _ e0), add_sub_cancel], by rw [smul_inv_smul₀ e0, add_sub_cancel], a1⟩ e4.symm rfl
  exact ⟨a1, fun a ha => (a2 a ha).1⟩
end
theorem c2_of : AllLocalLayersSmooth → LocalKummerFormExists → LocalDiscPointsLemma → LocalSheetsOfOneRadius → LocalPoleRemovalLemma → LocalKummerRootsExist → LocalDiscEquivariance → C2 := by
  intro _ _ _ _ _ _ _ p hp Y T v D x ζ _ hv hc sx dx iv _ hz ϱ τ T₀ m r1 r2 hϱ _ vm ld t1 u b b0 hu vu vy
  have hζ : IsPrimitiveRoot (ζ 1) p := by simpa only [pow_one] using (hz 1).1
  obtain ⟨n1, P0, n2, n3⟩ := c2_num Y.odd r1 r2 (fun k => (hϱ k).1) hζ
  have ρp : ∀ k, 0 < ‖ϱ k‖ := fun k => P0.trans (n2.trans_le (n1 k).1)
  have ρ0 : ∀ k, ϱ k ≠ 0 := fun k => norm_pos_iff.1 (ρp k)
  have sm : ∀ (c : Qb p) a, v (c • a) = ‖c‖ * v a := fun c a => by rw [Algebra.smul_def, map_mul, hc]
  have vp : v p = ‖(p : Qb p)‖ := by rw [← map_natCast (algebraMap (Qb p) T.KK), hc]
  have pb : v p ^ b ≤ ‖(p : Qb p)‖ := vp ▸ pow_le_of_le_one (v.nonneg _) (vp ▸ n2.le.trans r1) b0
  unfold dh
  obtain ⟨y, hy⟩ : ∃ y, y = 1 + ϱ b • (u - 1) := ⟨_, rfl⟩
  rw [← hy] at hu vy ⊢
  have eu : (ϱ b)⁻¹ • (y - 1) = u - 1 := by rw [hy, add_sub_cancel_left, inv_smul_smul₀ (ρ0 b)]
  have v1 : v (u - 1) ≤ 1 := abv_sub_le_of_le hv vu v.map_one.le
  have low : ∀ S : Subsemiring T.KK, (∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ T.KK c ∈ S) → u - 1 ∈ S → ∀ j k, k + j = b → (ϱ k)⁻¹ • (y ^ p ^ j - 1) ∈ S := fun S hS h j => by
    induction j with
    | zero => rintro k rfl; rw [pow_zero, pow_one]; rw [← eu] at h; exact h
    | succ j ih =>
      intro k e
      rw [← (hϱ k).1, pow_succ, pow_mul]
      exact c2_low S hS (n1 _).2.1 (by rw [(hϱ k).1]; exact n2.trans_le (n1 k).1) (ih _ (by omega))
  have km : ∀ j k, k + j = b → Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k (y ^ p ^ j) := fun j k e => isLocalKummerRoot_pow_prime_pow_of_add hz (e ▸ hu)
  have vd : v p ^ b * v (D y) = ‖ϱ 0‖ := by
    obtain ⟨M, h, le⟩ := (ld.2.and (eventually_ge_atTop b)).exists
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨w, hw, -⟩ := (hϱ (b + j)).2
    have g := c2_quo hz hu (isLocalKummerRoot_pow_prime_pow_of_add hz hw)
    have u0 := pow_ne_zero (p ^ j) hw.1
    have e := derivation_mul_div_mul_eq_add D (div_ne_zero hu.1 u0) u0
    rw [div_mul_cancel₀ y u0, g2_dp D hw.1, Nat.cast_pow] at e
    have g1 := abv_mul_logDeriv_le_abv_mul_deriv sx g (p ^ b)
    rw [dx, mul_one, map_pow] at g1
    have g2 := st_lt hv (g1.trans_lt (pb.trans_lt n2)) (h w hw)
    have g3 : v ((ϱ 0)⁻¹ • (p ^ b * (D y / y)) - m) < 1 := by
      rw [← inv_smul_smul₀ (ρ0 0) m, ← smul_sub, sm, norm_inv, inv_mul_lt_one₀ (ρp 0), e]
      refine lt_of_eq_of_lt (congrArg v ?_) g2
      rw [pow_add, mul_div_assoc, mul_add, add_sub_assoc, mul_assoc]
    have g4 := g2_one hv g3 vm
    rw [sm, norm_inv, inv_mul_eq_one₀ (ρp 0).ne', map_mul, map_pow, map_div₀, vy, div_one] at g4
    exact g4.symm
  have up : ∀ k j, k + j = b → IsSmoothWithCoordinate v D (fx _ T.af (CyclicTowerLevel₂ τ k)) ((ϱ k)⁻¹ • (y ^ p ^ j - 1)) := fun k => by
    induction k with
    | zero =>
      intro j e
      have hL := isLocalKummerRoot_mem_fixedField_level hz (km j 0 e)
      have l1 := low (st_O hv).toSubsemiring (fun c h => (hc c).trans_le h) v1 j 0 e
      rw [zero_add] at e
      subst e
      rw [c2_o0] at hL ⊢
      obtain ⟨-, s1, s2⟩ := (s0_holds p T.KK v D _ Y.odd hv hc x sx).2 _ (IntermediateField.smul_mem _ (x := (ϱ 0)⁻¹) (sub_mem hL (one_mem _)))
      refine s2 ((s1 l1).2 ?_)
      rw [dx, map_one, D.map_smul, map_sub, D.map_one_eq_zero, sub_zero, sm, D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul, map_mul, map_pow, vy, one_pow, one_mul, Nat.cast_pow, map_pow, vd,
        norm_inv, inv_mul_cancel₀ (ρp 0).ne']
    | succ k ih =>
      intro j e
      have := ih (j + 1) (by omega)
      rw [← (hϱ k).1, pow_succ, pow_mul] at this
      exact (c2_st hz hv hc ld.1 t1 (km j _ e) (n1 k).2.2 (n1 _).2.1 this).1
  have s1 := up b 0 rfl
  rw [pow_zero, pow_one, eu] at s1
  have du : D (u - 1) = D u := by rw [map_sub, D.map_one_eq_zero, sub_zero]
  have su : IsSmoothWithCoordinate v D (fx _ T.af (CyclicTowerLevel₂ τ b)) u := by
    obtain ⟨-, s2, s3⟩ := (s0_holds p T.KK v D _ Y.odd hv hc _ s1).2 u (by simpa using add_mem s1.1.1 (one_mem _))
    exact s3 ((s2 vu).2 (by rw [du]))
  refine ⟨su, fun a ha i hi => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n + 1 + i = b := ⟨b - i - 1, by omega⟩
  rw [show b - i = n + 1 by omega]
  have d0 : D u ≠ 0 := su.2.2.2.1
  have act : T.af (T₀ ^ p ^ i) y = ζ (n + 1) • y := c2_act hz t1 (hn ▸ hu)
  obtain ⟨c, hc'⟩ : ∃ c, c = (ζ (n + 1) - 1) / ϱ b := ⟨_, rfl⟩
  rw [← hc']
  have au : T.af (T₀ ^ p ^ i) (u - 1) - (u - 1) = c • y := by
    rw [← eu, section12_lemma23, map_sub, map_one, act, ← smul_sub, sub_sub_sub_cancel_right, hc', div_eq_inv_mul, mul_smul, sub_smul, one_smul]
  have w1 : v (algebraMap (Qb p) T.KK c) ≤ 1 := by
    have := abv_sub_le_of_le hv ((iv (T₀ ^ p ^ i) _).trans_le v1) v1
    rwa [au, sm, vy, mul_one, ← hc] at this
  have w2 : v (D u / y)⁻¹ ≤ v (algebraMap (Qb p) T.KK c) := by
    have z1 : v (algebraMap (Qb p) T.KK (ζ (n + 1))) ≤ 1 := by
      rw [hc]; exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero (n + 1) hp.1.ne_zero)).1 (by rw [← norm_pow, (hz _).1.1, norm_one])).le
    have z2 := st_pow hv z1 v.map_one.le (p ^ n)
    rw [← map_pow, one_pow, ← map_one (algebraMap (Qb p) T.KK), ← map_sub, ← map_sub, hc, hc, show ζ (n + 1) ^ p ^ n = ζ 1 by rw [add_comm, rootOfUnity_add_pow_prime_pow hz]] at z2
    have z3 : ‖ζ 1 - 1‖ ≤ ‖c‖ := by
      rw [hc', norm_div, le_div_iff₀ (ρp b)]
      exact (mul_le_of_le_one_right (norm_nonneg _) (n1 b).2.1).trans z2
    have z4 : v (D y) ≤ v (D u) := by
      rw [hy, map_add, D.map_one_eq_zero, zero_add, D.map_smul, du, sm]
      exact mul_le_of_le_one_left (v.nonneg _) (n1 b).2.1
    rw [map_inv₀, map_div₀, vy, div_one, hc, inv_le_iff_one_le_mul₀ (v.pos d0)]
    refine le_of_mul_le_mul_right ?_ (ρp 0)
    calc 1 * ‖ϱ 0‖ = v p ^ b * v (D y) := by rw [one_mul, vd]
      _ ≤ (‖c‖ * ‖ϱ 0‖) * v (D u) := mul_le_mul (pb.trans (n3.trans (mul_le_mul_of_nonneg_right z3 (norm_nonneg _)))) z4 (v.nonneg _) (by positivity)
      _ = _ := by ring
  set S := c2S hv D _ (iv (T₀ ^ p ^ i)) (D u / y) _ w1
  have k0 : ∀ a ∈ fx (Qb p) T.af ⊤, v a ≤ 1 → a ∈ S := fun a h h' => by
    have : v (D a / (D u / y)) ≤ v (algebraMap (Qb p) T.KK c) := by
      rw [div_eq_mul_inv]
      exact st_mul (by simpa [dx] using (sx.2.2.2.2 a h).2.trans (mul_le_of_le_one_left (v.nonneg _) h')) w2
    refine ⟨h', this.trans w1, ?_⟩
    rw [(section12_lemma19 T _ a).1 h _ trivial, sub_self, zero_sub, v.map_neg, map_mul, sq]
    exact mul_le_mul_of_nonneg_left this (v.nonneg _)
  have k1 : u - 1 ∈ S := by
    have : D (u - 1) / (D u / y) = y := by rw [du]; exact div_div_cancel₀ d0
    refine ⟨v1, by rw [this]; exact vy.le, ?_⟩
    rw [this, au, Algebra.smul_def, sub_self, map_zero]
    exact sq_nonneg _
  have k3 := low S (fun c h => k0 _ (IntermediateField.algebraMap_mem _ c) ((hc c).trans_le h)) k1
  have k2 : ∀ k j, k + j = b → ∀ a ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k), v a ≤ 1 → a ∈ S := fun k => by
    induction k with
    | zero => rw [c2_o0]; exact fun _ _ => k0
    | succ k ih =>
      intro j e a h h'
      have := up k (j + 1) (by omega)
      rw [← (hϱ k).1, pow_succ, pow_mul] at this
      obtain ⟨f, rfl, hb⟩ := (c2_st hz hv hc ld.1 t1 (km j _ e) (n1 k).2.2 (n1 _).2.1 this).2 a h
      exact sum_mem fun t _ => mul_mem (ih (j + 1) (by omega) _ (f t).2 ((hb t).trans h')) (pow_mem (k3 j _ e) _)
  by_cases a0 : a = 0
  · simp [a0]
  obtain ⟨e, c0, he⟩ := exists_val_eq_norm_of_mem D su ha a0
  have := (k2 b 0 rfl (e⁻¹ • a) (IntermediateField.smul_mem _ ha) (by rw [sm, he, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 c0)])).2.2
  rw [section12_lemma23, D.map_smul, smul_div_assoc, mul_smul_comm, ← smul_sub, ← smul_sub, sm, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 c0), hc, ← Algebra.smul_def, ← he, mul_comm,
    div_div_eq_mul_div, mul_comm (D a)] at this
  exact this
end ProPGrothendieck.CurveTowers.T.L
