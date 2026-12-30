import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.W Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem pow_dvd_appr_iff_pow_dvd (x : ℤ_[p]) {k m : ℕ} (h : k ≤ m) : p ^ k ∣ x.appr m ↔ (p : ℤ_[p]) ^ k ∣ x := by
  have := (pow_dvd_pow _ h).trans (Ideal.mem_span_singleton.1 (PadicInt.appr_spec m x))
  rw [dvd_iff_dvd_of_dvd_sub this, ← Int.cast_natCast (R := ℤ_[p]) (x.appr m), PadicInt.pow_p_dvd_int_iff]
  norm_cast

theorem exists_kummer_generator_fx {Q : Type} [Group Q] [TopologicalSpace Q] (T : BranchedGaloisCover (Qb p) Q) (U U' : Subgroup Q) {y : T.KK} (y0 : y ≠ 0) (h : ∀ d ∈ U, ∃ c : Qb p, c ^ p = 1 ∧ T.af d y = c • y)
    (h' : ∀ d, d ∈ U' ↔ d ∈ U ∧ T.af d y = y) : U' = U ∨ ∃ (ζ : Qb p) (σ : Q), IsPrimitiveRoot ζ p ∧ σ ∈ U ∧ T.af σ y = ζ • y ∧ y ^ p ∈ fx (Qb p) T.af U ∧ fx (Qb p) T.af U' = (fx (Qb p) T.af U)⟮y⟯.restrictScalars (Qb p) := by
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have l : ∀ d (c : Qb p) x, T.af d (c • x) = c • T.af d x := fun d c x => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, (tower_mem_fixedField_top_iff T _).1 (IntermediateField.algebraMap_mem _ c)]
  have mu : ∀ d d' x, T.af (d * d') x = T.af d (T.af d' x) := fun d d' x => by rw [map_mul]; rfl
  refine or_iff_not_imp_left.2 fun ne => ?_
  obtain ⟨σ, s1, s2⟩ := SetLike.exists_of_lt (lt_of_le_of_ne (fun d m => ((h' d).1 m).1 : U' ≤ U) ne)
  obtain ⟨ζ, z1, z2⟩ := h σ s1
  have hζ : IsPrimitiveRoot ζ p := by
    have := IsPrimitiveRoot.orderOf ζ
    rwa [orderOf_eq_prime z1 fun o => s2 ((h' σ).2 ⟨s1, by rw [z2, o, one_smul]⟩)] at this
  have pw : ∀ i, T.af (σ ^ i) y = ζ ^ i • y := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mu, z2, l, ih, smul_smul, pow_succ']
  have nm : ∀ d ∈ U', ∀ g ∈ U, g⁻¹ * (d * g) ∈ U' := fun d m g o => by
    obtain ⟨c, -, e⟩ := h g o
    exact (h' _).2 ⟨mul_mem (inv_mem o) (mul_mem ((h' d).1 m).1 o), by rw [mu, mu, e, l, ((h' d).1 m).2, ← e, ← mu, inv_mul_cancel, map_one]; rfl⟩
  have tr : ∀ w ∈ fx (Qb p) T.af U', ∑ i ∈ range p, T.af (σ ^ i) w ∈ fx (Qb p) T.af U := fun w m => by
    rw [tower_mem_fixedField_iff] at m ⊢
    have a1 : T.af σ (∑ i ∈ range p, T.af (σ ^ i) w) = ∑ i ∈ range p, T.af (σ ^ i) w := by
      have := sum_range_succ (fun i => T.af (σ ^ i) w) p
      rw [sum_range_succ', m (σ ^ p) ((h' _).2 ⟨pow_mem s1 _, by rw [pw, z1, one_smul]⟩), pow_zero, m 1 U'.one_mem, add_left_inj] at this
      rw [map_sum, ← this]
      simp only [← mu, pow_succ']
    intro d o
    obtain ⟨c, c1, c2⟩ := h d o
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one c1
    have a2 : (σ ^ i)⁻¹ * d ∈ U' := (h' _).2 ⟨mul_mem (inv_mem (pow_mem s1 _)) o, by rw [mu, c2, ← pw, ← mu, inv_mul_cancel, map_one]; rfl⟩
    rw [← mul_inv_cancel_left (σ ^ i) d, mu, map_sum, sum_congr rfl (g := fun k => T.af (σ ^ k) w) fun k _ => by
      rw [← mu, ← mul_inv_cancel_left (σ ^ k) (_ * σ ^ k), mu, m _ (nm _ a2 _ (pow_mem s1 _))]]
    clear a2 c1 c2
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mu, a1, ih]
  have yU : y ∈ fx (Qb p) T.af U' := (tower_mem_fixedField_iff T _ _).2 fun d m => ((h' d).1 m).2
  have le : fx (Qb p) T.af U ≤ fx (Qb p) T.af U' := fun x m => (tower_mem_fixedField_iff T _ _).2 fun d o => (tower_mem_fixedField_iff T _ _).1 m d ((h' d).1 o).1
  refine ⟨ζ, σ, hζ, s1, z2, (tower_mem_fixedField_iff T _ _).2 fun d o => ?_, le_antisymm (fun x m => ?_) fun x m => (adjoin_simple_le_iff (K := extendScalars le)).2 yU m⟩
  · obtain ⟨c, c1, c2⟩ := h d o
    rw [map_pow, c2, _root_.smul_pow, c1, one_smul]
  have : x = (p : T.KK)⁻¹ * ∑ k ∈ range p, (∑ i ∈ range p, T.af (σ ^ i) (x * y ^ k)) / y ^ k := by
    have : ∀ k i, T.af (σ ^ i) (x * y ^ k) / y ^ k = (ζ ^ i) ^ k • T.af (σ ^ i) x := fun k i => by
      rw [map_mul, map_pow (T.af (σ ^ i)), pw, _root_.smul_pow, mul_smul_comm, ← smul_mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ y0)]
    simp only [sum_div, this]
    rw [sum_comm, sum_eq_single 0]
    · simp [hp.out.ne_zero]
    · intro i hi hi0
      rw [← sum_smul, (hζ.pow_of_coprime i (Nat.coprime_of_lt_prime hi0 (mem_range.1 hi) hp.out).symm).geom_sum_eq_zero hp.out.one_lt, zero_smul]
    · intro h; exact absurd (mem_range.2 hp.out.pos) h
  rw [this]
  exact mul_mem (inv_mem (_root_.natCast_mem _ _)) (sum_mem fun k _ => div_mem ((fx (Qb p) T.af U)⟮y⟯.algebraMap_mem ⟨_, tr _ (mul_mem m (pow_mem yU k))⟩) (pow_mem (mem_adjoin_simple_self (fx (Qb p) T.af U) y) k))

theorem absoluteValue_natCast_prime_eq_inv {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) : v p = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap (Qb p) _), vc, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]

theorem mem_lv_iff_dvd_toAdd {Y : Su p} (t t' : Y.Q →* Multiplicative ℤ_[p]) (a k : ℕ) (d : Y.Q) : d ∈ TowerLevelSubgroup t t' a k ↔ (p : ℤ_[p]) ^ a ∣ (t d).toAdd ∧ (p : ℤ_[p]) ^ k ∣ (t' d).toAdd :=
  and_congr Ideal.mem_span_singleton Ideal.mem_span_singleton

theorem isOpen_levelSubgroup₈ {Y : Su p} {t t' : Y.Q →* Multiplicative ℤ_[p]} (c : Continuous t) (c' : Continuous t') (a k : ℕ) : IsOpen (TowerLevelSubgroup t t' a k : Set Y.Q) := by
  have o : ∀ n : ℕ, IsOpen {z : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ z} := fun n => by
    have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    convert IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (zpow_ne_zero (-(n : ℤ)) p0) using 1
    ext z
    rw [mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    rfl
  convert ((o a).preimage (continuous_toAdd.comp c)).inter ((o k).preimage (continuous_toAdd.comp c')) using 1
  ext d
  exact mem_lv_iff_dvd_toAdd t t' a k d

theorem exists_parameter_abs_deriv_pow_le (sz : SizesInStep) {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D} {ζ : ℕ → Qb p} (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖)
    (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m)) (e : Y.Q →* Multiplicative ℤ_[p]) (j : ℕ) (U U' : Subgroup Y.Q) {y s : T.KK} (km : Km T ζ (e.comp (⊤ : Subgroup _).subtype) (j + 1) y)
    (h : ∀ d ∈ U, (p : ℤ_[p]) ^ j ∣ (e d).toAdd) (h' : ∀ d, d ∈ U' ↔ d ∈ U ∧ (p : ℤ_[p]) ^ (j + 1) ∣ (e d).toAdd) (sm : IsSmoothWithCoordinate v D (fx (Qb p) T.af U) s) (l : v (D y / y) ≤ v (D s)) :
    ∃ s', IsSmoothWithCoordinate v D (fx (Qb p) T.af U') s' ∧ v (D s') ^ p ≤ p * v (D s) ^ p := by
  have k2 : ∀ d, T.af d y = ζ (j + 1) ^ (e d).toAdd.appr (j + 1) • y := fun d => km.2 ⟨d, trivial⟩
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.pos
  have k : ∀ d, (p : ℤ_[p]) ^ (j + 1) ∣ (e d).toAdd ↔ T.af d y = y := fun d => by
    rw [← pow_dvd_appr_iff_pow_dvd _ le_rfl, ← (hζ _).pow_eq_one_iff_dvd, k2, Algebra.smul_def, mul_eq_right₀ km.1, map_eq_one_iff _ (algebraMap (Qb p) T.KK).injective]
  obtain o | ⟨z, σ, z1, z2, z3, z4, z5⟩ := exists_kummer_generator_fx T U U' km.1 (fun d m =>
      ⟨_, by rw [← pow_mul, (hζ _).pow_eq_one_iff_dvd, pow_succ]; exact mul_dvd_mul_right ((pow_dvd_appr_iff_pow_dvd _ j.le_succ).2 (h d m)) _, k2 d⟩) fun d => by rw [h', k]
  · exact ⟨s, o ▸ sm, le_mul_of_one_le_left (pow_nonneg (v.nonneg _) _) p1⟩
  have d0 : 0 < v (D s) := v.pos sm.2.2.2.1
  obtain ⟨s', q1, q2, -⟩ := sz p T.KK v D _ Y.odd na vc s z y (v (p * D y / y) / v (D s)) _ (.ofRingEquiv (f := T.af σ) fun w => (tower_mem_fixedField_iff T _ _).1 w.2 σ z2) z3 sm z1 km.1 z4
    (div_mul_cancel₀ _ d0.ne') z5
  refine ⟨s', q1, q2 ?_⟩
  rw [mul_div_assoc, map_mul, absoluteValue_natCast_prime_eq_inv vc, div_mul_eq_mul_div, div_le_one d0, mul_right_comm, inv_mul_cancel₀ (by positivity), one_mul]
  exact l

theorem abs_le_abs_deriv_sq_of_deriv_sq_eq {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D} {L : IntermediateField (Qb p) F} {s x : F} (sm : IsSmoothWithCoordinate v D L s) (m : x ∈ L) {a b : Qb p} {z : F}
    (ha : x ≠ algebraMap _ _ a) (hb : x ≠ algebraMap _ _ b) (e : D x ^ 2 = z * ((x - algebraMap _ _ a) * (x - algebraMap _ _ b))) : v z ≤ v (D s) ^ 2 := by
  have k : ∀ c : Qb p, v (D x) ≤ v (x - algebraMap _ _ c) * v (D s) := fun c => by
    simpa using (sm.2.2.2.2 _ (sub_mem m (L.algebraMap_mem c))).2
  have h := mul_le_mul (k a) (k b) (v.nonneg _) (mul_nonneg (v.nonneg _) (v.nonneg _))
  rw [← sq, ← map_pow, e, map_mul, map_mul] at h
  have := mul_pos (v.pos (sub_ne_zero.2 ha)) (v.pos (sub_ne_zero.2 hb))
  refine le_of_mul_le_mul_right (h.trans_eq ?_) this
  ring

theorem exists_period_approximation (lu : T.K.SmoothLayersFormModPower) (sw : BestShiftCoordinate) (w2 : W2) (w5 : W5) : W.ForAllValuedEllipticModels fun _ _ _ T t _ e v ζ => ∀ s, IsSmoothWithCoordinate v e.D (fx _ T.af ⊤) s → ∀ r > 0, ∃ c, PeriodApproximationCondition t e v ζ c r := by
  intro p hp Y T t t' e ab ok v ζ na vc hζ s sm r r0
  let U : OpenSubgroup Y.Q := ⟨⊤, isOpen_univ⟩
  obtain ⟨o1, o2, -⟩ := ok.2.2 U le_top
  obtain ⟨a, b, s1, -, s2⟩ := sw p T.KK v e.D _ Y.odd na vc s (e.f ⊤) (e.x ⊤) (e.y ⊤) sm o2 o1
  have b0 : 0 < ‖b‖ := norm_pos_iff.2 fun o => s1.2.2.2.1 (by simp [o])
  obtain ⟨B, B1, B2, B3, B4, B5⟩ : ∃ B : ℝ, 1 ≤ B ∧ v (e.x ⊤) ≤ B ∧ ‖(e.f ⊤).b‖ ≤ B ∧ ‖(e.f ⊤).c‖ ≤ B ∧ ‖(e.f ⊤).d‖ ≤ B :=
    ⟨max 1 (max (v (e.x ⊤)) (max ‖(e.f ⊤).b‖ (max ‖(e.f ⊤).c‖ ‖(e.f ⊤).d‖))), by simp, by simp, by simp, by simp, by simp⟩
  have M0 : 0 ≤ B ^ 2 / ‖b‖ := by positivity
  have bd : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∃ c : Qb p, v (e.φ ⊤ V - algebraMap _ _ c) ≤ B ^ 2 / ‖b‖ := fun V pl => by
    unfold El.φ
    split_ifs with h
    · exact ⟨0, by simpa using M0⟩
    · obtain ⟨c, hc⟩ := s2 B _ _ B1 B2 B3 B4 B5 (((w2 p Y T t t' e ab ok U le_top).1 _ _).2 ⟨V, pl, h, rfl, rfl⟩)
      exact ⟨c, (le_div_iff₀ b0).2 hc⟩
  generalize B ^ 2 / ‖b‖ = M at M0 bd
  have p1 : v p < 1 := by rw [absoluteValue_natCast_prime_eq_inv vc]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have sm0 : ∀ c : ℝ, ∀ᶠ m in atTop, v p ^ m * c < r := fun c => by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg p) p1).mul_const c
    rw [zero_mul] at this
    exact this.eventually_lt_const r0
  obtain ⟨m, m1, m2⟩ := ((sm0 M).and (sm0 (v (e.D s)))).exists
  obtain ⟨⟨y, km⟩, ld⟩ := (lu p Y T v e.D ζ U s na vc hζ sm).2.2.2 (t.comp (⊤ : Subgroup _).subtype) m (ab.2.1.comp continuous_subtype_val)
  have k2 : ∀ d, T.af d y = ζ m ^ (t d).toAdd.appr m • y := fun d => km.2 ⟨d, trivial⟩
  obtain ⟨n, V, k, -, ⟨c, hc⟩, h, -⟩ := w5 p Y T t t' e ab ok U le_top m y km.1 ((tower_mem_fixedField_top_iff T _).2 fun d => by
    rw [map_pow, k2, _root_.smul_pow, pow_right_comm, (hζ m).1.pow_eq_one, one_pow, one_smul])
  choose g hg using fun i => bd (V i) (h i).1
  have dv : ∀ i, (p : ℤ) ^ m ∣ k i := fun i => (h i).2.1.2 fun d o => by
    have : d ∈ t.ker ⊓ t'.ker := ab.2.2.2.2 ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨_, (h i).1, o⟩)
    rw [k2, show t d = 1 from this.1, pow_appr_eq_pow_of_toZModPow_eq (a := 0) (hζ m).1.pow_eq_one (by simp), pow_zero, one_smul]
  have q : v (p ^ m * e.D y / y - algebraMap _ _ (c + ∑ i, k i * g i)) < r := by
    have : p ^ m * e.D y / y - algebraMap _ _ (c + ∑ i, k i * g i) = ∑ i, k i * (e.φ ⊤ (V i) - algebraMap _ _ (g i)) := by
      rw [map_add, ← hc, map_sum]
      simp only [mul_sub, sum_sub_distrib, map_mul, map_intCast]
      exact (sub_add_eq_sub_sub _ _ _).trans (by rw [sub_sub_cancel])
    rw [this]
    refine lt_of_le_of_lt (sum_induction _ (fun x => v x ≤ v p ^ m * M) (fun a b ha hb => (na a b).trans (max_le ha hb)) (by rw [map_zero]; positivity) fun i _ => ?_) m1
    obtain ⟨l, hl⟩ := dv i
    have l1 : v l ≤ 1 := by rw [← map_intCast (algebraMap (Qb p) T.KK), vc]; exact IsUltrametricDist.norm_intCast_le_one _ _
    rw [hl, Int.cast_mul, Int.cast_pow, Int.cast_natCast, map_mul, map_mul, map_pow]
    exact mul_le_mul (mul_le_of_le_one_right (by positivity) l1) (hg i) (v.nonneg _) (by positivity)
  obtain ⟨l1, l2⟩ := ld r y km (by rwa [map_mul, map_pow])
  refine ⟨c + ∑ i, k i * g i, l1, l2.mono fun j hj z kz => ?_⟩
  rw [← sub_add_sub_cancel _ (p ^ m * e.D y / y)]
  exact (na _ _).trans_lt (max_lt (hj z kz) q)

theorem ellipticPeriodsLemma_of (lu : T.K.SmoothLayersFormModPower) (sz : SizesInStep) (sw : BestShiftCoordinate) (w2 : W2) (w4 : W4) (w5 : W5) : EllipticPeriodsLemma := by
  intro p hp Y T t t' e ab ok v ζ na vc hζ s sm
  refine ⟨exists_period_approximation lu sw w2 w5 p Y T t t' e ab ok v ζ na vc hζ s sm, fun H => ?_⟩
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have K : ∀ τ : Y.Q →* Multiplicative ℤ_[p], (∀ r > 0, PeriodApproximationCondition τ e v ζ 0 r) → ∀ m, ∃ y, Km T ζ (τ.comp (⊤ : Subgroup _).subtype) m y ∧ v (e.D y / y) ≤ v (e.D s) := fun τ h m => by
    have L := fun m => (lu p Y T v e.D ζ ⟨⊤, isOpen_univ⟩ s na vc hζ sm).2.2.2 (τ.comp (⊤ : Subgroup _).subtype) m (h 1 one_pos).1
    obtain ⟨⟨y, km⟩, ld⟩ := L m
    refine ⟨y, km, le_of_mul_le_mul_left (a := v (p ^ m)) ?_ (v.pos (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)))⟩
    rw [← map_mul, ← map_mul, ← mul_div_assoc]
    refine le_of_forall_gt_imp_ge_of_dense fun r l => ?_
    obtain ⟨j, j1, j2⟩ := ((ld r y km l).2.and (h r ((v.nonneg _).trans_lt l)).2).exists
    obtain ⟨z, kz⟩ := (L j).1
    have a1 := j1 z kz
    have a2 := j2 z kz
    rw [map_zero, sub_zero] at a2
    rw [v.map_sub] at a1
    rw [← sub_add_cancel (p ^ m * e.D y / y) (p ^ j * e.D z / z)]
    exact (na _ _).trans (max_le a1.le a2.le)
  have up : ∀ U s', IsSmoothWithCoordinate v e.D (fx _ T.af U) s' → v (e.D s) ≤ v (e.D s') := fun U s' h =>
    (h.2.2.2.2 s (tower_fixedField_top_le T U sm.1.1)).2.trans (mul_le_of_le_one_left (v.nonneg _) sm.1.2.1)
  have dv : ∀ j (z : ℤ_[p]), (p : ℤ_[p]) ^ (j + 1) ∣ z → (p : ℤ_[p]) ^ j ∣ z := fun j z => (pow_dvd_pow _ j.le_succ).trans
  have I : ∀ n, ∃ s', IsSmoothWithCoordinate v e.D (fx _ T.af (TowerLevelSubgroup t t' n n)) s' ∧ v (e.D s') ^ p ≤ (p ^ n) ^ 2 * v (e.D s) ^ p := fun n => by
    induction n with
    | zero => exact ⟨s, by rwa [show TowerLevelSubgroup t t' 0 0 = ⊤ from top_unique fun d _ => by simp [mem_lv_iff_dvd_toAdd]], by simp⟩
    | succ j ih =>
      obtain ⟨s0, q0, r0⟩ := ih
      obtain ⟨y, km, l⟩ := K t (fun r o => (H r o).1) (j + 1)
      obtain ⟨y', km', l'⟩ := K t' (fun r o => (H r o).2) (j + 1)
      obtain ⟨s1, q1, r1⟩ := exists_parameter_abs_deriv_pow_le sz na vc (fun m => (hζ m).1) t j _ (TowerLevelSubgroup t t' (j + 1) j) km (fun d m => ((mem_lv_iff_dvd_toAdd ..).1 m).1) (fun d => by have := dv j (t d).toAdd; rw [mem_lv_iff_dvd_toAdd, mem_lv_iff_dvd_toAdd]; tauto) q0 (l.trans (up _ _ q0))
      obtain ⟨s2, q2, r2⟩ := exists_parameter_abs_deriv_pow_le sz na vc (fun m => (hζ m).1) t' j _ (TowerLevelSubgroup t t' (j + 1) (j + 1)) km' (fun d m => ((mem_lv_iff_dvd_toAdd ..).1 m).2) (fun d => by have := dv j (t' d).toAdd; rw [mem_lv_iff_dvd_toAdd, mem_lv_iff_dvd_toAdd]; tauto) q1 (l'.trans (up _ _ q1))
      refine ⟨s2, q2, r2.trans ?_⟩
      calc _ ≤ p * (p * ((p ^ j) ^ 2 * v (e.D s) ^ p)) := by gcongr; exact r1.trans (by gcongr)
        _ = _ := by ring
  have O := fun n => ok.2.2 ⟨TowerLevelSubgroup t t' n n, isOpen_levelSubgroup₈ ab.2.1 ab.2.2.1 n n⟩ fun d m => (mem_lv_iff_dvd_toAdd t t' n n d).2 ⟨by rw [show t d = 1 from m.1]; simp, by rw [show t' d = 1 from m.2]; simp⟩
  have E : ∀ n, ‖e.u (TowerLevelSubgroup t t' n n) (e.E 2)‖ = (p ^ n) ^ 2 * ‖e.u (TowerLevelSubgroup t t' 0 0) (e.E 2)‖ := fun n => by
    induction n with
    | zero => simp
    | succ j ih =>
      rw [(w4 p Y T t t' e ab ok j j _ _ rfl rfl).1 2, norm_mul, norm_pow, ← vc p, map_natCast, absoluteValue_natCast_prime_eq_inv vc, inv_pow, inv_mul_eq_iff_eq_mul₀ (by positivity)] at ih
      rw [ih]; ring
  have e0 : 0 < ‖e.u (TowerLevelSubgroup t t' 0 0) (e.E 2)‖ := norm_pos_iff.2 fun o => (O 0).2.1.2.1 (by simp [El.f, Cubic.map, Cubic.discr, o])
  have S : ∀ n s', IsSmoothWithCoordinate v e.D (fx _ T.af (TowerLevelSubgroup t t' n n)) s' → v 4 * ‖e.u (TowerLevelSubgroup t t' n n) (e.E 2)‖ ≤ v (e.D s') ^ 2 := fun n s' q => by
    obtain ⟨o1, ⟨-, -, o2⟩, o3, -⟩ := O n
    have m : e.x (TowerLevelSubgroup t t' n n) ∈ fx (Qb p) T.af (TowerLevelSubgroup t t' n n) := o1.le (subset_adjoin _ _ (Set.mem_insert _ _))
    have ne : ∀ c : Qb p, e.x (TowerLevelSubgroup t t' n n) ≠ algebraMap _ _ c := fun c o => o3 (ok.1.2 _ (by rw [show e.x _ = _ from o]; exact isAlgebraic_algebraMap c))
    simp [El.f, El.y, Cubic.map, Cubic.toPoly] at o2
    have a1 := abs_le_abs_deriv_sq_of_deriv_sq_eq q m (ne (e.u (TowerLevelSubgroup t t' n n) (e.E 1))) (ne (e.u (TowerLevelSubgroup t t' n n) (e.E 2))) (z := 4 * e.x (TowerLevelSubgroup t t' n n)) (by linear_combination 4 * o2)
    have a2 := abs_le_abs_deriv_sq_of_deriv_sq_eq q m (ne (e.u (TowerLevelSubgroup t t' n n) (e.E 1))) (ne 0) (z := 4 * e.x (TowerLevelSubgroup t t' n n) - 4 * algebraMap _ _ (e.u (TowerLevelSubgroup t t' n n) (e.E 2))) (by rw [map_zero]; linear_combination 4 * o2)
    rw [v.map_sub] at a2
    rw [← vc, ← map_mul, ← sub_add_cancel (4 * _) (4 * e.x (TowerLevelSubgroup t t' n n))]
    exact (na _ _).trans (max_le a2 a1)
  have c0 : 0 < (v 4 * ‖e.u (TowerLevelSubgroup t t' 0 0) (e.E 2)‖) ^ p := pow_pos (mul_pos (v.pos (by norm_num)) e0) _
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((v (e.D s) ^ p) ^ 2 / (v 4 * ‖e.u (TowerLevelSubgroup t t' 0 0) (e.E 2)‖) ^ p) (show (1 : ℝ) < p by exact_mod_cast hp.out.one_lt)
  obtain ⟨s', q, r⟩ := I n
  have a := pow_le_pow_left₀ (mul_nonneg (v.nonneg _) (norm_nonneg _)) (S n s' q) p
  rw [E, mul_left_comm, mul_pow, pow_right_comm (v _)] at a
  have b := a.trans (pow_le_pow_left₀ (pow_nonneg (v.nonneg _) _) r 2)
  rw [div_lt_iff₀ c0] at hn
  have P1 : (1 : ℝ) ≤ p ^ n := one_le_pow₀ (by exact_mod_cast hp.out.pos)
  have p3 : 5 ≤ 2 * p := by have := hp.out.two_le; have := Y.odd; omega
  rw [← pow_mul (_ ^ n) 2 p] at b
  have c := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ P1 p3) c0.le).trans b
  generalize (p : ℝ) ^ n = P, (v 4 * ‖e.u (TowerLevelSubgroup t t' 0 0) (e.E 2)‖) ^ p = C, v (e.D s) ^ p = d at *
  have := mul_lt_mul_of_pos_left hn (pow_pos (one_pos.trans_le P1) 4)
  linarith [show (P ^ 2 * d) ^ 2 = P ^ 4 * d ^ 2 by ring, show P ^ 5 * C = P ^ 4 * (P * C) by ring]
end ProPGrothendieck.CurveTowers.U
