import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part06
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.W Multiplicative Finset
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime]
lemma sd_appr (x : ℤ_[p]) {k m : ℕ} (h : k ≤ m) : p ^ k ∣ x.appr m ↔ (p : ℤ_[p]) ^ k ∣ x := by
  have := (pow_dvd_pow _ h).trans (Ideal.mem_span_singleton.1 (PadicInt.appr_spec m x))
  rw [dvd_iff_dvd_of_dvd_sub this, ← Int.cast_natCast (R := ℤ_[p]) (x.appr m), PadicInt.pow_p_dvd_int_iff]
  norm_cast

lemma exists_kummer_generator_fx_eq_adjoin {Q : Type} [Group Q] [TopologicalSpace Q] (T : BranchedGaloisCover (Qb p) Q) (U U' : Subgroup Q) {y : T.KK} (y0 : y ≠ 0) (h : ∀ d ∈ U, ∃ c : Qb p, c ^ p = 1 ∧ T.af d y = c • y)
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

lemma sd_mem {Y : A.P.Su p} (t t' : Y.Q →* Multiplicative ℤ_[p]) (a k : ℕ) (d : Y.Q) : d ∈ TowerLevelSubgroup t t' a k ↔ (p : ℤ_[p]) ^ a ∣ (t d).toAdd ∧ (p : ℤ_[p]) ^ k ∣ (t' d).toAdd :=
  and_congr Ideal.mem_span_singleton Ideal.mem_span_singleton

lemma sd_open {Y : A.P.Su p} {t t' : Y.Q →* Multiplicative ℤ_[p]} (c : Continuous t) (c' : Continuous t') (a k : ℕ) : IsOpen (TowerLevelSubgroup t t' a k : Set Y.Q) := by
  have A : ∀ n : ℕ, IsOpen {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x} := fun n => by
    have : {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x} = Metric.closedBall 0 ((p : ℝ) ^ (-n : ℤ)) := by
      ext x
      rw [mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]; rfl
    rw [this]
    exact IsUltrametricDist.isOpen_closedBall _ (zpow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))
  have : (TowerLevelSubgroup t t' a k : Set Y.Q) = (fun d => (t d).toAdd) ⁻¹' {x | (p : ℤ_[p]) ^ a ∣ x} ∩ (fun d => (t' d).toAdd) ⁻¹' {x | (p : ℤ_[p]) ^ k ∣ x} := Set.ext fun d => sd_mem t t' a k d
  rw [this]
  exact ((A a).preimage (continuous_toAdd.comp c)).inter ((A k).preimage (continuous_toAdd.comp c'))

lemma sd_step {Q : Type} [Group Q] [TopologicalSpace Q] (T : BranchedGaloisCover (Qb p) Q) {ζ : ℕ → Qb p} (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m)) (e : Q →* Multiplicative ℤ_[p]) {j : ℕ} {U U' : Subgroup Q} {y : T.KK}
    (km : Km T ζ (e.comp (⊤ : Subgroup _).subtype) (j + 1) y) (h : ∀ d ∈ U, (p : ℤ_[p]) ^ j ∣ (e d).toAdd) (h' : ∀ d, d ∈ U' ↔ d ∈ U ∧ (p : ℤ_[p]) ^ (j + 1) ∣ (e d).toAdd) :
    U' = U ∨ ∃ (z : Qb p) (σ : Q), IsPrimitiveRoot z p ∧ σ ∈ U ∧ T.af σ y = z • y ∧ y ^ p ∈ fx (Qb p) T.af U ∧ fx (Qb p) T.af U' = (fx (Qb p) T.af U)⟮y⟯.restrictScalars (Qb p) := by
  have k2 : ∀ d, T.af d y = ζ (j + 1) ^ (e d).toAdd.appr (j + 1) • y := fun d => km.2 ⟨d, trivial⟩
  have k : ∀ d, (p : ℤ_[p]) ^ (j + 1) ∣ (e d).toAdd ↔ T.af d y = y := fun d => by
    rw [← sd_appr _ le_rfl, ← (hζ _).pow_eq_one_iff_dvd, k2, Algebra.smul_def, mul_eq_right₀ km.1, map_eq_one_iff _ (algebraMap (Qb p) T.KK).injective]
  exact exists_kummer_generator_fx_eq_adjoin T U U' km.1 (fun d m => ⟨_, by rw [← pow_mul, (hζ _).pow_eq_one_iff_dvd, pow_succ]; exact mul_dvd_mul_right ((sd_appr _ j.le_succ).2 (h d m)) _, k2 d⟩)
    fun d => by rw [h', k]
end

private lemma sd_num {n : ℕ} {r r' β P : ℝ} (hb : 1 < β) (hP : 2 ≤ P) (r0 : 0 ≤ r) (h : r' ^ (n + 2) * P ^ (n + 2) ≤ P * r ^ (n + 2) ∨ r' ^ (n + 2) = r) :
    r' ^ (n + 2) ≤ max (β ^ (n + 2)) ((min β 2)⁻¹ * r ^ (n + 2)) := by
  have m1 : 1 < min β 2 := lt_min hb one_lt_two
  have R : 0 ≤ r ^ (n + 2) := by positivity
  rcases h with h | h
  · refine le_max_of_le_right ?_
    rw [← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    by_cases o : r' ^ (n + 2) ≤ 0
    · nlinarith
    have h1 : 1 ≤ P ^ n := one_le_pow₀ (by linarith)
    have h2 : r' ^ (n + 2) * (P ^ n * P) ≤ r ^ (n + 2) := le_of_mul_le_mul_left (a := P) (by calc _ = r' ^ (n + 2) * P ^ (n + 2) := by ring
      _ ≤ _ := h) (by linarith)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (not_le.1 o).le) h2
    have := min_le_right β 2
    nlinarith
  rw [h]
  rcases le_total r β with o | o
  · exact le_max_of_le_left (o.trans (le_self_pow₀ hb.le (by omega)))
  refine le_max_of_le_right ?_
  rw [← div_eq_inv_mul, le_div_iff₀ (by linarith)]
  have h1 : 1 ≤ r ^ n := one_le_pow₀ (by linarith)
  have := min_le_left β 2
  calc _ ≤ r * r := by nlinarith
    _ ≤ r ^ n * (r * r) := by nlinarith
    _ = _ := by ring

theorem sd_of (lu : T.K.SmoothLayersFormModPower) (sz : SizesInStep) (_ : BestShiftCoordinate) : SizesBecomeSmall := by
  intro p hp Y T t t' e ab _ v ζ na vc hζ α k ⟨⟨s₀, hs₀⟩, α0, hα⟩ β hb
  obtain ⟨-, -, l1, l2⟩ := lu p Y T v e.D ζ ⊤ s₀ na vc hζ hs₀
  have p2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have vp : v p = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap (Qb p) T.KK), vc, ← map_natCast (algebraMap ℚ_[p] (Qb p))]
    exact (PadicAlgCl.norm_extends p _).trans Padic.norm_p
  have A0 : 0 < ‖α 0‖ := norm_pos_iff.2 α0
  have Aa : ∀ a, 0 < ‖α a‖ := fun a => by rw [(hα a).1]; positivity
  obtain ⟨n, hn⟩ : ∃ n, p = n + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hα 0).2.2
  have S : ∀ a ≥ N, ∀ s, IsSmoothWithCoordinate v e.D (fx _ T.af (TowerLevelSubgroup t t' a k)) s → ∃ s', IsSmoothWithCoordinate v e.D (fx _ T.af (TowerLevelSubgroup t t' (a + 1) k)) s' ∧
      (v (e.D s') / ‖α (a + 1)‖) ^ p ≤ max (β ^ p) ((min β 2)⁻¹ * (v (e.D s) / ‖α a‖) ^ p) := by
    intro a ha s sm
    obtain ⟨y, km⟩ := (l2 (t.comp (⊤ : Subgroup _).subtype) (a + 1) (hα 0).2.1).1
    have q := hN (a + 1) (by omega) y km
    have e1 : ‖α (a + 1)‖ = ‖α a‖ * p := by rw [(hα a).1, (hα (a + 1)).1]; ring
    have q1 : v (p ^ (a + 1) * e.D y / y) = ‖α 0‖ := by
      rw [pow_zero, one_mul] at q
      have lt : v (p ^ (a + 1) * e.D y / y - algebraMap _ _ (α 0)) < v (algebraMap (Qb p) T.KK (α 0)) := by
        rw [vc]
        exact q.trans_le (div_le_self A0.le (by rw [zero_add, pow_one]; linarith))
      rw [← sub_add_cancel (p ^ (a + 1) * e.D y / y) (algebraMap _ _ (α 0)), CompatibilityTheory.IsNonarchimedean.add_eq_right_of_lt na lt, vc]
    have q2 : v (e.D y / y) = ‖α a‖ * p := by
      rw [mul_div_assoc, map_mul, map_pow, vp, inv_pow] at q1
      rw [← e1, (hα _).1, ← q1]
      field_simp
    have d0 : 0 < v (e.D s) := v.pos sm.2.2.2.1
    have Ap := Aa a
    suffices ∃ s', IsSmoothWithCoordinate v e.D (fx _ T.af (TowerLevelSubgroup t t' (a + 1) k)) s' ∧ ((v (e.D s') / ‖α (a + 1)‖) ^ p * p ^ p ≤ p * (v (e.D s) / ‖α a‖) ^ p ∨ (v (e.D s') / ‖α (a + 1)‖) ^ p = v (e.D s) / ‖α a‖) by
      obtain ⟨s', h1, h2⟩ := this
      refine ⟨s', h1, ?_⟩
      have := sd_num (n := n) (r' := v (e.D s') / ‖α (a + 1)‖) hb p2 (div_pos d0 Ap).le (by rwa [← hn])
      rwa [← hn] at this
    have e2 : ∀ u : ℝ, u ^ p ≤ p * v (e.D s) ^ p → (u / ‖α (a + 1)‖) ^ p * p ^ p ≤ p * (v (e.D s) / ‖α a‖) ^ p := fun u h => by
      rw [← mul_pow, e1, show u / (‖α a‖ * p) * p = u / ‖α a‖ by field_simp, div_pow, div_pow, ← mul_div_assoc]
      gcongr
    obtain o | ⟨z, σ, z1, z2, z3, z4, z5⟩ := sd_step T (fun m => (hζ m).1) t (U := TowerLevelSubgroup t t' a k) (U' := TowerLevelSubgroup t t' (a + 1) k) km (fun d m => ((sd_mem ..).1 m).1) fun d => by
      have := (pow_dvd_pow (p : ℤ_[p]) a.le_succ).trans (c := (t d).toAdd)
      rw [sd_mem, sd_mem]; tauto
    · exact ⟨s, o ▸ sm, .inl (e2 _ (le_mul_of_one_le_left (by positivity) (by linarith)))⟩
    obtain ⟨s', r1, r2, r3⟩ := sz p _ v e.D _ Y.odd na vc s z y (‖α a‖ / v (e.D s)) _ (.ofRingEquiv (f := T.af σ) fun w => (tower_mem_fixedField_iff T _ _).1 w.2 σ z2) z3 sm z1 km.1 z4
      (by rw [mul_div_assoc, map_mul, q2, vp]; field_simp) z5
    refine ⟨s', r1, (le_or_gt _ _).imp (fun h => e2 _ (r2 h)) fun h => ?_⟩
    have r4 := (r3 h).1
    rw [q2, ← e1] at r4
    have : 0 < ‖α (a + 1)‖ ^ p := pow_pos (Aa _) _
    rw [div_pow, div_eq_iff this.ne', r4]
    field_simp
  obtain ⟨s₁, hs₁⟩ := (l1 ⟨TowerLevelSubgroup t t' N k, sd_open ab.2.1 ab.2.2.1 N k⟩ le_top).1
  have m1 : 1 < min β 2 := lt_min hb one_lt_two
  have c0 : 0 ≤ (min β 2)⁻¹ := by positivity
  have c1 : (min β 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ m1
  have b0 : 0 < β ^ p := by positivity
  generalize (min β 2)⁻¹ = c at S c0 c1
  have I : ∀ j, ∃ s, IsSmoothWithCoordinate v e.D (fx _ T.af (TowerLevelSubgroup t t' (N + j) k)) s ∧ (v (e.D s) / ‖α (N + j)‖) ^ p ≤ max (β ^ p) (c ^ j * (v (e.D s₁) / ‖α N‖) ^ p) := fun j => by
    induction j with
    | zero => exact ⟨s₁, hs₁, by simp⟩
    | succ j ih =>
      obtain ⟨s, sm, q⟩ := ih
      obtain ⟨s', r1, r2⟩ := S _ (by omega) s sm
      refine ⟨s', r1, r2.trans (max_le (le_max_left _ _) ((mul_le_mul_of_nonneg_left q c0).trans ?_))⟩
      rw [mul_max_of_nonneg _ _ c0]
      exact max_le_max (by nlinarith) (le_of_eq (by ring))
  obtain ⟨M, hM⟩ := eventually_atTop.1 (((tendsto_pow_atTop_nhds_zero_of_lt_one c0 c1).mul_const ((v (e.D s₁) / ‖α N‖) ^ p)).eventually (ge_mem_nhds ((zero_mul _).trans_lt b0)))
  refine eventually_atTop.2 ⟨N + M, fun a ha => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, a = N + j := ⟨a - N, by omega⟩
  obtain ⟨s, sm, q⟩ := I j
  rw [max_eq_left (hM j (by omega))] at q
  exact ⟨s, sm, (div_le_iff₀ (Aa _)).1 (le_of_pow_le_pow_left₀ hp.out.ne_zero (by linarith) q)⟩
end ProPGrothendieck.CurveTowers.U
