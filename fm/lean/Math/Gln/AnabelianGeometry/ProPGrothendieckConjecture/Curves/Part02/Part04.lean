import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v) (D : Derivation (Qb p) F F)
include hv
theorem c2_tr {a b c : F} {r : ℝ} (x : v (a - b) ≤ r) (y : v (b - c) ≤ r) : v (a - c) ≤ r := sub_add_sub_cancel a b c ▸ st_le hv x y
theorem c2_ad {a b c d : F} {r : ℝ} (x : v (a - b) ≤ r) (y : v (c - d) ≤ r) : v (a + c - (b + d)) ≤ r := by rw [add_sub_add_comm]; exact st_le hv x y
theorem val_mul_sub_mul_le {a b c d : F} {r : ℝ} (x : v (a - b) ≤ r) (y : v (c - d) ≤ r) (h : v a ≤ 1) (h' : v d ≤ 1) : v (a * c - b * d) ≤ r := by
  rw [show a * c - b * d = a * (c - d) + d * (a - b) by ring]; exact st_le hv (st_mul h y) (st_mul h' x)
theorem c2_le {a b : F} {r : ℝ} (x : v (a - b) ≤ r) (r1 : r ≤ 1) (h : v a ≤ 1) : v b ≤ 1 := by
  have := abv_sub_le_of_le hv h (x.trans r1); rwa [sub_sub_cancel] at this
theorem c2_fr {L L' : IntermediateField (Qb p) F} {μ μ' u : F} {r : ℝ} (r1 : r ≤ 1) (rp : v p ≤ r) (le : L ≤ L') (hL : ∀ a ∈ L, v (D a / μ) ≤ v a) (hL' : ∀ a ∈ L', v (D a / μ') ≤ v a)
    (m0 : μ ≠ 0) (m1 : μ' ≠ 0) (m2 : v (p * μ') = v μ) (m3 : v (p * μ' / μ - 1) ≤ r) (u1 : u ∈ L') (u2 : v u ≤ 1) (u3 : u ^ p ∈ L) (u4 : D u = μ' * u)
    {a a' : F} (b : Fin p → L) (e : a = ∑ i, (b i).1 * (u - 1) ^ i.1) (hb : ∀ i, v (b i) ≤ 1) (h : a' ∈ L) (h' : v (a ^ p - a') ≤ r) : v ((D a / μ') ^ p - D a' / μ) ≤ r := by
  have r0 : 0 ≤ r := (v.nonneg _).trans rp
  have p0 := hp.1.ne_zero
  have fb : ∀ a b, v a ≤ 1 → v b ≤ 1 → v ((a + b) ^ p - (a ^ p + b ^ p)) ≤ r := fun a b h h' => (st_bin hv h h').trans ((mul_le_of_le_one_right (v.nonneg _) h').trans rp)
  let S : Subsemiring F :=
    { carrier := {a | a ∈ L' ∧ v a ≤ 1 ∧ ∃ A ∈ L, v (a ^ p - A) ≤ r ∧ v ((D a / μ') ^ p - D A / μ) ≤ r}
      zero_mem' := ⟨zero_mem _, by simp, 0, zero_mem _, by simpa [p0] using r0⟩
      one_mem' := ⟨one_mem _, by simp, 1, one_mem _, by simpa [p0] using r0⟩
      add_mem' := by
        rintro a b ⟨a1, a2, A, a3, a4, a5⟩ ⟨b1, b2, B, b3, b4, b5⟩
        refine ⟨add_mem a1 b1, st_le hv a2 b2, A + B, add_mem a3 b3, c2_tr hv (fb _ _ a2 b2) (c2_ad hv a4 b4), ?_⟩
        rw [map_add, map_add, add_div, add_div]
        exact c2_tr hv (fb _ _ ((hL' a a1).trans a2) ((hL' b b1).trans b2)) (c2_ad hv a5 b5)
      mul_mem' := by
        rintro a b ⟨a1, a2, A, a3, a4, a5⟩ ⟨b1, b2, B, b3, b4, b5⟩
        have a6 := c2_le hv a4 r1 (st_p1 a2 p)
        have b6 := c2_le hv b4 r1 (st_p1 b2 p)
        refine ⟨mul_mem a1 b1, st_mul a2 b2, A * B, mul_mem a3 b3, by rw [mul_pow]; exact val_mul_sub_mul_le hv a4 b4 (st_p1 a2 p) b6, ?_⟩
        simp only [D.leibniz, smul_eq_mul, add_div, mul_div_assoc]
        refine c2_tr hv (fb _ _ (st_mul a2 ((hL' b b1).trans b2)) (st_mul b2 ((hL' a a1).trans a2))) ?_
        rw [mul_pow, mul_pow]
        exact c2_ad hv (val_mul_sub_mul_le hv a4 b5 (st_p1 a2 p) ((hL B b3).trans b6)) (val_mul_sub_mul_le hv b4 a5 (st_p1 b2 p) ((hL A a3).trans a6)) }
  have k1 : ∀ a ∈ L, v a ≤ 1 → a ∈ S := fun a h h' => ⟨le h, h', a ^ p, pow_mem h p, by simpa using r0, abv_sub_le_of_le hv (by
      have : v (D a / μ') ≤ r := by
        rw [show D a / μ' = D a / μ * (μ / μ') by field_simp]
        refine st_mul ((hL a h).trans h') ?_
        rwa [map_div₀, ← m2, map_mul, mul_div_cancel_right₀ _ (v.pos m1).ne']
      rw [map_pow]
      exact (pow_le_of_le_one (v.nonneg _) (this.trans r1) p0).trans this) (by
      rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, mul_div_assoc, mul_div_assoc, mul_comm]
      exact st_mul (st_mul (st_p1 h' _) ((hL a h).trans h')) rp)⟩
  have k2 : u ∈ S := ⟨u1, u2, u ^ p, u3, by simpa using r0, by
    rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, u4, mul_div_cancel_left₀ _ m1, mul_left_comm (u ^ (p - 1)), pow_sub_one_mul p0, v.map_sub,
      show p * (μ' * u ^ p) / μ - u ^ p = u ^ p * (p * μ' / μ - 1) by ring]
    exact st_mul (st_p1 u2 p) m3⟩
  obtain ⟨-, -, A, a3, a4, a5⟩ : a ∈ S := e ▸ sum_mem fun i _ => mul_mem (k1 _ (b i).2 (hb i)) (pow_mem (by
    rw [sub_eq_add_neg]; exact add_mem k2 (k1 _ (neg_mem (one_mem _)) (by simp))) _)
  refine c2_tr hv a5 ?_
  rw [← sub_div, ← map_sub]
  exact (hL _ (sub_mem a3 h)).trans (c2_tr hv ((v.map_sub _ _).trans_le a4) h')
def c2S (σ : RingAut F) (hσ : ∀ a, v (σ a) = v a) (μ ϖ : F) (h : v ϖ ≤ 1) : Subsemiring F where
  carrier := {a | v a ≤ 1 ∧ v (D a / μ) ≤ 1 ∧ v (σ a - a - ϖ * (D a / μ)) ≤ v ϖ ^ 2}
  zero_mem' := ⟨by simp, by simp, by simp⟩
  one_mem' := ⟨by simp, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨st_le hv a1 b1, by rw [map_add, add_div]; exact st_le hv a2 b2, ?_⟩
    rw [map_add, map_add, add_div, mul_add, add_sub_add_comm]
    exact c2_ad hv a3 b3
  mul_mem' := by
    rintro a b ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    simp only [Set.mem_ofPred_eq, D.leibniz, smul_eq_mul, add_div, mul_div_assoc]
    refine ⟨st_mul a1 b1, st_le hv (st_mul a1 b2) (st_mul b1 a2), ?_⟩
    rw [show σ (a * b) - a * b - ϖ * (a * (D b / μ) + b * (D a / μ)) = σ a * (σ b - b - ϖ * (D b / μ)) + (b + ϖ * (D b / μ)) * (σ a - a - ϖ * (D a / μ)) + D a / μ * (D b / μ * ϖ ^ 2) by
      rw [map_mul]; ring]
    exact st_le hv (st_le hv (st_mul ((hσ a).trans_le a1) b3) (st_mul (st_le hv b1 (st_mul h b2)) a3)) (st_mul a2 (st_mul b2 (v.map_pow _ _).le))
omit hv in
theorem exists_val_eq_norm_of_mem {L : IntermediateField (Qb p) F} {s a : F} (h : IsSmoothWithCoordinate v D L s) (ha : a ∈ L) (a0 : a ≠ 0) : ∃ c : Qb p, c ≠ 0 ∧ v a = ‖c‖ := by
  obtain ⟨N, ϖ, -, h, -, h'⟩ := h.2.1 {⟨a, ha⟩}
  obtain ⟨n, hn⟩ := (h' _ (h _ (Finset.mem_singleton_self _))).1 a0
  rw [← norm_zpow] at hn
  exact ⟨_, norm_pos_iff.1 (hn ▸ v.pos a0), hn⟩
end
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) (ζ : ℕ → Qb p) (τ : Y.Q →* Multiplicative ℤ_[p]) (T₀ : Y.Q) (m : T.KK) (u : ℕ → T.KK)
structure c2H : Prop where
  hv : IsNonarchimedean v
  hc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖
  hz : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m
  iv : ∀ d a, v (T.af d a) = v a
  sm : IsSmoothWithCoordinate v D (fx _ T.af ⊤) x
  dx : D x = 1
  lg : TowerFunctionCondition T v D m
  ld : IsLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) m 1
  t1 : τ T₀ = ofAdd 1
  hu : ∀ k, Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k (u k) ∧ v (u k) = 1
def c2m (k : ℕ) : T.KK := if k = 0 then m else D (u k) / u k
variable {T v D x ζ τ T₀ m u}
theorem mem_iff_pow_dvd {d : Y.Q} {k : ℕ} : d ∈ CyclicTowerLevel τ k ↔ (p : ℤ_[p]) ^ k ∣ (τ d).toAdd := Ideal.mem_span_singleton
theorem c2_o0 : CyclicTowerLevel τ 0 = ⊤ := eq_top_iff.2 fun d _ => mem_iff_pow_dvd.2 (by simp)
theorem c2_top (k : ℕ) : fx (Qb p) T.af ⊤ ≤ fx (Qb p) T.af (CyclicTowerLevel τ k) := fun z h => (tower_mem_fixedField_iff T _ z).2 fun d _ => (tower_mem_fixedField_iff T _ z).1 h d trivial
theorem c2_mono (k : ℕ) : fx (Qb p) T.af (CyclicTowerLevel τ k) ≤ fx (Qb p) T.af (CyclicTowerLevel τ (k + 1)) := fun z h => (tower_mem_fixedField_iff T _ z).2 fun d o => (tower_mem_fixedField_iff T _ z).1 h d (mem_iff_pow_dvd.2 ((pow_dvd_pow _ k.le_succ).trans (mem_iff_pow_dvd.1 o)))
theorem conj_mem_levelSubgroup₄ {d : Y.Q} {k : ℕ} (h : d ∈ CyclicTowerLevel τ k) (g : Y.Q) : g⁻¹ * d * g ∈ CyclicTowerLevel τ k := mem_iff_pow_dvd.2 (by simpa using mem_iff_pow_dvd.1 h)
theorem levelForm_succ_eq_logDeriv₂ (k : ℕ) : c2m T D m u (k + 1) = D (u (k + 1)) / u (k + 1) := if_neg k.succ_ne_zero
variable (H : c2H T v D x ζ τ T₀ m u)
include H
theorem c2_op (k : ℕ) : IsOpen (CyclicTowerLevel τ k : Set Y.Q) := by
  obtain ⟨U, h, h'⟩ := g2_op (e := τ) (H.ld.1.comp (continuous_id.subtype_mk fun _ => trivial)) k
  rwa [show CyclicTowerLevel τ k = U from Subgroup.ext fun d => mem_iff_pow_dvd.trans (h' d).symm]
theorem toAdd_map_generator_pow (n : ℕ) : (τ (T₀ ^ n)).toAdd = n := by simp [H.t1]
theorem c2_act (k n : ℕ) : T.af (T₀ ^ n) (u k) = ζ k ^ n • u k :=
  ((H.hu k).1.2 ⟨_, trivial⟩).trans (by rw [g2_ap (H.hz k).1.1 (a := n) (by simp [H.t1])])
theorem zeta_add_pow_prime_pow₂ (k j : ℕ) : ζ (k + j) ^ p ^ j = ζ k := by
  induction j with
  | zero => simp
  | succ j i => rw [pow_succ', pow_mul, ← add_assoc, (H.hz _).2, i]
theorem levelParameter_mem_fixedField (k : ℕ) : u k ∈ fx (Qb p) T.af (CyclicTowerLevel τ k) := (tower_mem_fixedField_iff T _ _).2 fun d o => (g2_kf H.hz (H.hu k).1 ⟨d, trivial⟩).2 (mem_iff_pow_dvd.1 o)
theorem c2_quo {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} {k : ℕ} {y y' : T.KK} (h : Km T ζ e k y) (h' : Km T ζ e k y') : y / y' ∈ fx (Qb p) T.af O := (tower_mem_fixedField_iff T _ _).2 fun d o => by
  rw [map_div₀, h.2 ⟨d, o⟩, h'.2 ⟨d, o⟩, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero _).2 (pow_ne_zero _ ((H.hz k).1.ne_zero (pow_ne_zero _ hp.1.ne_zero))))]
theorem kummer_pow_mem_fixedField₂ {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} {k : ℕ} {y : T.KK} (h : Km T ζ e k y) : y ^ p ^ k ∈ fx (Qb p) T.af O := (tower_mem_fixedField_iff T _ _).2 fun d o => by
  rw [map_pow, h.2 ⟨d, o⟩, smul_pow, pow_right_comm, (H.hz k).1.1, one_pow, one_smul]
theorem c2_rel (k j : ℕ) : ∃ g ∈ fx (Qb p) T.af ⊤, v g = 1 ∧ u k = g * u (k + j) ^ p ^ j ∧ v (p ^ j * (D (u (k + j)) / u (k + j)) - D (u k) / u k) ≤ 1 := by
  have h := c2_quo H (isKummerRoot_pow_prime_pow H.hz (H.hu k).1 j) (isKummerRoot_pow H.hz (H.hu (k + j)).1 (p ^ j))
  have u0 := pow_ne_zero (p ^ j) (H.hu (k + j)).1.1
  have g0 := div_ne_zero (H.hu k).1.1 u0
  have e := (div_mul_cancel₀ (u k) u0).symm
  refine ⟨_, h, by simp [(H.hu _).2], e, ?_⟩
  have := derivation_mul_div_mul_eq_add D g0 u0
  rw [← e, g2_dp D (H.hu _).1.1, Nat.cast_pow] at this
  rw [this, v.map_sub, add_sub_cancel_right]
  simpa [H.dx] using abv_mul_logDeriv_le_abv_mul_deriv H.sm h 1
theorem val_prime_lt_one : v p < 1 := g2_v1 H.hc (H.hz 1).1
theorem c2_p0 : v p ≠ 0 := by rw [← map_natCast (algebraMap (Qb p) T.KK), H.hc]; exact norm_ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.1.ne_zero)
theorem val_pow_mul_levelForm_sub_lt_one (k : ℕ) : v (p ^ k * c2m T D m u k - m) < 1 := by
  cases k with
  | zero => simp [c2m]
  | succ k =>
    obtain ⟨M, h, le⟩ := (H.ld.2.and (eventually_ge_atTop (k + 1))).exists
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨-, -, -, -, e⟩ := c2_rel H (k + 1) j
    refine st_tr H.hv ?_ (h _ (H.hu _).1)
    rw [levelForm_succ_eq_logDeriv₂, v.map_sub, pow_add _ (k + 1), mul_div_assoc, mul_assoc, ← mul_sub, mul_comm, pow_succ]
    exact abv_mul_lt_one e (abv_mul_lt_one (st_p1 (val_prime_lt_one H).le _) (val_prime_lt_one H))
theorem c2_v1 (k : ℕ) : v p ^ k * v (c2m T D m u k) = 1 := by rw [← map_pow, ← map_mul]; exact g2_one H.hv (val_pow_mul_levelForm_sub_lt_one H k) H.lg.1
theorem c2_m0 (k : ℕ) : c2m T D m u k ≠ 0 := fun e => by simpa [e] using c2_v1 H k
theorem c2_v2 (k : ℕ) : v (p * c2m T D m u (k + 1)) = v (c2m T D m u k) :=
  mul_left_cancel₀ (pow_ne_zero k (c2_p0 H)) (by rw [map_mul, ← mul_assoc, ← pow_succ, c2_v1 H, c2_v1 H])
theorem c2_v3 (k : ℕ) {a : T.KK} (h : v a ≤ 1) : v (a / c2m T D m u (k + 1)) ≤ v p := by
  rw [div_eq_mul_inv]; refine st_mul h ?_
  rw [map_inv₀, ← eq_inv_of_mul_eq_one_left (c2_v1 H _), pow_succ]
  exact mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀ (v.nonneg _) (val_prime_lt_one H).le)
theorem mem_fixedField_of_functionCondition {m' : T.KK} (h : TowerFunctionCondition T v D m') : m' ∈ fx (Qb p) T.af ⊤ := by
  obtain ⟨h, y, h1, rfl⟩ := h
  rw [mul_div_assoc, ← g2_dp D (by rintro rfl; simp at h)]
  exact div_mem (H.sm.2.2.2.2 _ h1).1 h1
theorem levelForm_mem_fixedField_top₂ (k : ℕ) : c2m T D m u k ∈ fx (Qb p) T.af ⊤ := by
  cases k with
  | zero => exact mem_fixedField_of_functionCondition H H.lg
  | succ k =>
    have h := kummer_pow_mem_fixedField₂ H (H.hu (k + 1)).1
    have := div_mem (div_mem (H.sm.2.2.2.2 _ h).1 h) (_root_.natCast_mem _ (p ^ (k + 1)))
    rwa [g2_dp D (H.hu _).1.1, mul_div_cancel_left₀ _ (by rw [Nat.cast_pow]; exact pow_ne_zero _ (v.ne_zero_iff.1 (c2_p0 H)))] at this
theorem c2_sup (k : ℕ) : Subgroup.zpowers (T₀ ^ p ^ k) ⊔ CyclicTowerLevel τ (k + 1) = CyclicTowerLevel τ k := by
  refine le_antisymm (sup_le (Subgroup.zpowers_le.2 (mem_iff_pow_dvd.2 (by rw [toAdd_map_generator_pow H, Nat.cast_pow]))) fun d o => mem_iff_pow_dvd.2 ((pow_dvd_pow _ k.le_succ).trans (mem_iff_pow_dvd.1 o))) fun d o => ?_
  obtain ⟨t, ht⟩ := mem_iff_pow_dvd.1 o
  rw [← mul_inv_cancel_left ((T₀ ^ p ^ k) ^ t.appr 1) d]
  refine Subgroup.mul_mem_sup (Subgroup.npow_mem_zpowers _ _) (mem_iff_pow_dvd.2 ?_)
  rw [map_mul, map_inv, ← pow_mul, toAdd_mul, toAdd_inv, toAdd_map_generator_pow H, ht, Nat.cast_mul, Nat.cast_pow, neg_add_eq_sub, ← mul_sub, pow_add]
  exact mul_dvd_mul_left _ (g2_as t 1)
theorem c2_dn {k : ℕ} {z : T.KK} (h : z ∈ fx (Qb p) T.af (CyclicTowerLevel τ (k + 1))) (h' : T.af (T₀ ^ p ^ k) z = z) : z ∈ fx (Qb p) T.af (CyclicTowerLevel τ k) := by
  rw [← c2_sup H, tower_mem_fixedField_iff T]
  exact fun c hc => (sup_le (Subgroup.zpowers_le.2 h') ((tower_mem_fixedField_iff T _ _).1 h) : _ ≤ (MulAction.stabilizer (RingAut T.KK) z).comap T.af) hc
theorem generator_pow_pow_mem_levelSubgroup_succ₂ (k : ℕ) : (T₀ ^ p ^ k) ^ p ∈ CyclicTowerLevel τ (k + 1) := mem_iff_pow_dvd.2 (by rw [← pow_mul, toAdd_map_generator_pow H, pow_succ]; simp)
theorem c2_a1 (k : ℕ) : T.af (T₀ ^ p ^ k) (u (k + 1)) = ζ 1 • u (k + 1) := by rw [c2_act H, add_comm, zeta_add_pow_prime_pow₂ H]
theorem c2_up (k : ℕ) : u (k + 1) ^ p ∈ fx (Qb p) T.af (CyclicTowerLevel τ k) :=
  c2_dn H (pow_mem (levelParameter_mem_fixedField H _) p) (by rw [map_pow, c2_a1 H, smul_pow, (pow_one p ▸ (H.hz 1).1.1 :), one_smul])
theorem c2_st {k : ℕ} {s : T.KK} (h : IsSmoothWithCoordinate v D (fx _ T.af (CyclicTowerLevel τ k)) s) (h' : v (D s) = v (c2m T D m u k)) : IsSmoothWithCoordinate v D (fx _ T.af (CyclicTowerLevel τ (k + 1))) (u (k + 1) - 1) ∧ ∀ a ∈ fx (Qb p) T.af (CyclicTowerLevel τ (k + 1)),
    (∃ b : Fin p → fx (Qb p) T.af (CyclicTowerLevel τ k), a = ∑ i, (b i).1 * (u (k + 1) - 1) ^ i.1 ∧ ∀ i, v (b i) ≤ v a) ∧ v (T.af (T₀ ^ p ^ k) a - a) ≤ ‖ζ 1 - 1‖ * v a := by
  have hζ : IsPrimitiveRoot (ζ 1) p := by simpa only [pow_one] using (H.hz 1).1
  have u0 := (H.hu (k + 1)).1.1
  have e4 := adjoin_eigenvector_eq_fixedField T (c2_op H (k + 1)) (Subgroup.mem_normalizer_iff''.2 fun d => ⟨fun o => conj_mem_levelSubgroup₄ o _, fun o => mem_iff_pow_dvd.2 (by simpa using mem_iff_pow_dvd.1 o)⟩) (generator_pow_pow_mem_levelSubgroup_succ₂ H k) hζ (levelParameter_mem_fixedField H _) u0 (c2_a1 H k)
  rw [c2_sup H] at e4
  let σ : T.KK ≃ₐ[fx _ T.af (CyclicTowerLevel τ k)] T.KK := AlgEquiv.ofRingEquiv (f := T.af (T₀ ^ p ^ k)) fun z => (tower_mem_fixedField_iff T _ _).1 z.2 _ (mem_iff_pow_dvd.2 (by rw [toAdd_map_generator_pow H, Nat.cast_pow]))
  obtain ⟨-, s1, s2⟩ := (s0_holds p T.KK v D _ Y.odd H.hv H.hc s h).2 _ (sub_mem (c2_up H k) (one_mem _))
  have s3 := s2 ((s1 (abv_sub_le_of_le H.hv (st_p1 (H.hu _).2.le _) v.map_one.le)).2 (by
    rw [h', ← c2_v2 H, levelForm_succ_eq_logDeriv₂, ← g2_dp D u0, map_sub, D.map_one_eq_zero, sub_zero, map_div₀, v.map_pow, (H.hu _).2, one_pow, div_one]))
  obtain ⟨a1, -, -, a2⟩ := y_ST p T.KK v D _ Y.odd H.hv H.hc (ζ 1) 1 _ (u (k + 1)) (u (k + 1) - 1) σ _ _
    ⟨hζ, (g2_nz hζ).1.trans_eq norm_one.symm, norm_one.le, s3, by simp, by simp, c2_a1 H k⟩ e4.symm rfl
  exact ⟨a1, fun a ha => ⟨(a2 a ha).1, by have := (a2 a ha).2.1; rwa [norm_one, mul_one] at this⟩⟩
theorem exists_parameter_val_deriv_eq_val_levelForm (k : ℕ) : ∃ s, IsSmoothWithCoordinate v D (fx _ T.af (CyclicTowerLevel τ k)) s ∧ v (D s) = v (c2m T D m u k) := by
  induction k with
  | zero => exact ⟨x, c2_o0 (τ := τ) ▸ H.sm, by rw [H.dx, v.map_one]; exact H.lg.1.symm⟩
  | succ k ih =>
    obtain ⟨s, h, h'⟩ := ih
    exact ⟨_, (c2_st H h h').1, by rw [levelForm_succ_eq_logDeriv₂, map_sub, D.map_one_eq_zero, sub_zero, map_div₀, (H.hu _).2, div_one]⟩
theorem c2_th (k : ℕ) : ∀ a ∈ fx (Qb p) T.af (CyclicTowerLevel τ k), D a / c2m T D m u k ∈ fx (Qb p) T.af (CyclicTowerLevel τ k) ∧ v (D a / c2m T D m u k) ≤ v a := fun a ha => by
  obtain ⟨s, h, h'⟩ := exists_parameter_val_deriv_eq_val_levelForm H k
  exact ⟨div_mem (h.2.2.2.2 a ha).1 (c2_top k (levelForm_mem_fixedField_top₂ H k)), abv_div_le_of_le_mul (v.nonneg _) (h' ▸ (h.2.2.2.2 a ha).2)⟩
theorem c2_dec (k : ℕ) : ∀ a ∈ fx (Qb p) T.af (CyclicTowerLevel τ (k + 1)),
    (∃ b : Fin p → fx (Qb p) T.af (CyclicTowerLevel τ k), a = ∑ i, (b i).1 * (u (k + 1) - 1) ^ i.1 ∧ ∀ i, v (b i) ≤ v a) ∧ v (T.af (T₀ ^ p ^ k) a - a) ≤ ‖ζ 1 - 1‖ * v a := by
  obtain ⟨s, h, h'⟩ := exists_parameter_val_deriv_eq_val_levelForm H k
  exact (c2_st H h h').2
end
end ProPGrothendieck.CurveTowers.C
