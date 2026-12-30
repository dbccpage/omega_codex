import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.C (c2_tr c2_ad val_mul_sub_mul_le c2_le c2_fr c2S exists_val_eq_norm_of_mem val_pow_card_sub_prod_le)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : ProPGrothendieck.CurveTowers.A.P.Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) (ζ : ℕ → Qb p) (τ : Y.Q →* Multiplicative ℤ_[p]) (T₀ : Y.Q) (m : T.KK) (u : ℕ → T.KK) (U : Subgroup Y.Q)
structure c2H : Prop where
  hv : IsNonarchimedean v
  hc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖
  hz : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m
  iv : ∀ d a, v (T.af d a) = v a
  sm : IsSmoothWithCoordinate v D (fx _ T.af ⊤) x
  dx : D x = 1
  lg : OrdinaryFunctionCondition T v D m
  ld : IsLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) m 1
  t1 : τ T₀ = ofAdd 1
  hu : ∀ k, Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k (u k) ∧ v (u k) = 1
  uo : IsOpen (U : Set Y.Q)
  ut : T₀ ∈ U
  us : IsSmoothWithCoordinate v D (fx _ T.af U) x
def c2m (k : ℕ) : T.KK := if k = 0 then m else D (u k) / u k
variable {T v D x ζ τ T₀ m u U}
theorem mem_iff_pow_dvd {d : Y.Q} {k : ℕ} : d ∈ OrdinaryCyclicTowerLevel τ k ↔ (p : ℤ_[p]) ^ k ∣ (τ d).toAdd := Ideal.mem_span_singleton
theorem c2_o0 : OrdinaryCyclicTowerLevel τ 0 = ⊤ := eq_top_iff.2 fun d _ => mem_iff_pow_dvd.2 (by simp)
theorem c2_u0 : OrdinaryCyclicTowerLevel τ 0 ⊓ U = U := by rw [c2_o0, top_inf_eq]
theorem fixedField_antitone_of_le {O O' : Subgroup Y.Q} (l : O ≤ O') : fx (Qb p) T.af O' ≤ fx (Qb p) T.af O := fun z h => (tower_mem_fixedField_iff T _ z).2 fun d o => (tower_mem_fixedField_iff T _ z).1 h d (l o)
theorem c2_top (k : ℕ) : fx (Qb p) T.af ⊤ ≤ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ k ⊓ U) := fixedField_antitone_of_le le_top
theorem levelSubgroup_succ_inf_le (k : ℕ) : OrdinaryCyclicTowerLevel τ (k + 1) ⊓ U ≤ OrdinaryCyclicTowerLevel τ k ⊓ U := fun _ o => ⟨mem_iff_pow_dvd.2 ((pow_dvd_pow _ k.le_succ).trans (mem_iff_pow_dvd.1 o.1)), o.2⟩
theorem c2_mono (k : ℕ) : fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ k ⊓ U) ≤ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ (k + 1) ⊓ U) := fixedField_antitone_of_le (levelSubgroup_succ_inf_le k)
theorem conj_mem_levelSubgroup₃ {d : Y.Q} {k : ℕ} (h : d ∈ OrdinaryCyclicTowerLevel τ k) (g : Y.Q) : g⁻¹ * d * g ∈ OrdinaryCyclicTowerLevel τ k := mem_iff_pow_dvd.2 (by simpa using mem_iff_pow_dvd.1 h)
theorem conj_mem_levelSubgroup_inf {d : Y.Q} {k : ℕ} (h : d ∈ OrdinaryCyclicTowerLevel τ k ⊓ U) {g : Y.Q} (o : g ∈ U) : g⁻¹ * d * g ∈ OrdinaryCyclicTowerLevel τ k ⊓ U := ⟨conj_mem_levelSubgroup₃ h.1 g, U.mul_mem (U.mul_mem (U.inv_mem o) h.2) o⟩
theorem levelForm_succ_eq_logDeriv (k : ℕ) : c2m T D m u (k + 1) = D (u (k + 1)) / u (k + 1) := if_neg k.succ_ne_zero
variable (H : c2H T v D x ζ τ T₀ m u U)
include H
theorem c2_op (k : ℕ) : IsOpen (OrdinaryCyclicTowerLevel τ k : Set Y.Q) := by
  obtain ⟨U, h, h'⟩ := g2_op (e := τ) (H.ld.1.comp (continuous_id.subtype_mk fun _ => trivial)) k
  rwa [show OrdinaryCyclicTowerLevel τ k = U from Subgroup.ext fun d => mem_iff_pow_dvd.trans (h' d).symm]
theorem isOpen_levelSubgroup_inf (k : ℕ) : IsOpen ((OrdinaryCyclicTowerLevel τ k ⊓ U : Subgroup Y.Q) : Set Y.Q) := (c2_op H k).inter H.uo
theorem toAdd_character_generator_pow₃ (n : ℕ) : (τ (T₀ ^ n)).toAdd = n := by simp [H.t1]
theorem generator_pow_mem_levelSubgroup_inf (k : ℕ) : T₀ ^ p ^ k ∈ OrdinaryCyclicTowerLevel τ k ⊓ U := ⟨mem_iff_pow_dvd.2 (by rw [toAdd_character_generator_pow₃ H, Nat.cast_pow]), pow_mem H.ut _⟩
theorem c2_act (k n : ℕ) : T.af (T₀ ^ n) (u k) = ζ k ^ n • u k :=
  ((H.hu k).1.2 ⟨_, trivial⟩).trans (by rw [g2_ap (H.hz k).1.1 (a := n) (by simp [H.t1])])
theorem root_add_pow_prime_pow (k j : ℕ) : ζ (k + j) ^ p ^ j = ζ k := by
  induction j with
  | zero => simp
  | succ j i => rw [pow_succ', pow_mul, ← add_assoc, (H.hz _).2, i]
theorem root_mem_fixedField_levelSubgroup_inf (k : ℕ) : u k ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ k ⊓ U) := (tower_mem_fixedField_iff T _ _).2 fun d o => (g2_kf H.hz (H.hu k).1 ⟨d, trivial⟩).2 (mem_iff_pow_dvd.1 o.1)
theorem c2_quo {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} {k : ℕ} {y y' : T.KK} (h : Km T ζ e k y) (h' : Km T ζ e k y') : y / y' ∈ fx (Qb p) T.af O := (tower_mem_fixedField_iff T _ _).2 fun d o => by
  rw [map_div₀, h.2 ⟨d, o⟩, h'.2 ⟨d, o⟩, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero _).2 (pow_ne_zero _ ((H.hz k).1.ne_zero (pow_ne_zero _ hp.1.ne_zero))))]
theorem kummer_pow_mem_fixedField {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} {k : ℕ} {y : T.KK} (h : Km T ζ e k y) : y ^ p ^ k ∈ fx (Qb p) T.af O := (tower_mem_fixedField_iff T _ _).2 fun d o => by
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
theorem absValue_prime_lt_one : v p < 1 := g2_v1 H.hc (H.hz 1).1
theorem c2_p0 : v p ≠ 0 := by rw [← map_natCast (algebraMap (Qb p) T.KK), H.hc]; exact norm_ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.1.ne_zero)
theorem prime_pow_mul_levelForm_sub_lt_one (k : ℕ) : v (p ^ k * c2m T D m u k - m) < 1 := by
  cases k with
  | zero => simp [c2m]
  | succ k =>
    obtain ⟨M, h, le⟩ := (H.ld.2.and (eventually_ge_atTop (k + 1))).exists
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨-, -, -, -, e⟩ := c2_rel H (k + 1) j
    refine st_tr H.hv ?_ (h _ (H.hu _).1)
    rw [levelForm_succ_eq_logDeriv, v.map_sub, pow_add _ (k + 1), mul_div_assoc, mul_assoc, ← mul_sub, mul_comm, pow_succ]
    exact abv_mul_lt_one e (abv_mul_lt_one (st_p1 (absValue_prime_lt_one H).le _) (absValue_prime_lt_one H))
theorem c2_v1 (k : ℕ) : v p ^ k * v (c2m T D m u k) = 1 := by rw [← map_pow, ← map_mul]; exact g2_one H.hv (prime_pow_mul_levelForm_sub_lt_one H k) H.lg.1
theorem c2_m0 (k : ℕ) : c2m T D m u k ≠ 0 := fun e => by simpa [e] using c2_v1 H k
theorem c2_v2 (k : ℕ) : v (p * c2m T D m u (k + 1)) = v (c2m T D m u k) :=
  mul_left_cancel₀ (pow_ne_zero k (c2_p0 H)) (by rw [map_mul, ← mul_assoc, ← pow_succ, c2_v1 H, c2_v1 H])
theorem c2_v3 (k : ℕ) {a : T.KK} (h : v a ≤ 1) : v (a / c2m T D m u (k + 1)) ≤ v p := by
  rw [div_eq_mul_inv]; refine st_mul h ?_
  rw [map_inv₀, ← eq_inv_of_mul_eq_one_left (c2_v1 H _), pow_succ]
  exact mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀ (v.nonneg _) (absValue_prime_lt_one H).le)
theorem logForm_mem_fixedField_top {m' : T.KK} (h : OrdinaryFunctionCondition T v D m') : m' ∈ fx (Qb p) T.af ⊤ := by
  obtain ⟨h, y, h1, rfl⟩ := h
  rw [mul_div_assoc, ← g2_dp D (by rintro rfl; simp at h)]
  exact div_mem (H.sm.2.2.2.2 _ h1).1 h1
theorem prime_mul_logDeriv_mem_fixedField {m' : T.KK} (h : v m' = 1) (h' : ∃ y, y ^ p ∈ fx (Qb p) T.af U ∧ m' = p * D y / y) : m' ∈ fx (Qb p) T.af U := by
  obtain ⟨y, h1, rfl⟩ := h'
  rw [mul_div_assoc, ← g2_dp D (by rintro rfl; simp at h)]
  exact div_mem (H.us.2.2.2.2 _ h1).1 h1
theorem levelForm_mem_fixedField_top (k : ℕ) : c2m T D m u k ∈ fx (Qb p) T.af ⊤ := by
  cases k with
  | zero => exact logForm_mem_fixedField_top H H.lg
  | succ k =>
    have h := kummer_pow_mem_fixedField H (H.hu (k + 1)).1
    have := div_mem (div_mem (H.sm.2.2.2.2 _ h).1 h) (_root_.natCast_mem _ (p ^ (k + 1)))
    rwa [g2_dp D (H.hu _).1.1, mul_div_cancel_left₀ _ (by rw [Nat.cast_pow]; exact pow_ne_zero _ (v.ne_zero_iff.1 (c2_p0 H)))] at this
theorem c2_sup (k : ℕ) : Subgroup.zpowers (T₀ ^ p ^ k) ⊔ (OrdinaryCyclicTowerLevel τ (k + 1) ⊓ U) = OrdinaryCyclicTowerLevel τ k ⊓ U := by
  refine le_antisymm (sup_le (Subgroup.zpowers_le.2 (generator_pow_mem_levelSubgroup_inf H k)) (levelSubgroup_succ_inf_le k)) fun d o => ?_
  obtain ⟨t, ht⟩ := mem_iff_pow_dvd.1 o.1
  rw [← mul_inv_cancel_left ((T₀ ^ p ^ k) ^ t.appr 1) d]
  refine Subgroup.mul_mem_sup (Subgroup.npow_mem_zpowers _ _) ⟨mem_iff_pow_dvd.2 ?_, U.mul_mem (U.inv_mem (pow_mem (pow_mem H.ut _) _)) o.2⟩
  rw [map_mul, map_inv, ← pow_mul, toAdd_mul, toAdd_inv, toAdd_character_generator_pow₃ H, ht, Nat.cast_mul, Nat.cast_pow, neg_add_eq_sub, ← mul_sub, pow_add]
  exact mul_dvd_mul_left _ (g2_as t 1)
theorem c2_dn {k : ℕ} {z : T.KK} (h : z ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ (k + 1) ⊓ U)) (h' : T.af (T₀ ^ p ^ k) z = z) : z ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ k ⊓ U) := by
  rw [← c2_sup H, tower_mem_fixedField_iff T]
  exact fun c hc => (sup_le (Subgroup.zpowers_le.2 h') ((tower_mem_fixedField_iff T _ _).1 h) : _ ≤ (MulAction.stabilizer (RingAut T.KK) z).comap T.af) hc
theorem generator_pow_pow_mem_levelSubgroup_succ (k : ℕ) : (T₀ ^ p ^ k) ^ p ∈ OrdinaryCyclicTowerLevel τ (k + 1) ⊓ U := ⟨mem_iff_pow_dvd.2 (by rw [← pow_mul, toAdd_character_generator_pow₃ H, pow_succ]; simp), pow_mem (pow_mem H.ut _) _⟩
theorem c2_a1 (k : ℕ) : T.af (T₀ ^ p ^ k) (u (k + 1)) = ζ 1 • u (k + 1) := by rw [c2_act H, add_comm, root_add_pow_prime_pow H]
theorem c2_up (k : ℕ) : u (k + 1) ^ p ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ k ⊓ U) :=
  c2_dn H (pow_mem (root_mem_fixedField_levelSubgroup_inf H _) p) (by rw [map_pow, c2_a1 H, smul_pow, (pow_one p ▸ (H.hz 1).1.1 :), one_smul])
theorem c2_st {k : ℕ} {s : T.KK} (h : IsSmoothWithCoordinate v D (fx _ T.af (OrdinaryCyclicTowerLevel τ k ⊓ U)) s) (h' : v (D s) = v (c2m T D m u k)) : IsSmoothWithCoordinate v D (fx _ T.af (OrdinaryCyclicTowerLevel τ (k + 1) ⊓ U)) (u (k + 1) - 1) ∧ ∀ a ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ (k + 1) ⊓ U),
    (∃ b : Fin p → fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ k ⊓ U), a = ∑ i, (b i).1 * (u (k + 1) - 1) ^ i.1 ∧ ∀ i, v (b i) ≤ v a) ∧ v (T.af (T₀ ^ p ^ k) a - a) ≤ ‖ζ 1 - 1‖ * v a := by
  have hζ : IsPrimitiveRoot (ζ 1) p := by simpa only [pow_one] using (H.hz 1).1
  have u0 := (H.hu (k + 1)).1.1
  have e4 := adjoin_eigenvector_eq_fixedField T (isOpen_levelSubgroup_inf H (k + 1)) (Subgroup.mem_normalizer_iff''.2 fun d => ⟨fun o => conj_mem_levelSubgroup_inf o (generator_pow_mem_levelSubgroup_inf H k).2, fun o => by
    have := conj_mem_levelSubgroup_inf o (U.inv_mem (generator_pow_mem_levelSubgroup_inf H k).2)
    rwa [inv_inv, ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right] at this⟩) (generator_pow_pow_mem_levelSubgroup_succ H k) hζ (root_mem_fixedField_levelSubgroup_inf H _) u0 (c2_a1 H k)
  rw [c2_sup H] at e4
  let σ : T.KK ≃ₐ[fx _ T.af (OrdinaryCyclicTowerLevel τ k ⊓ U)] T.KK := AlgEquiv.ofRingEquiv (f := T.af (T₀ ^ p ^ k)) fun z => (tower_mem_fixedField_iff T _ _).1 z.2 _ (generator_pow_mem_levelSubgroup_inf H k)
  obtain ⟨-, s1, s2⟩ := (s0_holds p T.KK v D _ Y.odd H.hv H.hc s h).2 _ (sub_mem (c2_up H k) (one_mem _))
  have s3 := s2 ((s1 (abv_sub_le_of_le H.hv (st_p1 (H.hu _).2.le _) v.map_one.le)).2 (by
    rw [h', ← c2_v2 H, levelForm_succ_eq_logDeriv, ← g2_dp D u0, map_sub, D.map_one_eq_zero, sub_zero, map_div₀, v.map_pow, (H.hu _).2, one_pow, div_one]))
  obtain ⟨a1, -, -, a2⟩ := y_ST p T.KK v D _ Y.odd H.hv H.hc (ζ 1) 1 _ (u (k + 1)) (u (k + 1) - 1) σ _ _
    ⟨hζ, (g2_nz hζ).1.trans_eq norm_one.symm, norm_one.le, s3, by simp, by simp, c2_a1 H k⟩ e4.symm rfl
  exact ⟨a1, fun a ha => ⟨(a2 a ha).1, by have := (a2 a ha).2.1; rwa [norm_one, mul_one] at this⟩⟩
theorem exists_smooth_coordinate_absValue_eq (k : ℕ) : ∃ s, IsSmoothWithCoordinate v D (fx _ T.af (OrdinaryCyclicTowerLevel τ k ⊓ U)) s ∧ v (D s) = v (c2m T D m u k) := by
  induction k with
  | zero => exact ⟨x, by rw [c2_u0]; exact H.us, by rw [H.dx, v.map_one]; exact H.lg.1.symm⟩
  | succ k ih =>
    obtain ⟨s, h, h'⟩ := ih
    exact ⟨_, (c2_st H h h').1, by rw [levelForm_succ_eq_logDeriv, map_sub, D.map_one_eq_zero, sub_zero, map_div₀, (H.hu _).2, div_one]⟩
theorem c2_th (k : ℕ) : ∀ a ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ k ⊓ U), D a / c2m T D m u k ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ k ⊓ U) ∧ v (D a / c2m T D m u k) ≤ v a := fun a ha => by
  obtain ⟨s, h, h'⟩ := exists_smooth_coordinate_absValue_eq H k
  exact ⟨div_mem (h.2.2.2.2 a ha).1 (c2_top k (levelForm_mem_fixedField_top H k)), abv_div_le_of_le_mul (v.nonneg _) (h' ▸ (h.2.2.2.2 a ha).2)⟩
theorem c2_dec (k : ℕ) : ∀ a ∈ fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ (k + 1) ⊓ U),
    (∃ b : Fin p → fx (Qb p) T.af (OrdinaryCyclicTowerLevel τ k ⊓ U), a = ∑ i, (b i).1 * (u (k + 1) - 1) ^ i.1 ∧ ∀ i, v (b i) ≤ v a) ∧ v (T.af (T₀ ^ p ^ k) a - a) ≤ ‖ζ 1 - 1‖ * v a := by
  obtain ⟨s, h, h'⟩ := exists_smooth_coordinate_absValue_eq H k
  exact (c2_st H h h').2
end
end ProPGrothendieck.CurveTowers.A.P
