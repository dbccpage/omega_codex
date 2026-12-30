import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.C (c2_tr c2_ad val_mul_sub_mul_le c2_le exists_val_eq_norm_of_mem val_pow_card_sub_prod_le)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v) (D : Derivation (Qb p) F F)
include hv
theorem d2_eq {a b : F} (h : v (a - b) < v b) : v a = v b := (sub_add_cancel a b ▸ st_le hv h.le le_rfl :).antisymm (not_lt.1 fun o => (abv_sub_lt_of_lt hv o h).ne (by rw [sub_sub_cancel]))
theorem d2_fr {L L' : IntermediateField (Qb p) F} {μ μ' u G : F} {r : ℝ} (r1 : r ≤ 1) (rp : v p ≤ r) (hL : ∀ a ∈ L, v (D a / μ) ≤ v a) (hL' : ∀ a ∈ L', v (D a / μ') ≤ v a)
    (nm : ∀ b ∈ L', v b ≤ 1 → ∃ B ∈ L, v (b ^ p - B) ≤ r) (u1 : u ∈ L') (u2 : v u ≤ 1) (u3 : G ∈ L) (u4 : v ((u - 1) ^ p - G) ≤ r) (u5 : v ((D u / μ') ^ p - D G / μ) ≤ r)
    {a a' : F} (aL : a ∈ L') (b : Fin p → L') (e : v (a - ∑ i, u ^ i.1 * (b i).1 ^ p) ≤ r) (hb : ∀ i, v (b i) ≤ 1) (h : a' ∈ L) (h' : v (a ^ p - a') ≤ r) : v ((D a / μ') ^ p - D a' / μ) ≤ r := by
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
  have pw : ∀ a, v a ≤ r → v (a ^ p) ≤ r := fun a o => (v.map_pow _ _).trans_le ((pow_le_of_le_one (v.nonneg _) (o.trans r1) p0).trans o)
  have dp : ∀ a μ, v a ≤ 1 → v (D a / μ) ≤ v a → v (D (a ^ p) / μ) ≤ r := fun a μ h h' => by
    rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, mul_div_assoc, mul_div_assoc, mul_comm]
    exact st_mul (st_mul (st_p1 h _) (h'.trans h)) rp
  have k0 : ∀ a ∈ L', v a ≤ r → a ∈ S := fun a h h' => ⟨h, h'.trans r1, 0, zero_mem _, by rw [sub_zero]; exact pw a h', by rw [map_zero, zero_div, sub_zero]; exact pw _ ((hL' a h).trans h')⟩
  have k1 : ∀ a ∈ L', v a ≤ 1 → a ^ p ∈ S := fun a h h' => by
    obtain ⟨B, b1, b2⟩ := nm a h h'
    have b3 := c2_le hv b2 r1 (st_p1 h' p)
    exact ⟨pow_mem h p, st_p1 h' p, B ^ p, pow_mem b1 p, (st_pow hv (st_p1 h' p) b3 p).trans b2, abv_sub_le_of_le hv (pw _ (dp a _ h' (hL' a h))) (dp B _ b3 (hL B b1))⟩
  have k2 : u ∈ S := sub_add_cancel u 1 ▸ add_mem ⟨sub_mem u1 (one_mem _), abv_sub_le_of_le hv u2 v.map_one.le, G, u3, u4, by rwa [map_sub D, D.map_one_eq_zero, sub_zero]⟩ (one_mem S)
  have k3 : ∑ i, u ^ i.1 * (b i).1 ^ p ∈ S := sum_mem fun i _ => mul_mem (pow_mem k2 _) (k1 _ (b i).2 (hb i))
  obtain ⟨-, -, A, a3, a4, a5⟩ : a ∈ S := sub_add_cancel a _ ▸ add_mem (k0 _ (sub_mem aL k3.1) e) k3
  refine c2_tr hv a5 ?_
  rw [← sub_div, ← map_sub]
  exact (hL _ (sub_mem a3 h)).trans (c2_tr hv ((v.map_sub _ _).trans_le a4) h')
end
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} (T : LocalGaloisTower (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) (ζ ϱ : ℕ → Qb p) (τ : Y.Q →* Multiplicative ℤ_[p]) (T₀ : Y.Q) (m : T.KK) (u : ℕ → T.KK) (R : ℝ)
theorem d2_mem (V : Subgroup Y.Q) (z : T.KK) : z ∈ fx (Qb p) T.af V ↔ ∀ d ∈ V, T.af d z = z := by
  let L : IntermediateField (Qb p) T.KK :=
    { carrier := {z | ∀ d ∈ V, T.af d z = z}
      mul_mem' := fun ha hb d hd => by rw [map_mul, ha d hd, hb d hd]
      add_mem' := fun ha hb d hd => by rw [map_add, ha d hd, hb d hd]
      algebraMap_mem' := fun c d _ => T.lin.1 d c
      inv_mem' := fun a ha d hd => by rw [map_inv₀, ha d hd] }
  have e : fx (Qb p) T.af V = L := adjoin_self _ L
  rw [e]
  rfl
theorem action_smul_scalar (d : Y.Q) (c : Qb p) (z : T.KK) : T.af d (c • z) = c • T.af d z := by rw [Algebra.smul_def, map_mul, T.lin.1, Algebra.smul_def]
def levelRoot₂ (k : ℕ) : T.KK := 1 + ϱ k • (u k - 1)
def levelDifferentialForm (k : ℕ) : T.KK := if k = 0 then m else D (u k) / levelRoot₂ T ϱ u k
structure d2H : Prop where
  hv : IsNonarchimedean v
  hc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖
  hz : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m
  iv : ∀ d a, v (T.af d a) = v a
  sm : IsSmoothWithCoordinate v D (fx _ T.af ⊤) x
  dx : D x = 1
  mL : m ∈ fx (Qb p) T.af ⊤
  m1 : v m = 1
  ld : IsLocalLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) (ϱ 0 • m) ‖ϱ 0‖
  t1 : τ T₀ = ofAdd 1
  rr : ∀ k, ϱ (k + 1) ^ p = ϱ k
  r0 : 0 < ‖ϱ 0‖
  r1 : ∀ k, ‖ϱ 0‖ ≤ ‖ϱ k‖ ∧ ‖ϱ k‖ ≤ 1
  R0 : 0 ≤ R
  R1 : R < 1
  n1 : v p ≤ R * ‖ϱ 0‖
  n2 : ∀ k, ‖(ζ 1 - 1) / ϱ (k + 1)‖ ≤ R
  hu : ∀ k, Km T ζ (τ.comp (⊤ : Subgroup _).subtype) (k + 1) (levelRoot₂ T ϱ u (k + 1)) ∧ v (levelRoot₂ T ϱ u (k + 1)) = 1
  c2 : ∀ k, IsSmoothWithCoordinate v D (fx _ T.af (CyclicTowerLevel₂ τ (k + 1))) (u (k + 1)) ∧ ∀ a ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ (k + 1)),
    v (T.af (T₀ ^ p ^ k) a - a - ((ζ 1 - 1) / ϱ (k + 1)) • (D a / levelDifferentialForm T D ϱ m u (k + 1))) ≤ ‖(ζ 1 - 1) / ϱ (k + 1)‖ ^ 2 * v a
variable {T v D x ζ ϱ τ T₀ m u R}
theorem admissibility_aux {d : Y.Q} {k : ℕ} : d ∈ CyclicTowerLevel₂ τ k ↔ (p : ℤ_[p]) ^ k ∣ (τ d).toAdd := Ideal.mem_span_singleton
theorem d2_o0 : CyclicTowerLevel₂ τ 0 = ⊤ := eq_top_iff.2 fun d _ => admissibility_aux.2 (by simp)
theorem levelSubgroup_succ_le (k : ℕ) : CyclicTowerLevel₂ τ (k + 1) ≤ CyclicTowerLevel₂ τ k := fun _ o => admissibility_aux.2 ((pow_dvd_pow _ k.le_succ).trans (admissibility_aux.1 o))
theorem inv_mul_mul_mem_levelSubgroup {d : Y.Q} {k : ℕ} (h : d ∈ CyclicTowerLevel₂ τ k) (g : Y.Q) : g⁻¹ * d * g ∈ CyclicTowerLevel₂ τ k := admissibility_aux.2 (by simpa using admissibility_aux.1 h)
theorem levelDifferentialForm_succ (k : ℕ) : levelDifferentialForm T D ϱ m u (k + 1) = D (u (k + 1)) / levelRoot₂ T ϱ u (k + 1) := if_neg k.succ_ne_zero
theorem logDeriv_levelRoot_succ (k : ℕ) : D (levelRoot₂ T ϱ u (k + 1)) / levelRoot₂ T ϱ u (k + 1) = ϱ (k + 1) • levelDifferentialForm T D ϱ m u (k + 1) := by
  rw [levelDifferentialForm_succ, ← smul_div_assoc]; congr 1; simp [levelRoot₂]
theorem dh_succ_eq_derivation_div_levelForm (k : ℕ) : dh T D (ϱ (k + 1)) (u (k + 1)) = fun a => D a / levelDifferentialForm T D ϱ m u (k + 1) := funext fun a => by rw [levelDifferentialForm_succ, div_div_eq_mul_div, mul_comm]; rfl
theorem conj_generator_pow_apply (n : ℕ) (E : Y.Q → ℤ_[p]) (d) : (cj T₀ ^ n) E d = E ((T₀ ^ n)⁻¹ * d * T₀ ^ n) := by
  induction n generalizing E with
  | zero => simp
  | succ n i => rw [pow_succ, Module.End.mul_apply, i]; exact congrArg E (by group)
variable (H : d2H T v D x ζ ϱ τ T₀ m u R)
include H
theorem absoluteValue_smul_eq_norm_mul (c : Qb p) (a) : v (c • a) = ‖c‖ * v a := by rw [Algebra.smul_def, map_mul, H.hc]
theorem d2_op (k : ℕ) : IsOpen (CyclicTowerLevel₂ τ k : Set Y.Q) := by
  obtain ⟨U, h, h'⟩ := g2_op (e := τ) (H.ld.1.comp (continuous_id.subtype_mk fun _ => trivial)) k
  rwa [show CyclicTowerLevel₂ τ k = U from Subgroup.ext fun d => admissibility_aux.trans (h' d).symm]
theorem toAdd_character_generator_pow (n : ℕ) : (τ (T₀ ^ n)).toAdd = n := by simp [H.t1]
theorem rootOfUnity_system_pow_prime_pow (k j : ℕ) : ζ (k + j) ^ p ^ j = ζ k := by
  induction j with
  | zero => simp
  | succ j i => rw [pow_succ', pow_mul, ← add_assoc, (H.hz _).2, i]
section
variable {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} {k : ℕ} {y y' : T.KK} (h : Km T ζ e k y)
include h
theorem d2_quo (h' : Km T ζ e k y') : y / y' ∈ fx (Qb p) T.af O := (d2_mem T _ _).2 fun d o => by
  rw [map_div₀, h.2 ⟨d, o⟩, h'.2 ⟨d, o⟩, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero _).2 (pow_ne_zero _ ((H.hz k).1.ne_zero (pow_ne_zero _ hp.1.ne_zero))))]
theorem pow_prime_pow_mem_fixedField : y ^ p ^ k ∈ fx (Qb p) T.af O := (d2_mem T _ _).2 fun d o => by
  rw [map_pow, h.2 ⟨d, o⟩, smul_pow, pow_right_comm, (H.hz k).1.1, one_pow, one_smul]
theorem isLocalKummerRoot_pow (n : ℕ) : Km T ζ (e ^ n) k (y ^ n) := ⟨pow_ne_zero _ h.1, fun d => by
  rw [map_pow, h.2, smul_pow]
  exact congrArg (· • (y ^ n)) ((g2c (H.hz k).1.1).map_pow _ _).symm⟩
theorem isLocalKummerRoot_character_pow_add (j : ℕ) : Km T ζ (e ^ p ^ j) (k + j) y := ⟨h.1, fun d => by
  rw [h.2, ← rootOfUnity_system_pow_prime_pow H k j, ← pow_mul, g2_ap (H.hz _).1.1]
  rw [toAdd_pow_prime_pow_apply, Nat.cast_mul, Nat.cast_pow, ← mul_sub, pow_add, mul_comm]
  exact mul_dvd_mul_left _ (g2_as _ k)⟩
end
theorem d2_rel (k j : ℕ) : v (p ^ j * ϱ (k + j + 1) • levelDifferentialForm T D ϱ m u (k + j + 1) - ϱ (k + 1) • levelDifferentialForm T D ϱ m u (k + 1)) ≤ 1 := by
  have h := d2_quo H (isLocalKummerRoot_character_pow_add H (H.hu k).1 j) (isLocalKummerRoot_pow H (add_right_comm k 1 j ▸ (H.hu (k + j)).1 : Km T ζ _ (k + 1 + j) (levelRoot₂ T ϱ u (k + j + 1))) (p ^ j))
  have u0 := pow_ne_zero (p ^ j) (H.hu (k + j)).1.1
  have g0 := div_ne_zero (H.hu k).1.1 u0
  have := derivation_mul_div_mul_eq_add D g0 u0
  rw [div_mul_cancel₀ _ u0, g2_dp D (H.hu _).1.1, Nat.cast_pow, logDeriv_levelRoot_succ (m := m), logDeriv_levelRoot_succ (m := m)] at this
  rw [this, v.map_sub, add_sub_cancel_right]
  exact abv_div_le_of_le_mul zero_le_one ((H.sm.2.2.2.2 _ h).2.trans_eq (by rw [H.dx, v.map_one, mul_comm]))
theorem absoluteValue_prime_le_bound : v p ≤ R := H.n1.trans (mul_le_of_le_one_right H.R0 (H.r1 0).2)
theorem absoluteValue_prime_lt_one : v p < 1 := (absoluteValue_prime_le_bound H).trans_lt H.R1
theorem levelDifferentialForm_smul_sub_lt (k : ℕ) : v (p ^ k * ϱ k • levelDifferentialForm T D ϱ m u k - ϱ 0 • m) < ‖ϱ 0‖ := by
  cases k with
  | zero => simpa [levelDifferentialForm] using H.r0
  | succ k =>
    obtain ⟨M, h, le⟩ := (H.ld.2.and (eventually_gt_atTop k)).exists
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt le
    have := h _ (H.hu _).1
    rw [mul_div_assoc, logDeriv_levelRoot_succ (m := m)] at this
    rw [← sub_add_sub_cancel _ (p ^ (k + j + 1) * ϱ (k + j + 1) • levelDifferentialForm T D ϱ m u (k + j + 1))]
    refine st_lt H.hv ?_ this
    rw [v.map_sub, show (p : T.KK) ^ (k + j + 1) = p ^ (k + 1) * p ^ j by ring, mul_assoc, ← mul_sub, mul_comm, pow_succ]
    exact (st_mul (d2_rel H k j) (st_mul (st_p1 (absoluteValue_prime_lt_one H).le _) H.n1)).trans_lt (mul_lt_of_lt_one_left H.r0 H.R1)
theorem d2_v0 : v (ϱ 0 • m) = ‖ϱ 0‖ := by rw [absoluteValue_smul_eq_norm_mul H, H.m1, mul_one]
theorem d2_v1 (k : ℕ) : v p ^ k * v (ϱ k • levelDifferentialForm T D ϱ m u k) = ‖ϱ 0‖ := by rw [← map_pow, ← map_mul, ← d2_v0 H]; exact d2_eq H.hv ((levelDifferentialForm_smul_sub_lt H k).trans_eq (d2_v0 H).symm)
theorem d2_m0 (k : ℕ) : levelDifferentialForm T D ϱ m u k ≠ 0 := fun e => H.r0.ne (by simpa [e] using d2_v1 H k)
theorem d2_v2 (k : ℕ) : 1 ≤ R * v (ϱ (k + 1) • levelDifferentialForm T D ϱ m u (k + 1)) := le_of_mul_le_mul_left (by
  rw [mul_one, ← mul_assoc, mul_comm _ R]
  refine (d2_v1 H (k + 1)).ge.trans (mul_le_mul_of_nonneg_right ?_ (v.nonneg _))
  rw [pow_succ]
  exact (mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀ (v.nonneg _) (absoluteValue_prime_lt_one H).le)).trans H.n1) H.r0
theorem d2_v3 (k : ℕ) {a : T.KK} (h : v a ≤ 1) : v (a / levelDifferentialForm T D ϱ m u (k + 1)) ≤ R :=
  abv_div_le_of_le_mul H.R0 (h.trans ((d2_v2 H k).trans (mul_le_mul_of_nonneg_left ((absoluteValue_smul_eq_norm_mul H _ _).trans_le (mul_le_of_le_one_left (v.nonneg _) (H.r1 _).2)) H.R0)))
theorem d2_dn {k : ℕ} {z : T.KK} (h : z ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ (k + 1))) (h' : T.af (T₀ ^ p ^ k) z = z) : z ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) := (d2_mem T _ _).2 fun d o => by
  obtain ⟨t, ht⟩ := admissibility_aux.1 o
  rw [← mul_inv_cancel_left ((T₀ ^ p ^ k) ^ t.appr 1) d]
  refine ((MulAction.stabilizer (RingAut T.KK) z).comap T.af).mul_mem (Subgroup.pow_mem _ h' _) ((d2_mem T _ _).1 h _ (admissibility_aux.2 ?_))
  rw [map_mul, map_inv, ← pow_mul, toAdd_mul, toAdd_inv, toAdd_character_generator_pow H, ht, Nat.cast_mul, Nat.cast_pow, neg_add_eq_sub, ← mul_sub, pow_add]
  exact mul_dvd_mul_left _ (g2_as t 1)
theorem generator_pow_prime_pow_mem_levelSubgroup (k : ℕ) : (T₀ ^ p ^ k) ^ p ∈ CyclicTowerLevel₂ τ (k + 1) := admissibility_aux.2 (by rw [← pow_mul, toAdd_character_generator_pow H, pow_succ]; simp)
theorem levelRoot_mem_fixedField (k : ℕ) : levelRoot₂ T ϱ u (k + 1) ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ (k + 1)) := add_mem (one_mem _) (IntermediateField.smul_mem _ (sub_mem (H.c2 k).1.1.1 (one_mem _)))
theorem d2_up (k : ℕ) : levelRoot₂ T ϱ u (k + 1) ^ p ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) := d2_dn H (pow_mem (levelRoot_mem_fixedField H _) p) (by
  rw [map_pow, (H.hu k).1.2 ⟨_, trivial⟩, g2_ap (H.hz _).1.1 (a := p ^ k) (by simp [H.t1]), smul_pow, ← pow_mul, ← pow_succ, (H.hz _).1.1, one_smul])
theorem d2_th (k : ℕ) : ∀ a ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k), D a / levelDifferentialForm T D ϱ m u k ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) ∧ v (D a / levelDifferentialForm T D ϱ m u k) ≤ v a := fun a ha => by
  cases k with
  | zero =>
    rw [d2_o0] at ha ⊢
    exact ⟨div_mem (H.sm.2.2.2.2 a ha).1 H.mL, abv_div_le_of_le_mul (v.nonneg _) ((H.sm.2.2.2.2 a ha).2.trans_eq (by rw [H.dx, v.map_one, ← H.m1]; rfl))⟩
  | succ k =>
    have h := (H.c2 k).1.2.2.2.2
    rw [levelDifferentialForm_succ]
    exact ⟨div_mem (h a ha).1 (div_mem (h _ (H.c2 k).1.1.1).1 (levelRoot_mem_fixedField H k)), abv_div_le_of_le_mul (v.nonneg _) ((h a ha).2.trans_eq (by rw [map_div₀, (H.hu k).2, div_one]))⟩
theorem d2_dec (k : ℕ) {a} (h : a ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ (k + 1))) (h1 : v a ≤ 1) : v (T.af (T₀ ^ p ^ k) a - a) ≤ R := by
  have n := H.n2 k
  rw [← sub_add_cancel (_ - a) (((ζ 1 - 1) / ϱ (k + 1)) • (D a / levelDifferentialForm T D ϱ m u (k + 1)))]
  exact st_le H.hv (((H.c2 k).2 a h).trans ((mul_le_of_le_one_right (sq_nonneg _) h1).trans ((pow_le_of_le_one (norm_nonneg _) (n.trans H.R1.le) two_ne_zero).trans n)))
    ((absoluteValue_smul_eq_norm_mul H _ _).trans_le ((mul_le_of_le_one_right (norm_nonneg _) ((d2_th H _ a h).2.trans h1)).trans n))
end
end ProPGrothendieck.CurveTowers.T.L
