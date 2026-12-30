import Mathlib

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter
variable {K : Type} [NormedField K] [IsUltrametricDist K] {p : ℕ} {L M : Subfield K} {e q : ℝ} {a t u w : K}

theorem ultrametric_norm_add_le_bound (hu : ‖u‖ ≤ e) (hw : ‖w‖ ≤ e) : ‖u + w‖ ≤ e :=
  (IsUltrametricDist.norm_add_le_max u w).trans (max_le hu hw)
theorem ultrametric_norm_sub_le_bound (hu : ‖u‖ ≤ e) (hw : ‖w‖ ≤ e) : ‖u - w‖ ≤ e := by
  rw [sub_eq_add_neg]; exact ultrametric_norm_add_le_bound hu (by rwa [norm_neg])
omit [IsUltrametricDist K] in
theorem pf_mul (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ e) : ‖u * w‖ ≤ e := by
  rw [norm_mul]; nlinarith [norm_nonneg u, norm_nonneg w]
omit [IsUltrametricDist K] in
theorem norm_pow_le_one_of_norm_le_one₂ (hu : ‖u‖ ≤ 1) (j : ℕ) : ‖u ^ j‖ ≤ 1 := by
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu
def ultrametricUnitBall (K : Type) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' ha hb := pf_mul ha hb
  one_mem' := by simp
  add_mem' ha hb := ultrametric_norm_add_le_bound ha hb
  zero_mem' := by simp
  neg_mem' ha := by simpa using ha
theorem norm_add_pow_prime_sub_le₂ (hp : p.Prime) (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖(u + w) ^ p - u ^ p - w ^ p‖ ≤ ‖(p : K)‖ := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (⟨u, hu⟩ : ultrametricUnitBall K) ⟨w, hw⟩
  have h : (u + w) ^ p = u ^ p + w ^ p + p * u * w * r := by simpa using congrArg Subtype.val hr
  have : (u + w) ^ p - u ^ p - w ^ p = u * (w * (r * p)) := by rw [h]; ring
  rw [this]; exact pf_mul hu (pf_mul hw (pf_mul r.2 le_rfl))
theorem norm_sub_pow_prime_sub_le (hp : p.Prime) (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖(u - w) ^ p - (u ^ p - w ^ p)‖ ≤ ‖(p : K)‖ := by
  have h := norm_add_pow_prime_sub_le₂ hp (ultrametric_norm_sub_le_bound hu hw) hw
  rw [sub_add_cancel] at h
  rwa [← norm_neg, show -((u - w) ^ p - (u ^ p - w ^ p)) = u ^ p - (u - w) ^ p - w ^ p by ring]
theorem norm_pow_sub_pow_le_of_norm_sub_le (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) (h : ‖u - w‖ ≤ e) (j : ℕ) : ‖u ^ j - w ^ j‖ ≤ e := by
  induction j with
  | zero => simpa using (norm_nonneg _).trans h
  | succ j ih =>
    have : u ^ (j + 1) - w ^ (j + 1) = u ^ j * (u - w) + w * (u ^ j - w ^ j) := by ring
    rw [this]; exact ultrametric_norm_add_le_bound (pf_mul (norm_pow_le_one_of_norm_le_one₂ hu j) h) (pf_mul hw ih)
theorem norm_sub_le_of_norm_pow_prime_sub_le (hp : p.Prime) (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) (he : 0 ≤ e) (h1 : ‖(p : K)‖ ≤ e ^ p) (h : ‖u ^ p - w ^ p‖ ≤ e ^ p) :
    ‖u - w‖ ≤ e := by
  have h2 := ultrametric_norm_add_le_bound ((norm_sub_pow_prime_sub_le hp hu hw).trans h1) h
  rw [sub_add_cancel, norm_pow] at h2
  exact le_of_pow_le_pow_left₀ hp.ne_zero he h2
theorem exists_nonneg_pow_eq (hp : p ≠ 0) {x : ℝ} (hx : 0 ≤ x) : ∃ e, 0 ≤ e ∧ e ^ p = x :=
  ⟨x ^ ((p : ℝ)⁻¹), Real.rpow_nonneg hx _, Real.rpow_inv_natCast_pow hx hp⟩
theorem exists_nonneg_lt_one_pow_eq (hp : p ≠ 0) {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) : ∃ e, 0 ≤ e ∧ e < 1 ∧ e ^ p = x := by
  obtain ⟨e, h, rfl⟩ := exists_nonneg_pow_eq hp hx
  exact ⟨e, h, (pow_lt_one_iff_of_nonneg h hp).1 h1, rfl⟩
theorem norm_le_one_of_norm_pow_sub_le_one (hp : p ≠ 0) (ha : ‖a‖ ≤ 1) (h : ‖u ^ p - a‖ ≤ 1) : ‖u‖ ≤ 1 := by
  have := ultrametric_norm_add_le_bound h ha
  rw [sub_add_cancel, norm_pow] at this
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp).1 this
def pfT (p : ℕ) (M : Subfield K) (e : ℝ) (a : K) : Prop := ∃ b ∈ M, ‖b‖ ≤ 1 ∧ ‖b ^ p - a‖ ≤ e
theorem pfT_add (hp : p.Prime) (he : ‖(p : K)‖ ≤ e) (hu : pfT p M e u) (hw : pfT p M e w) : pfT p M e (u + w) := by
  obtain ⟨b, b1, b2, b3⟩ := hu
  obtain ⟨c, c1, c2, c3⟩ := hw
  refine ⟨b + c, add_mem b1 c1, ultrametric_norm_add_le_bound b2 c2, ?_⟩
  convert ultrametric_norm_add_le_bound ((norm_add_pow_prime_sub_le₂ hp b2 c2).trans he) (ultrametric_norm_add_le_bound b3 c3) using 2; ring
theorem pfT_sub (hp : p.Prime) (he : ‖(p : K)‖ ≤ e) (hu : pfT p M e u) (hw : pfT p M e w) : pfT p M e (u - w) := by
  obtain ⟨b, b1, b2, b3⟩ := hu
  obtain ⟨c, c1, c2, c3⟩ := hw
  refine ⟨b - c, sub_mem b1 c1, ultrametric_norm_sub_le_bound b2 c2, ?_⟩
  convert ultrametric_norm_add_le_bound ((norm_sub_pow_prime_sub_le hp b2 c2).trans he) (ultrametric_norm_sub_le_bound b3 c3) using 2; ring
omit [IsUltrametricDist K] in
theorem pfT_pow (he : 0 ≤ e) (hu : u ∈ M) (h : ‖u‖ ≤ 1) : pfT p M e (u ^ p) := ⟨u, hu, h, by simpa using he⟩
theorem fieldTower_sa (hp : p.Prime) (he : ‖(p : K)‖ ≤ e) (he0 : 0 < e) (hq0 : 0 ≤ q) (hq : q < 1) (A : K → Prop)
    (h : ∀ a, A a → ‖a‖ ≤ 1 → e < ‖a‖ → ∃ t, pfT p M e t ∧ A (a - t) ∧ ‖a - t‖ ≤ q * ‖a‖) (ha : A a) (h1 : ‖a‖ ≤ 1) : pfT p M e a := by
  have k0 : ∀ a : K, ‖a‖ ≤ e → pfT p M e a := fun a h => ⟨0, zero_mem _, by simp, by simpa [hp.ne_zero] using h⟩
  have key : ∀ k : ℕ, ∀ a, A a → ‖a‖ ≤ 1 → q ^ k * ‖a‖ ≤ e → pfT p M e a := by
    intro k
    induction k with
    | zero => intro a _ _ h; exact k0 a (by simpa using h)
    | succ k ih =>
      intro a ha h1 h2
      rcases le_or_gt ‖a‖ e with h3 | h3
      · exact k0 a h3
      obtain ⟨t, t1, t2, t3⟩ := h a ha h1 h3
      have := pfT_add hp he t1 (ih _ t2 (by nlinarith [norm_nonneg a])
        ((mul_le_mul_of_nonneg_left t3 (pow_nonneg hq0 k)).trans (by rw [← mul_assoc, ← pow_succ]; exact h2)))
      simpa using this
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one he0 hq
  exact key k a ha h1 (by nlinarith [pow_nonneg hq0 k, norm_nonneg a])
def pfG (p : ℕ) (L : Subfield K) : Prop := (∃ q, 0 ≤ q ∧ q < 1 ∧ ∀ x ∈ L, ‖x‖ < 1 → ‖x‖ ≤ q) ∧ (∀ x ∈ L, ‖x‖ ≤ 1 → ∃ y ∈ L, ‖y ^ p - x‖ < 1) ∧
  ∃ π ∈ L, π ≠ 0 ∧ ∀ x ∈ L, x ≠ 0 → ∃ i : ℤ, ‖x‖ = ‖π‖ ^ i
theorem exists_norm_sub_pow_mul_le_of_norm_eq (hp : p.Prime) (hG : pfG p L) : ∃ q, 0 ≤ q ∧ q < 1 ∧ ∀ a ∈ L, ∀ w ∈ L, a ≠ 0 → ‖a‖ = ‖w‖ →
    ∃ y ∈ L, ‖y‖ ≤ 1 ∧ ‖a - y ^ p * w‖ ≤ q * ‖a‖ := by
  obtain ⟨⟨q, q0, q1, hq⟩, h2, -⟩ := hG
  refine ⟨q, q0, q1, fun a ha w hw a0 h => ?_⟩
  have w0 : w ≠ 0 := by rintro rfl; exact a0 (by simpa using h)
  have h1 : ‖a / w‖ ≤ 1 := by rw [norm_div, h, div_self (norm_ne_zero_iff.2 w0)]
  obtain ⟨y, y1, y2⟩ := h2 _ (div_mem ha hw) h1
  refine ⟨y, y1, norm_le_one_of_norm_pow_sub_le_one hp.ne_zero h1 y2.le, ?_⟩
  have : a - y ^ p * w = -((y ^ p - a / w) * w) := by field_simp; ring
  rw [this, norm_neg, norm_mul, h]
  exact mul_le_mul_of_nonneg_right (hq _ (sub_mem (pow_mem y1 _) (div_mem ha hw)) y2) (norm_nonneg _)
omit [IsUltrametricDist K] in
theorem exists_norm_eq_norm_pow_mul_pow (hp : p.Prime) (hG : pfG p L) {r : K} (hr : r ∈ L) (r0 : r ≠ 0) (h : ¬ ∃ z ∈ L, ‖r‖ = ‖z ^ p‖) (ha : a ∈ L) (a0 : a ≠ 0) :
    ∃ z ∈ L, ∃ j < p, ‖a‖ = ‖z ^ p * r ^ j‖ := by
  obtain ⟨-, -, π, h1, h2, h3⟩ := hG
  have := Fact.mk hp
  obtain ⟨i, hi⟩ := h3 r hr r0
  obtain ⟨k, hk⟩ := h3 a ha a0
  have n0 : ‖π‖ ≠ 0 := norm_ne_zero_iff.2 h2
  have i0 : (i : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rintro ⟨c, rfl⟩
    exact h ⟨π ^ c, zpow_mem h1 _, by rw [hi, norm_pow, norm_zpow, mul_comm, zpow_mul, zpow_natCast]⟩
  have : (p : ℤ) ∣ k - i * ((k : ZMod p) / i).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val]; field_simp; ring
  obtain ⟨c, hc⟩ := this
  refine ⟨π ^ c, zpow_mem h1 _, _, ZMod.val_lt ((k : ZMod p) / (i : ZMod p)), ?_⟩
  rw [norm_mul, norm_pow, norm_pow, norm_zpow, hi, hk, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ n0]
  congr 1; linarith
theorem fieldTower_dich (hp : p.Prime) (hG : pfG p L) (hM : L ≤ M) (he : ‖(p : K)‖ ≤ e ^ p) (he0 : 0 < e) (he1 : e < 1) :
    (∀ a ∈ L, ‖a‖ ≤ 1 → pfT p M e a) ∨ ∀ a ∈ L, ‖a‖ ≤ 1 → pfT p M (e ^ p) a → pfT p L e a := by
  obtain ⟨q, q0, q1, hq⟩ := exists_norm_sub_pow_mul_le_of_norm_eq hp hG
  have e1 : e ^ p ≤ e := pow_le_of_le_one he0.le he1.le hp.ne_zero
  by_cases h : ∃ r ∈ L, ‖r‖ ≤ 1 ∧ e < ‖r‖ ∧ pfT p M (e ^ p) r ∧ ¬ ∃ z ∈ L, ‖r‖ = ‖z ^ p‖
  · obtain ⟨r, r1, r2, r3, ⟨s, s1, s2, s3⟩, r5⟩ := h
    refine .inl fun a ha h1 => fieldTower_sa hp (he.trans e1) he0 q0 q1 (· ∈ L) (fun a ha h1 h2 => ?_) ha h1
    have a0 : a ≠ 0 := norm_pos_iff.1 (he0.trans h2)
    obtain ⟨z, z1, j, hj, z2⟩ := exists_norm_eq_norm_pow_mul_pow hp hG r1 (norm_pos_iff.1 (he0.trans r3)) r5 ha a0
    have hw := mul_mem (pow_mem z1 p) (pow_mem r1 j)
    obtain ⟨y, y1, y2, y3⟩ := hq a ha _ hw a0 z2
    refine ⟨_, ?_, sub_mem ha (mul_mem (pow_mem y1 p) hw), y3⟩
    have k : ‖(y * z * s ^ j) ^ p - y ^ p * (z ^ p * r ^ j)‖ ≤ e := by
      have : (y * z * s ^ j) ^ p - y ^ p * (z ^ p * r ^ j) = y ^ p * (z ^ p * ((s ^ p) ^ j - r ^ j)) := by ring
      rw [this]
      refine pf_mul (norm_pow_le_one_of_norm_le_one₂ y2 p) ?_
      have k1 := norm_pow_sub_pow_le_of_norm_sub_le (norm_pow_le_one_of_norm_le_one₂ s2 p) r2 s3 j
      have k2 : e ^ p ≤ ‖r ^ j‖ * e := by
        rw [norm_pow]
        exact (pow_le_pow_of_le_one he0.le he1.le hj).trans
          (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he0.le r3.le j) he0.le)
      rw [norm_mul] at z2 ⊢
      refine (mul_le_mul_of_nonneg_left (k1.trans k2) (norm_nonneg _)).trans ?_
      rw [← mul_assoc, ← z2]; nlinarith
    exact ⟨_, mul_mem (mul_mem (hM y1) (hM z1)) (pow_mem s1 j), norm_le_one_of_norm_pow_sub_le_one hp.ne_zero (pf_mul (norm_pow_le_one_of_norm_le_one₂ y2 p) (z2 ▸ h1)) (k.trans he1.le), k⟩
  · refine .inr fun a ha h1 h2 => fieldTower_sa hp (he.trans e1) he0 q0 q1 (fun a => a ∈ L ∧ pfT p M (e ^ p) a) (fun a ha h1 h2 => ?_) ⟨ha, h2⟩ h1
    obtain ⟨z, z1, z2⟩ : ∃ z ∈ L, ‖a‖ = ‖z ^ p‖ := by
      by_contra c; exact h ⟨a, ha.1, h1, h2, ha.2, c⟩
    obtain ⟨y, y1, y2, y3⟩ := hq a ha.1 _ (pow_mem z1 p) (norm_pos_iff.1 (he0.trans h2)) z2
    rw [← mul_pow] at y3
    have k : ‖y * z‖ ≤ 1 := pf_mul y2 (norm_le_one_of_norm_pow_sub_le_one (a := 0) hp.ne_zero (by simp) (by rw [sub_zero, ← z2]; exact h1))
    have m := mul_mem y1 z1
    exact ⟨_, pfT_pow he0.le m k, ⟨sub_mem ha.1 (pow_mem m p), pfT_sub hp he ha.2 (pfT_pow (by positivity) (hM m) k)⟩, y3⟩
theorem approx_root_mod_p_of_approx (hp : p.Prime) (p0 : (p : K) ≠ 0) (he0 : 0 ≤ e) (h : ∀ a ∈ M, ‖a‖ ≤ 1 → pfT p M e a) {x : K} (hx : x ∈ M) (x1 : ‖x‖ < 1)
    (x2 : e < ‖x‖ ^ p) (ha : a ∈ M) (h1 : ‖a‖ ≤ 1) : pfT p M ‖(p : K)‖ a := by
  have x0 : 0 < ‖x‖ ^ p := he0.trans_lt x2
  refine fieldTower_sa hp le_rfl (norm_pos_iff.2 p0) (div_nonneg he0 x0.le) ((div_lt_one x0).2 x2) (· ∈ M) (fun a ha h1 h2 => ?_) ha h1
  obtain ⟨k, k1, k2⟩ := exists_nat_pow_near_of_lt_one ((norm_nonneg _).trans_lt h2) h1 x0 (pow_lt_one₀ (norm_nonneg _) x1 hp.ne_zero)
  have k0 : 0 < (‖x‖ ^ p) ^ k := pow_pos x0 k
  have n : ‖(x ^ k) ^ p‖ = (‖x‖ ^ p) ^ k := by rw [norm_pow, norm_pow, pow_right_comm]
  have n0 : (x ^ k) ^ p ≠ 0 := norm_pos_iff.1 (n ▸ k0)
  obtain ⟨b, b1, b2, b3⟩ := h (a / (x ^ k) ^ p) (div_mem ha (pow_mem (pow_mem hx k) p)) (by rw [norm_div, n]; exact (div_le_one k0).2 k2)
  have m := mul_mem b1 (pow_mem hx k)
  refine ⟨_, pfT_pow (norm_nonneg _) m (pf_mul b2 (norm_pow_le_one_of_norm_le_one₂ x1.le k)), sub_mem ha (pow_mem m p), ?_⟩
  have : a - (b * x ^ k) ^ p = -((b ^ p - a / (x ^ k) ^ p) * (x ^ k) ^ p) := by rw [sub_mul, div_mul_cancel₀ _ n0]; ring
  rw [this, norm_neg, norm_mul, n, div_mul_eq_mul_div, le_div_iff₀ x0, mul_assoc, ← pow_succ]
  exact mul_le_mul b3 k1.le (by positivity) he0
theorem eventually_lt_and_lt_one_of_pow_eq (hp : p.Prime) {l : ℕ → ℝ} {ρ c : ℝ} (l0 : ∀ n, 0 ≤ l n) (h0 : 0 < ρ) (h1 : ρ < 1) (c0 : 0 ≤ c) (c1 : c < 1)
    (h : ∀ᶠ n in atTop, l n ^ p ^ n = ρ) : ∀ᶠ n in atTop, c < l n ∧ l n < 1 := by
  have t : Tendsto (fun n => c ^ p ^ n) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one c0 c1).comp (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt)
  filter_upwards [h, t.eventually_lt_const h0] with n a b
  exact ⟨lt_of_pow_lt_pow_left₀ _ (l0 n) (a ▸ b), (pow_lt_one_iff_of_nonneg (l0 n) (pow_ne_zero n hp.ne_zero)).1 (a ▸ h1)⟩
theorem fieldTower_ind (hp : p.Prime) (p0 : (p : K) ≠ 0) (p1 : ‖(p : K)‖ < 1) (F : ℕ → Subfield K) (hF : Monotone F) (hG : ∀ n, pfG p (F n)) (hM : ∀ n, F n ≤ M)
    {ρ₀ : ℝ} (hb : ∀ n, ∀ x ∈ F n, ‖x‖ < 1 → ‖x‖ ^ p ^ n ≤ ρ₀) (k : ℕ) : ∀ (l : ℕ → K) (ρ c : ℝ), ρ₀ ^ p ^ k < ρ → 0 < ρ → ρ < 1 → c < 1 →
    (∀ᶠ n in atTop, ‖l (n + 1) ^ p - l n‖ ≤ c) → (∀ᶠ n in atTop, l n ∈ F n) → (∀ᶠ n in atTop, ‖l n‖ ^ p ^ n = ρ) →
    ∃ e, 0 ≤ e ∧ e < 1 ∧ ∀ n, ∀ a ∈ F n, ‖a‖ ≤ 1 → pfT p M e a := by
  induction k with
  | zero =>
    intro l ρ c r0 r1 r2 _ _ h2 h3
    obtain ⟨n, ⟨-, a⟩, b, d⟩ := ((eventually_lt_and_lt_one_of_pow_eq hp (fun n => norm_nonneg (l n)) r1 r2 le_rfl one_pos h3).and (h2.and h3)).exists
    have := hb n _ b a
    simp only [pow_zero, pow_one] at r0
    linarith
  | succ k ih =>
    intro l ρ c r0 r1 r2 c1 h1 h2 h3
    obtain ⟨e, e0, e1, he⟩ := exists_nonneg_lt_one_pow_eq hp.ne_zero ((norm_nonneg (p : K)).trans (le_max_left _ c)) (max_lt p1 c1)
    have hpe : ‖(p : K)‖ ≤ e ^ p := he ▸ le_max_left _ _
    have hce : c ≤ e ^ p := he ▸ le_max_right _ _
    have ee : e ^ p ≤ e := pow_le_of_le_one e0 e1.le hp.ne_zero
    have e0' : 0 < e := (norm_pos_iff.2 p0).trans_le (hpe.trans ee)
    by_cases h : ∃ᶠ n in atTop, ∀ a ∈ F n, ‖a‖ ≤ 1 → pfT p M e a
    · refine ⟨e, e0, e1, fun n a ha => ?_⟩
      obtain ⟨m, m1, m2⟩ := frequently_atTop.1 h n
      exact m2 a (hF m1 ha)
    have big := eventually_lt_and_lt_one_of_pow_eq hp (fun n => norm_nonneg (l n)) r1 r2 e0 e1 h3
    have sh : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
    have hy : ∀ᶠ n in atTop, pfT p (F n) e (l n) := by
      filter_upwards [not_frequently.1 h, h1, h2, sh.eventually h2, big, sh.eventually big] with n a b d f g i
      exact (fieldTower_dich hp (hG n) (hM n) hpe e0' e1).resolve_left a _ d g.2.le ⟨_, hM _ f, i.2.le, b.trans hce⟩
    obtain ⟨y, hy⟩ := Eventually.choice hy
    obtain ⟨e', f0, f1, hf⟩ := exists_nonneg_lt_one_pow_eq hp.ne_zero e0 e1
    obtain ⟨ρ', s0, s1, rfl⟩ := exists_nonneg_lt_one_pow_eq hp.ne_zero r1.le r2
    refine ih y ρ' e' (lt_of_pow_lt_pow_left₀ p s0 (by rwa [← pow_mul, ← pow_succ]))
      (s0.lt_of_ne (by rintro rfl; simp [hp.ne_zero] at r1)) s1 f1 ?_ (hy.mono fun n a => a.1) ?_
    · filter_upwards [hy, sh.eventually hy, h1, sh.eventually big] with n a b d f
      refine norm_sub_le_of_norm_pow_prime_sub_le hp (norm_pow_le_one_of_norm_le_one₂ b.2.1 p) a.2.1 f0 (hf ▸ hpe.trans ee) ?_
      rw [hf]
      convert ultrametric_norm_sub_le_bound (ultrametric_norm_add_le_bound (norm_pow_sub_pow_le_of_norm_sub_le (norm_pow_le_one_of_norm_le_one₂ b.2.1 p) f.2.le b.2.2 p) (d.trans (hce.trans ee))) a.2.2 using 2; ring
    · filter_upwards [hy, big, h3] with n a b d
      have : ‖y n ^ p‖ = ‖l n‖ := by
        have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (a.2.2.trans_lt b.1).ne
        rwa [sub_add_cancel, max_eq_right (a.2.2.trans b.1.le)] at this
      rw [← this, norm_pow, pow_right_comm] at d
      exact (pow_left_inj₀ (by positivity) s0 hp.ne_zero).1 d
end ProPGrothendieck.CurveTowers.U
