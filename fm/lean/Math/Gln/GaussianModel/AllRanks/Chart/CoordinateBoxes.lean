import Gln.GaussianModel.AllRanks.Chart.Coordinates

noncomputable section

namespace Grand.Tube

open Matrix

variable {n : ℕ} {R s : ℝ} {x y : Coord n}

def radius (n : ℕ) (R : ℝ) : ℝ := (3200 * (n + 1) ^ 2 * R ^ 3)⁻¹

theorem radius_pos (h : 0 < R) : 0 < radius n R := by unfold radius; positivity

theorem radius_le (h : 1 ≤ R) : radius n R ≤ R⁻¹ := inv_anti₀ (by linarith) <|
  (le_self_pow₀ h three_ne_zero).trans (le_mul_of_one_le_left (by positivity) (by nlinarith [n.cast_nonneg (α := ℝ)]))

structure Box (n : ℕ) where
  height : ℝ
  center : Coord n
  ω : Coord n → ℝ
  center_le : center.HeightLE height
  smooth : ContDiff ℝ (⊤ : ℕ∞) ω
  nonneg : ∀ x, 0 ≤ ω x
  support : ∀ {x}, ω x ≠ 0 → ‖x - center‖ ≤ radius n height

theorem one_add_pow_le {η : ℝ} (h : 0 ≤ η) {m : ℕ} (l : 2 * m * η ≤ 1) : (1 + η) ^ m ≤ 1 + 2 * m * η := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast at l ⊢
    rw [pow_succ]; nlinarith [ih (by linarith)]

theorem Coord.ShapeLE.rigid (h : x.ShapeLE R) {a : Matrix (Fin n) (Fin n) ℤ} {M : ℝ} (hM : 3 ≤ M)
    (l : ∀ t, quad x.Q (t + M • ofInt a *ᵥ t) ≤ (1 + (25 * R ^ 2)⁻¹) * quad x.Q t) : a = 0 := by
  have r := h.pos
  have e : (25 * R ^ 2)⁻¹ ≤ 25⁻¹ := inv_anti₀ (by norm_num) (by nlinarith [h.one_le])
  have m : 9 ≤ M ^ 2 := by nlinarith
  have half (t) : 2 * quad x.Q (ofInt a *ᵥ t) ≤ quad x.Q t := by
    have := quad_sub_le h.posSemidef (t + M • ofInt a *ᵥ t) t
    rw [add_sub_cancel_left, quad_smul_vec] at this
    linarith [l t, mul_le_mul_of_nonneg_right e (h.nonneg t), mul_le_mul_of_nonneg_right m (h.nonneg (ofInt a *ᵥ t)), h.nonneg t]
  have small {t} (k : R * quad x.Q (pt t) < 1) : t = 0 := by_contra fun z => k.not_ge ((one_le_dot z).trans (h.lower _))
  have key (k : ℕ) : ∀ t, quad x.Q (pt t) ≤ R → R * quad x.Q (pt t) < 2 ^ k → a *ᵥ t = 0 := by
    induction k with
    | zero => exact fun t _ k => by rw [small (t := t) (by simpa using k), mulVec_zero]
    | succ k ih => ?_
    intro t b c
    have d := half (pt t)
    have z := h.nonneg (pt (a *ᵥ t))
    rw [ofInt_mulVec] at d
    have o := ih (a *ᵥ t) (by linarith) (by rw [pow_succ] at c; nlinarith)
    refine small ?_
    rcases z.eq_or_lt with z | z
    · simp [← z]
    obtain ⟨c, hc⟩ : ∃ c, pt t ⬝ᵥ x.Q *ᵥ pt (a *ᵥ t) = -c * quad x.Q (pt (a *ᵥ t)) := ⟨-(_ / _), by rw [neg_neg, div_mul_cancel₀ _ z.ne']⟩
    have f := l (pt t + c • pt (a *ᵥ t))
    rw [mulVec_add, mulVec_smul, ofInt_mulVec, ofInt_mulVec, o, pt_zero, smul_zero, add_zero, add_assoc, ← add_smul,
      quad_add_smul h.posSemidef.1, quad_add_smul h.posSemidef.1, hc] at f
    have p : 0 ≤ (25 * R ^ 2)⁻¹ * (c ^ 2 * quad x.Q (pt (a *ᵥ t))) := by positivity
    have : quad x.Q (pt (a *ᵥ t)) ≤ (25 * R ^ 2)⁻¹ * R := by
      linarith [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (25 * R ^ 2)⁻¹), mul_le_mul_of_nonneg_right m z.le]
    exact (mul_le_mul_of_nonneg_left this r.le).trans_lt (by field_simp; norm_num)
  ext i j
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (R * quad x.Q (pt (Pi.single j 1))) one_lt_two
  simpa using congr($(key k _ (by simpa using h.upper (Pi.single j 1)) hk) i)

namespace Box

instance : Membership (Coord n) (Box n) := ⟨fun b x => x.Valid ∧ ‖x - b.center‖ ≤ radius n b.height⟩

variable (b : Box n)

theorem mem_iff : x ∈ b ↔ x.Valid ∧ ‖x - b.center‖ ≤ radius n b.height := Iff.rfl

theorem one_le : 1 ≤ b.height := b.center_le.one_le

theorem height_pos : 0 < b.height := b.center_le.pos

theorem center_mem : b.center ∈ b := ⟨b.center_le.1.1, by simpa using (radius_pos b.height_pos).le⟩

theorem mem_of_ne (v : x.Valid) (h : b.ω x ≠ 0) : x ∈ b := ⟨v, b.support h⟩

theorem norm_le (h : ‖x - b.center‖ ≤ radius n b.height) : ‖x‖ ≤ 3 * b.height := by
  linarith [norm_sub_norm_le x b.center, b.center_le.norm_le, radius_le (n := n) b.one_le, inv_le_one_of_one_le₀ b.one_le, b.one_le]

theorem hasCompactSupport : HasCompactSupport b.ω :=
  .intro (isCompact_closedBall b.center (radius n b.height)) fun _ h => by_contra fun z => h (mem_closedBall_iff_norm.2 (b.support z))

@[simps height center] def about (h : x.HeightLE R) : Box n :=
  let β : ContDiffBump x := ⟨radius n R / 2, radius n R, half_pos (radius_pos h.pos), half_lt_self (radius_pos h.pos)⟩
  ⟨R, x, β, h, β.contDiff, fun _ => β.nonneg, fun z => (mem_ball_iff_norm.1 (β.support_eq.le z)).le⟩

theorem about_eq_one (h : x.HeightLE R) (l : ‖y - x‖ ≤ radius n R / 2) : (about h).ω y = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (mem_closedBall_iff_norm.2 l)

theorem about_le_one (h : x.HeightLE R) (y) : (about h).ω y ≤ 1 := ContDiffBump.le_one _

def slack : ℝ := 1 + (400 * (n + 1) * b.height ^ 2)⁻¹

theorem one_le_slack : 1 ≤ b.slack := le_add_of_nonneg_right (by positivity)

theorem slack_pow {m : ℕ} (l : m ≤ 2 * n + 2) : b.slack ^ m ≤ 1 + (100 * b.height ^ 2)⁻¹ := by
  have r := b.height_pos
  have e : 2 * ((2 * n + 2 : ℕ) : ℝ) * (400 * (n + 1) * b.height ^ 2)⁻¹ = (100 * b.height ^ 2)⁻¹ := by push_cast; field_simp; norm_num
  rw [← e]
  exact (pow_le_pow_right₀ b.one_le_slack l).trans
    (one_add_pow_le (by positivity) (e ▸ inv_le_one_of_one_le₀ (by nlinarith [b.one_le])))

theorem slack_pow_le {m : ℕ} (l : m ≤ 2 * n + 2) : b.slack ^ m ≤ 101 / 100 := by
  linarith [b.slack_pow l, inv_anti₀ (by norm_num) (by nlinarith [b.one_le] : 100 ≤ 100 * b.height ^ 2)]

variable {b}

theorem near (h : x ∈ b) : 8 * n * b.height * ‖x - b.center‖ ≤ b.slack - 1 := by
  have r := b.height_pos
  calc _ ≤ 8 * (n + 1) * b.height * radius n b.height := by gcongr; exacts [by linarith, h.2]
    _ = _ := by unfold radius slack; field_simp; ring

theorem slack_le : b.slack ≤ 101 / 100 := by simpa using b.slack_pow_le (m := 1) (by omega)

theorem heightLE (h : x ∈ b) : x.HeightLE (2 * b.height) := b.center_le.of_near h.1 (by linarith [near h, b.slack_le])

theorem quad_le_slack (hx : x ∈ b) (hy : y ∈ b) (t) : quad x.Q t ≤ b.slack ^ 2 * quad y.Q t := by
  have l : b.slack - 1 ≤ 1 := by linarith [b.slack_le]
  have u := (b.center_le.1.near hx.1 (near hx) l t).2
  have v := (b.center_le.1.near hy.1 (near hy) l t).1
  linarith [mul_le_mul_of_nonneg_left v (zero_le_one.trans b.one_le_slack)]

theorem quad_le (hx : x ∈ b) (hy : y ∈ b) (t) : quad x.Q t ≤ 101 / 100 * quad y.Q t :=
  (quad_le_slack hx hy t).trans (mul_le_mul_of_nonneg_right (b.slack_pow_le (by omega)) (hy.1.nonneg t))

theorem det_le_slack (hx : x ∈ b) (hy : y ∈ b) : x.Q.det ≤ b.slack ^ (2 * n) * y.Q.det := by
  simpa [pow_mul] using det_le_of_le (heightLE hy).posDef hx.1.posSemidef (quad_le_slack hx hy)

theorem density_le (hx : x ∈ b) (hy : y ∈ b) : x.density ≤ 101 / 100 * y.density := by
  have p := (heightLE hx).posDef.det_pos
  have q := (heightLE hy).posDef.det_pos
  have l := (det_le_slack hy hx).trans (mul_le_mul_of_nonneg_right (b.slack_pow_le (by omega)) p.le)
  rw [Coord.density, Coord.density, le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), Real.sqrt_le_left (by positivity),
    mul_pow, Real.sq_sqrt p.le]
  linarith

theorem rigid_blurred (hx : x ∈ b) (p : 0 < s) {γ} (hy : (x.flow s).act γ ∈ b) {M : ℕ} (hM : 3 ≤ M)
    (e : γ.1.map (Int.cast : ℤ → ZMod M) = 1) : γ = 1 := by
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin n) (Fin n) ℤ, γ.1 = 1 + (M : ℤ) • a := by
    have this (i j) : (M : ℤ) ∣ γ.1 i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simpa [Matrix.one_apply] using congr($e i j).symm
    choose a ha using this
    exact ⟨of a, by ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul]; linarith [ha i j]⟩
  have o := b.one_le_slack
  have k (t) : quad x.Q t ≤ b.slack ^ (2 * n) * quad (x.flow s).Q t := by
    rcases le_total s 1 with l | l
    · exact hx.1.le_flow p (l.trans (one_le_pow₀ o)) (one_le_pow₀ o) t
    have d := ((heightLE hx).flow p le_rfl ((inv_le_one_of_one_le₀ l).trans l)).posDef
    have u := quad_mul_det_le d hx.1.posSemidef.1 (hx.1.flow_le l) t
    have v := mul_le_mul_of_nonneg_left (det_le_slack hx hy) (quad_nonneg d.posSemidef t)
    rw [Coord.det_act] at v
    exact le_of_mul_le_mul_right (by linarith) d.det_pos
  have : a = 0 := (heightLE hx).1.rigid (M := M) (by exact_mod_cast hM) fun t => calc
    _ = quad x.Q (ofInt γ.1 *ᵥ t) := by
      rw [show ofInt γ.1 = 1 + (M : ℝ) • ofInt a by ext; simp only [ha, ofInt_apply, Matrix.add_apply, Matrix.smul_apply]; simp [Matrix.one_apply],
        add_mulVec, one_mulVec, smul_mulVec]
    _ ≤ b.slack ^ (2 * n) * (b.slack ^ 2 * quad x.Q t) := (k _).trans (by rw [← Coord.quad_act]; gcongr; exact quad_le_slack hy hx t)
    _ ≤ _ := by
      rw [← mul_assoc, ← pow_add, show 25 * (2 * b.height) ^ 2 = 100 * b.height ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (b.slack_pow le_rfl) (hx.1.nonneg t)
  exact Units.ext (by simp [ha, this])

theorem rigid_sharp (hx : x ∈ b) (q : x.q = 0) {γ} (hy : x.act γ ∈ b) : γ = 1 := by
  have r := b.height_pos
  have d : ‖x.act γ - x‖ ≤ 2 * radius n b.height := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (x.act γ) b.center x, norm_sub_rev x b.center, hx.2, hy.2]
  ext i j
  suffices (γ.1 - 1).col j = 0 by simpa [sub_eq_zero] using congr($this i)
  by_contra z
  have l := (one_le_dot z).trans ((heightLE hx).le_length _)
  have e : x.g *ᵥ pt ((γ.1 - 1).col j) = fun i => (x.act γ - x).g i j := by
    ext i; simp [mulVec, dotProduct, mul_sub, Matrix.mul_apply, Matrix.one_apply]
  rw [q, quad_zero, zero_add, e] at l
  have u : (fun i => (x.act γ - x).g i j) ⬝ᵥ (fun i => (x.act γ - x).g i j) ≤ ∑ _ : Fin n, (2 * radius n b.height) ^ 2 :=
    Finset.sum_le_sum fun i _ => by rw [← sq, ← sq_abs]; gcongr; exact (Coord.abs_g_le _ i j).trans d
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at u
  have a := radius_pos (n := n) r
  have v : b.height * radius n b.height ≤ 1 := (mul_le_mul_of_nonneg_left (radius_le b.one_le) r.le).trans mul_inv_le_one
  have w : 3200 * n * radius n b.height ≤ 1 := by
    rw [radius, mul_inv_le_iff₀ (by positivity), one_mul]
    exact le_trans (by nlinarith [n.cast_nonneg (α := ℝ)]) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ b.one_le))
  linarith [mul_le_mul v w (by positivity) zero_le_one, mul_le_mul_of_nonneg_left u r.le]

end Box

end Grand.Tube
