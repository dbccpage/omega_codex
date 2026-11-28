/-!
# Fixed-Carrier Ray Homogeneity and Convexity (`ℓ¹` Quotient Functional)

Scopes all results strictly to a **fixed finite carrier** and a **fixed linear
operator ray** `t ↦ t • ω` (`t : Rat`). On such a ray, `t ↦ |t| * Phi_omega`
(with `Phi_omega ≥ 0`) is **convex**, and **not strictly convex** (it is affine
on `[0, ∞)`). It has a unique minimum at `t = 0` only when `Phi_omega > 0`;
on the flat ray `Phi_omega = 0`, it is identically `0` and every `t` is a minimizer.

This fixed-ray model does not by itself cover nonlinear readouts, interactions,
or changing carriers.
-/

namespace GR002.LinearEnergy

theorem rat_abs_mul (a b : Rat) :
    Rat.abs (a * b) = Rat.abs a * Rat.abs b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a * b := Rat.mul_nonneg ha hb
    rw [Rat.abs_of_nonneg hab, Rat.abs_of_nonneg ha, Rat.abs_of_nonneg hb]
  · have hb_le : b ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hb)
    have hnb : 0 ≤ -b := by grind
    have hnab : 0 ≤ -(a * b) := by
      have h : -(a * b) = a * (-b) := by grind
      rw [h]; exact Rat.mul_nonneg ha hnb
    have hab : a * b ≤ 0 := by grind
    rw [Rat.abs_of_nonpos hab, Rat.abs_of_nonneg ha, Rat.abs_of_nonpos hb_le]
    grind
  · have ha_le : a ≤ 0 := Rat.le_of_lt (Rat.not_le.mp ha)
    have hna : 0 ≤ -a := by grind
    have hnab : 0 ≤ -(a * b) := by
      have h : -(a * b) = (-a) * b := by grind
      rw [h]; exact Rat.mul_nonneg hna hb
    have hab : a * b ≤ 0 := by grind
    rw [Rat.abs_of_nonpos hab, Rat.abs_of_nonpos ha_le, Rat.abs_of_nonneg hb]
    grind
  · have ha_le : a ≤ 0 := Rat.le_of_lt (Rat.not_le.mp ha)
    have hb_le : b ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hb)
    have hna : 0 ≤ -a := by grind
    have hnb : 0 ≤ -b := by grind
    have hab : 0 ≤ a * b := by
      have h : a * b = (-a) * (-b) := by grind
      rw [h]; exact Rat.mul_nonneg hna hnb
    rw [Rat.abs_of_nonneg hab, Rat.abs_of_nonpos ha_le, Rat.abs_of_nonpos hb_le]
    grind

theorem rat_abs_add_le (a b : Rat) :
    Rat.abs (a + b) ≤ Rat.abs a + Rat.abs b := by
  have ha1 : a ≤ Rat.abs a := by dsimp [Rat.abs]; split <;> grind
  have ha2 : -a ≤ Rat.abs a := by dsimp [Rat.abs]; split <;> grind
  have hb1 : b ≤ Rat.abs b := by dsimp [Rat.abs]; split <;> grind
  have hb2 : -b ≤ Rat.abs b := by dsimp [Rat.abs]; split <;> grind
  dsimp [Rat.abs]
  split <;> grind

theorem norm_scal_homogeneity (c : Rat) (v_norm : Rat) (h_nonneg : v_norm ≥ 0) :
    Rat.abs (c * v_norm) = Rat.abs c * v_norm := by
  rw [rat_abs_mul, Rat.abs_of_nonneg h_nonneg]

theorem linear_energy_scaling (c : Rat) (Phi1 : Rat) (_hP : Phi1 ≥ 0) :
    Rat.abs c * Phi1 = if c ≥ 0 then c * Phi1 else -c * Phi1 := by
  split
  · next h => rw [Rat.abs_of_nonneg h]
  · next h => rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp h)), Rat.neg_mul]

def l1_3 (v : Rat × Rat × Rat) : Rat :=
  Rat.abs v.1 + Rat.abs v.2.1 + Rat.abs v.2.2

def smul_3 (t : Rat) (v : Rat × Rat × Rat) : Rat × Rat × Rat :=
  (t * v.1, t * v.2.1, t * v.2.2)

def sub_3 (u v : Rat × Rat × Rat) : Rat × Rat × Rat :=
  (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)

theorem l1_3_homogeneity (t : Rat) (v : Rat × Rat × Rat) :
    l1_3 (smul_3 t v) = Rat.abs t * l1_3 v := by
  dsimp [l1_3, smul_3]
  rw [rat_abs_mul, rat_abs_mul, rat_abs_mul]
  grind

theorem residual_candidate_scaling (t : Rat) (omega D_alpha : Rat × Rat × Rat) :
    sub_3 (smul_3 t omega) (smul_3 t D_alpha) = smul_3 t (sub_3 omega D_alpha) := by
  dsimp [sub_3, smul_3]
  apply Prod.ext
  · grind
  · apply Prod.ext <;> grind

theorem quotient_candidate_homogeneity (t : Rat) (omega D_alpha : Rat × Rat × Rat) :
    l1_3 (sub_3 (smul_3 t omega) (smul_3 t D_alpha)) = Rat.abs t * l1_3 (sub_3 omega D_alpha) := by
  rw [residual_candidate_scaling, l1_3_homogeneity]

theorem fixed_carrier_quotient_homogeneity (t : Rat) (Phi_omega : Rat) (h_nonneg : Phi_omega ≥ 0) :
    Rat.abs t * Phi_omega = if t ≥ 0 then t * Phi_omega else -t * Phi_omega := by
  exact linear_energy_scaling t Phi_omega h_nonneg

/-- Uniqueness of the minimum at `t = 0` on a fixed ray requires `Phi_omega > 0`. -/
theorem linear_energy_has_origin_minimum (t : Rat) (Phi_omega : Rat) (h_pos : Phi_omega > 0) :
    Rat.abs t * Phi_omega ≥ 0 ∧ (Rat.abs t * Phi_omega = 0 ↔ t = 0) := by
  constructor
  · exact Rat.mul_nonneg Rat.abs_nonneg (Rat.le_of_lt h_pos)
  · constructor
    · intro h
      rcases Rat.mul_eq_zero.mp h with habs | hphi
      · exact Rat.abs_eq_zero_iff.mp habs
      · exact absurd hphi (Rat.ne_of_gt h_pos)
    · intro ht
      rw [ht, Rat.abs_zero, Rat.zero_mul]

/-- Flat ray (`Phi_omega = 0`): the scaled quotient residual vanishes everywhere. -/
theorem flat_ray_zero_everywhere (t Phi_omega : Rat) (h_zero : Phi_omega = 0) :
    Rat.abs t * Phi_omega = 0 := by
  rw [h_zero, Rat.mul_zero]

/-- Flat ray (`Phi_omega = 0`): every scalar `t` attains the global minimum. -/
theorem flat_ray_all_minimizers (Phi_omega : Rat) (h_zero : Phi_omega = 0) :
    ∀ t s : Rat, Rat.abs t * Phi_omega ≤ Rat.abs s * Phi_omega := by
  intro t s
  rw [h_zero, Rat.mul_zero, Rat.mul_zero]
  exact Rat.le_refl

/-- `t ↦ |t| * c` is convex for `c ≥ 0`. -/
theorem linear_energy_convex (c : Rat) (hc : 0 ≤ c) (t1 t2 lam : Rat)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    Rat.abs (lam * t1 + (1 - lam) * t2) * c ≤
      lam * (Rat.abs t1 * c) + (1 - lam) * (Rat.abs t2 * c) := by
  have htri := rat_abs_add_le (lam * t1) ((1 - lam) * t2)
  rw [rat_abs_mul, rat_abs_mul, Rat.abs_of_nonneg h0, Rat.abs_of_nonneg (by grind : 0 ≤ 1 - lam)] at htri
  have hmul : Rat.abs (lam * t1 + (1 - lam) * t2) * c ≤
      (lam * Rat.abs t1 + (1 - lam) * Rat.abs t2) * c :=
    Rat.mul_le_mul_of_nonneg_right htri hc
  grind

/-- `t ↦ |t| * c` is affine on `[0, ∞)` and therefore NOT strictly convex (even for `c > 0`). -/
theorem linear_energy_affine_on_nonneg (c t1 t2 : Rat) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) :
    Rat.abs ((t1 + t2) / 2) * c = (Rat.abs t1 * c + Rat.abs t2 * c) / 2 := by
  have hmid : 0 ≤ (t1 + t2) / 2 := by grind
  rw [Rat.abs_of_nonneg hmid, Rat.abs_of_nonneg h1, Rat.abs_of_nonneg h2]
  grind

end GR002.LinearEnergy
