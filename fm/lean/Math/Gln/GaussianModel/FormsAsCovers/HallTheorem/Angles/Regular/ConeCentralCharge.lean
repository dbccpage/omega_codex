import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.FractionalTwist
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section

namespace FormsAsCovers.Hall.Angles.Regular

open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Straightening Filter Topology

variable {r : ℕ} {s : Setting r} {σ σ' τ τ' : Stability s.D} {Z : Set (CentralCharge r)} {K g G φ φ' ψ ψ' ε : ℝ} {η : ℚ}

structure IsStep (σ τ : Stability s.D) (η : ℚ) (γ : ℂ) : Prop where
  Z (X : s.D) : (η : ℝ) * τ.Z X = σ.Z ((s.T η).obj X) - (1 - (η : ℝ) * γ) * σ.Z X
  lower : σ.Raises τ.toSlicing id 0
  upper : τ.Raises σ.toSlicing id π

abbrev Offset (σ τ : Stability s.D) (ψ φ : ℝ) : Prop := (σ.rotate ψ).Turns τ.toSlicing id φ

theorem Offset.turns {F : s.D → s.D} (h : Offset σ τ ψ φ) (h' : Offset σ' τ' ψ' φ') (t : σ.Turns σ'.toSlicing F ε) :
    τ.Turns τ'.toSlicing F (φ + (ε + |ψ - ψ'|) + φ') :=
  have k : (σ.rotate ψ).Turns (σ'.rotate ψ').toSlicing F (ε + |ψ - ψ'|) :=
    ⟨fun θ _ b => show σ'.below _ _ from (t.below (θ := θ - ψ) b).mono (by linarith [neg_abs_le (ψ - ψ')]),
      fun θ _ b => show σ'.above _ _ from (t.above (θ := θ - ψ) b).mono (by linarith [le_abs_self (ψ - ψ')])⟩
  (h.symm.comp k).comp h'

def centre (μ : ℝ) (γ : ℂ) : ℝ := arctan (μ * γ.re) - π / 2

private theorem ratios {x y μ m P Q F W e : ℝ} (hx : |x| ≤ G) (hy : |y| ≤ G) (y0 : y ≤ 0) (big : g ≤ x ^ 2 + y ^ 2) (μ0 : 0 ≤ μ) (μ1 : μ * G ≤ 1) (m0 : 0 ≤ m)
    (P0 : 0 ≤ P) (P1 : (e + 2 * G) * P ≤ μ * g / 16 * m) (Q0 : m / 2 ≤ Q) (hW : μ * G * |W| ≤ μ * g / 16 * m + e * F) :
    (-y / 4 + μ * g / 8) * m ≤ e * (F - P) + (x * P - y * Q) + μ * x * (W + (x * Q + y * P)) := by
  have a : |μ * x| ≤ μ * G := by rw [abs_mul, abs_of_nonneg μ0]; gcongr
  have h₁ : -(μ * G * |W|) ≤ μ * x * W := neg_le_of_abs_le (by rw [abs_mul]; gcongr)
  have h₂ : -G ≤ μ * x * y := neg_le_of_abs_le (by rw [abs_mul]; grw [a, μ1, hy, one_mul])
  have h₃ : μ * y ^ 2 ≤ -y := by rw [abs_of_nonpos y0] at hy; nlinarith [(mul_le_mul_of_nonneg_left hy μ0).trans μ1]
  have h₄ : 0 ≤ μ * x ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_right h₂ P0, mul_le_mul_of_nonneg_right (neg_le_of_abs_le hx) P0, mul_le_mul_of_nonneg_right h₃ m0,
    mul_le_mul_of_nonneg_left Q0 (show 0 ≤ -y + μ * x ^ 2 by linarith), mul_le_mul_of_nonneg_left big (mul_nonneg μ0 m0), mul_nonneg h₄ m0]

theorem exists_ahead (c : IsCompact Z) (adm : ∀ z ∈ Z, Admissible z) (n : Narrow r K η) (K0 : 0 < K) (g0 : 0 < g) (G0 : 0 < G) :
    ∃ μ₀ > 0, ∀ μ ∈ Ioc 0 μ₀, ∀ (s : Setting r) (σ : Stability s.D), ∀ z ∈ Z, Good σ z K → ∀ γ : ℂ, g ≤ ‖γ‖ ^ 2 → ‖γ‖ ≤ G → γ.im ≤ 0 →
      Ahead (σ.rotate (centre μ γ)) (fun X => step η γ z (s.χ X)) (-γ.im / 8 + μ * g / 16) := by
  have := one_le_quotBound r; have := two_le_pi
  have η0 : (0 : ℝ) < η := mod_cast n.1
  obtain ⟨ζ, ζ0, ζ1⟩ := exists_pos_mul_lt (show 0 < g / 16 by positivity) (G * K * quotBound r)
  obtain ⟨C, C0, turning⟩ := exists_turning c adm n K0 ζ0
  obtain ⟨μ₀, pos, small⟩ := exists_pos_mul_lt (inv_pos.2 η0) (G * K * quotBound r * C)
  refine ⟨min μ₀ (1 / G), by positivity, fun μ ⟨μ0, μ1⟩ s σ z mem h γ big le im => ?_⟩
  obtain ⟨μ1, μ2⟩ := le_min_iff.1 μ1
  obtain ⟨w, w0, w1⟩ := exists_pos_mul_lt (show 0 < μ * g / 16 by positivity) ((η : ℝ)⁻¹ + 2 * G)
  refine ⟨min w (1 / 2), by positivity, fun θ X b => ?_⟩
  obtain ⟨θ, rfl⟩ : ∃ t, t + centre μ γ = θ := ⟨_, sub_add_cancel ..⟩
  replace b : σ.Between (θ - min w (1 / 2)) θ X := Between.mono (a := θ + centre μ γ - _ - centre μ γ) (b := θ + centre μ γ - centre μ γ) ⟨b.1, b.2⟩
  have := min_le_left w (1 / 2); have := min_le_right w (1 / 2); have m0 := σ.mass_nonneg X
  obtain ⟨F0, hF⟩ := turning s σ z mem h θ X b.mono
  have eP := σ.rk_eq_proj (θ := θ - π / 2) b.mono
  have key := ratios (g := g) (m := σ.mass X) (P := σ.proj (θ - π / 2) X) (Q := σ.proj θ X) (F := σ.proj (θ - π / 2) ((s.T η).obj X))
    (W := re θ (z (quot η (s.χ X)))) (e := (η : ℝ)⁻¹) ((Complex.abs_re_le_norm γ).trans le) ((Complex.abs_im_le_norm γ).trans le) im
    (big.trans_eq (by rw [Complex.sq_norm, Complex.normSq_apply]; ring)) μ0.le ((le_div_iff₀ G0).1 μ2) m0 (by simp [← eP])
    (by rw [← eP]; grw [rk_le_of_above σ (θ := θ - π / 2) b.1 w0.le, ← w1.le, mul_assoc])
    (by nlinarith only [σ.mass_mul_cos_le (θ := θ) (w := 1) b.mono (by angles), one_sub_sq_div_two_le_cos (x := 1), m0]) (by
      grw [abs_re_le, h.quot_le (by rw [abs_of_pos η0]; nlinarith only [n.2, two_le_speed r K, η0]), hF]
      grw [← μ1] at small
      linarith [mul_le_mul_of_nonneg_right small.le F0, mul_le_mul_of_nonneg_right ζ1.le (mul_nonneg μ0.le m0)])
  have cs : 1 / 2 ≤ cos (arctan (μ * γ.re)) := by
    have : |μ * γ.re| ≤ 1 := by rw [abs_mul, abs_of_pos μ0]; grw [Complex.abs_re_le_norm, le]; exact (le_div_iff₀ G0).1 μ2
    rw [cos_arctan]; gcongr; exact sqrt_le_iff.2 ⟨by simp, by linarith [(sq_le_one_iff_abs_le_one _).2 this]⟩
  have := neg_nonneg.2 im
  refine (le_of_eq ?_).trans ((mul_le_mul cs key (by positivity) (by linarith)).trans_eq ?_)
  · rw [Stability.mass_rotate]; ring
  rw [show θ + centre μ γ = θ - π / 2 + arctan (μ * γ.re) by unfold centre; ring, re_angle, ← tan_mul_cos (cos_arctan_pos _).ne', tan_arctan, sub_add_cancel]
  simp only [re, Stability.proj, h.Z_twist, step_apply, ← h.Z, cos_sub_pi_div_two, sin_sub_pi_div_two, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp; ring

theorem exists_step (c : IsCompact Z) (adm : ∀ z ∈ Z, Admissible z) (n : Narrow r K η) (K0 : 0 < K) (g0 : 0 < g) (G0 : 0 < G) :
    ∃ K' > 0, ∃ C > 0, ∃ μ, ∃ φ < π / 2, ∀ (s : Setting r) (σ : Stability s.D), ∀ z ∈ Z, Good σ z K → ∀ γ : ℂ, g ≤ ‖γ‖ ^ 2 → ‖γ‖ ≤ G → γ.im ≤ 0 →
      ∃ τ, Good τ (step η γ z) K' ∧ IsStep σ τ η γ ∧ Offset σ τ (centre μ γ) φ ∧
        ∀ X, τ.mass X ≤ C * σ.mass X ∧ σ.mass X ≤ C * τ.mass X ∧ -γ.im * σ.mass X ≤ 16 * τ.mass X := by
  have := one_le_quotBound r
  have η0 : (0 : ℝ) < η := mod_cast n.1
  obtain ⟨μ, μ0, ahead⟩ := exists_ahead c adm n K0 g0 G0
  obtain ⟨B, B1, B2⟩ : ∃ B, (K * quotBound r + G * K) * K ≤ B ∧ μ * g / 16 ≤ B := ⟨_, le_max_left .., le_max_right ..⟩
  have B0 : 0 < B := lt_of_lt_of_le (by positivity) B2
  have κ1 (ν : Ioc 0 μ) : ν * g / 16 ≤ B := by grw [ν.2.2]; exact B2
  have κ0 (ν : Ioc 0 μ) : 0 < ν * g / 16 := by have := ν.2.1; positivity
  have mem (ν : Ioc 0 μ) := sectorAngle_mem (κ0 ν) (κ1 ν)
  let top : Ioc 0 μ := ⟨μ, μ0, le_rfl⟩
  have cp := cos_pos_of_mem_Ioo ⟨(neg_neg_of_pos (half_pos pi_pos)).trans_le (mem top).1, (mem top).2⟩
  obtain ⟨C, C1, C2⟩ : ∃ C, B / cos (sectorAngle (top * g / 16) B) ≤ C ∧ 2 / (μ * g / 16) ≤ C := ⟨_, le_max_left .., le_max_right ..⟩
  have C0 : 0 < C := lt_of_lt_of_le (by positivity) C2
  refine ⟨max (K * quotBound r + G * K) (K * C), by positivity, C, C0, μ, _, (mem top).2, fun s σ z m h γ big le im => ?_⟩
  have norm : ‖step η γ z‖ ≤ K * quotBound r + G * K := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
    rw [step_apply]
    grw [norm_add_le, norm_mul, h.quot_le (by rw [abs_of_pos η0]; nlinarith only [n.2, two_le_speed r K, η0]), norm_der, le, z.le_of_opNorm_le h.norm]; linarith
  replace ahead (ν : Ioc 0 μ) := ahead ν ν.2 s σ z m h γ big le im
  choose τ eZ t using fun ν : Ioc 0 μ => Ahead.exists (σ := σ.rotate (centre ν γ)) (Z := fun X => step η γ z (s.χ X))
    (let ⟨w, p, k⟩ := ahead ν; ⟨w, p, fun θ E b => (mul_le_mul_of_nonneg_right (by linarith) (Stability.mass_nonneg ..)).trans (k θ E b)⟩)
    (by rw [Stability.mass_rotate]; exact h.complete.of_bounded fun _ ⟨_, _, k⟩ => ⟨_, _, fun n => ⟨(k n).1, (k n).2⟩⟩)
    (s.additive.map (step η γ z).toAddMonoidHom) (κ0 ν) (κ1 ν) fun X => by
      rw [Stability.mass_rotate]
      exact (ContinuousLinearMap.le_of_opNorm_le_of_le _ norm (h.bound X)).trans (mul_assoc _ K _ ▸ mul_le_mul_of_nonneg_right B1 (σ.mass_nonneg X))
  have := Subtype.preconnectedSpace (isPreconnected_Ioc (a := 0) (b := μ))
  have const : IsLocallyConstant τ := (IsLocallyConstant.iff_eventually_eq _).2 fun ν => by
    have c : Continuous fun x : Ioc 0 μ => sectorAngle (x * g / 16) B + (0 + |centre x γ - centre ν γ|) + sectorAngle (ν * g / 16) B := by
      unfold sectorAngle centre; fun_prop
    exact (c.continuousAt (x := ν) |>.eventually_le_const (u := π) (by simp; linarith [(mem ν).2])).mono fun x l =>
      Stability.eq_of_turns ((Offset.turns (t x) (t ν) (.refl _)).mono l) (by rw [eZ, eZ])
  have close (ε) (p : 0 < ε) : ∃ ψ, |ψ| ≤ ε ∧ Offset σ (τ top) (ψ - π / 2) (π / 2) := by
    obtain ⟨ν, p, l, k⟩ := ((eventually_le_nhds μ0).and (((by fun_prop : Continuous fun x => |arctan (x * γ.re)|).tendsto' 0 0 (by simp)).eventually_le_const p)).exists_gt
    exact ⟨_, k, const.apply_eq_of_preconnectedSpace ⟨ν, p, l⟩ top ▸ (t ⟨ν, p, l⟩).mono (mem _).2.le⟩
  have low (X) := (eZ top ▸ ahead top).le_mass (by linarith [κ0 top]) (t top) (mem top) X
  simp only [Stability.mass_rotate, top] at low
  have ge (X) : σ.mass X ≤ C * (τ top).mass X := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right C2 (by simp))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith [low X, mul_nonneg (neg_nonneg.2 im) (σ.mass_nonneg X)]
  refine ⟨τ top, ⟨congrFun (eZ top), ?_, norm.trans (le_max_left ..), fun X => ?_, ?_⟩, ⟨fun X => ?_, fun θ X b => ?_, fun θ X b => ?_⟩, t top,
    fun X => ⟨?_, ge X, by linarith [low X, mul_nonneg (mul_pos μ0 g0).le (σ.mass_nonneg X)]⟩⟩
  on_goal 1 => refine (h.complete.of_bounded fun A b => let ⟨_, _, k⟩ := (t top).symm.bounded b; ⟨_, _, fun n => ⟨(k n).1, (k n).2⟩⟩).of_le (c' := C) (τ top).isNorm ge fun X => ?_
  any_goals
    refine le_trans ?_ (mul_le_mul_of_nonneg_right C1 (σ.mass_nonneg X))
    rw [div_mul_eq_mul_div, le_div_iff₀ cp, ← σ.mass_rotate (a := centre top γ)]
    refine Stability.mass_le_of_turns _ (F := id) (fun _ _ _ t => t) (t top) (mem top) (fun X => ?_) X
    rw [Stability.mass_rotate, eZ]
    exact (ContinuousLinearMap.le_of_opNorm_le_of_le _ norm (h.bound X)).trans (mul_assoc _ K _ ▸ mul_le_mul_of_nonneg_right B1 (σ.mass_nonneg X))
  · have := (τ top).mass_nonneg X; grw [h.bound, ge, ← le_max_right, mul_assoc]
  · obtain ⟨ε, p, l⟩ := exists_pos_mul_lt (sub_pos.2 (mem top).2) (speed r K)
    exact ⟨_, by rw [sub_self, abs_zero]; linarith [(mem top).2], ε, p, fun a k =>
      Offset.turns (t top) (t top) (h.turns a (mul_le_mul_of_nonneg_left k (speed_nonneg r K)))⟩
  · rw [eZ, h.Z_twist, h.Z]; simp only [step_apply]; ring
  · refine (τ top).below_of_forall_gt fun a l => ?_
    obtain ⟨ψ, k, o⟩ := close _ (sub_pos.2 l)
    exact (o.below (θ := θ + (ψ - π / 2)) (show σ.below _ X from b.mono)).mono (by linarith [le_of_abs_le k])
  · refine σ.below_of_forall_gt fun a l => ?_
    obtain ⟨ψ, k, o⟩ := close _ (sub_pos.2 l)
    exact below.mono (a := θ + π / 2 - (ψ - π / 2)) (o.symm.below b) (by linarith [neg_le_of_abs_le k])

end FormsAsCovers.Hall.Angles.Regular
