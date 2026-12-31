import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GlobalStatements
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.EpsilonGammaBounds

theorem inv_gamma_shift (z : ℂ) (J : ℕ) :
    (Complex.Gamma z)⁻¹ = (∏ j ∈ Finset.range J, (z + j)) * (Complex.Gamma (z + J))⁻¹ := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [ih, Finset.prod_range_succ, Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (z + J)]
    push_cast
    rw [mul_assoc, add_assoc]

def fac (M : ℕ) (s u : ℂ) : ℂ :=
  I ^ M * ArtinGalois.PW.ComplexGammaFactor (1 / 2 - u - s + (M : ℂ) / 2) / ArtinGalois.PW.ComplexGammaFactor (1 / 2 + u + s + (M : ℂ) / 2)

theorem fac_eq (M : ℕ) (s u : ℂ) : fac M s u = I ^ M * (2 * Real.pi : ℂ) ^ (2 * (u + s)) *
    (Complex.Gamma (1 / 2 - u - s + (M : ℂ) / 2) * (Complex.Gamma (1 / 2 + u + s + (M : ℂ) / 2))⁻¹) := by
  unfold fac ArtinGalois.PW.ComplexGammaFactor
  have hp : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  set z := 1 / 2 - u - s + (M : ℂ) / 2 with hz
  set z' := 1 / 2 + u + s + (M : ℂ) / 2 with hz'
  have e : 2 * (u + s) = z' - z := by rw [hz, hz']; ring
  rw [e, Complex.cpow_sub _ _ hp, Complex.cpow_neg, Complex.cpow_neg]
  have h1 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (x := (2 * Real.pi : ℂ)) (y := 1) one_ne_zero).2 hp
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  field_simp

theorem fac_diff (M : ℕ) (s : ℂ) {t : ℝ} (hs : t + s.re ≤ 1 / 2) :
    DifferentiableOn ℂ (fac M s) {u | u.re < t} := by
  intro u hu
  refine DifferentiableAt.differentiableWithinAt ?_
  rw [funext (fac_eq M s)]
  have hp : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hg : DifferentiableAt ℂ (fun u => Complex.Gamma (1 / 2 - u - s + (M : ℂ) / 2)) u := by
    refine (Complex.differentiableAt_Gamma _ fun m h => ?_).comp u (by fun_prop)
    have := congrArg Complex.re h
    simp at this
    have : u.re < t := hu
    have := Nat.cast_nonneg (α := ℝ) m
    have := Nat.cast_nonneg (α := ℝ) M
    linarith
  have hi : DifferentiableAt ℂ (fun u => (Complex.Gamma (1 / 2 + u + s + (M : ℂ) / 2))⁻¹) u :=
    (Complex.differentiable_one_div_Gamma _).comp u (by fun_prop)
  exact ((differentiableAt_const _).mul ((differentiableAt_id.add (differentiableAt_const s)).const_mul 2
    |>.const_cpow (Or.inl hp))).mul (hg.mul hi)

theorem pow2pi {d A : ℝ} (hd : |d| ≤ A) : (2 * Real.pi) ^ (-A) ≤ (2 * Real.pi) ^ d ∧
    (2 * Real.pi) ^ d ≤ (2 * Real.pi) ^ A :=
  ⟨Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (abs_le.1 hd).1,
   Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (abs_le.1 hd).2⟩

set_option maxHeartbeats 800000 in
theorem fac_bd (hSt : ArtinGalois.AutomorphicAnalyticInputs.StirlingGammaRatioBound) (x₀ t : ℝ) (J : ℕ) (ht : 0 < t) (hJ : x₀ + 1 ≤ J) :
    ∃ A K : ℝ, 0 < A ∧ 1 ≤ K ∧ ∀ (M : ℕ) (s u : ℂ), |s.re| ≤ 1 / 2 - t → -x₀ ≤ u.re → u.re ≤ t / 2 →
      ‖fac M s u‖ ≤ K * (1 + ‖s‖ + M + ‖u‖) ^ A ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → (∀ j < J, ρ ≤ ‖u - (-(1 / 2 + s + (M : ℂ) / 2) - j)‖) →
        fac M s u ≠ 0 ∧ ‖(fac M s u)⁻¹‖ ≤ K * ρ ^ (-(J : ℝ)) * (1 + ‖s‖ + M + ‖u‖) ^ A := by
  let a : ℝ := 2 / t + 2 * |x₀| + 2 + J + t
  have h2t : 0 < 2 / t := by positivity
  have ha : 0 < a := by simp only [a]; positivity
  obtain ⟨C, hC, hSt⟩ := hSt a ha
  let P : ℝ := (2 * Real.pi) ^ a
  have hP : 1 ≤ P := Real.one_le_rpow (by linarith [Real.pi_gt_three]) ha.le
  refine ⟨a + J, max 1 (P * C * ((2 : ℝ) + J) ^ a * ((2 : ℝ) + J) ^ J), by positivity, le_max_left _ _, ?_⟩
  intro M s u hs hu hu'
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have hM := Nat.cast_nonneg (α := ℝ) M
  have hJ0 := Nat.cast_nonneg (α := ℝ) J
  have h0 : 0 ≤ |x₀| := abs_nonneg _
  have hx : x₀ ≤ |x₀| := le_abs_self _
  set z := 1 / 2 - u - s + (M : ℂ) / 2 with hz
  set z' := 1 / 2 + u + s + (M : ℂ) / 2 with hz'
  set d : ℝ := 2 * (u.re + s.re) + J with hd
  have zr : z.re = 1 / 2 - u.re - s.re + (M : ℝ) / 2 := by simp [hz]
  have z'r : z'.re = 1 / 2 + u.re + s.re + (M : ℝ) / 2 := by simp [hz']
  have ainv : a⁻¹ ≤ t / 2 := by
    rw [show t / 2 = (2 / t)⁻¹ by rw [inv_div]]
    exact inv_anti₀ h2t (by simp only [a]; linarith)
  have hda : |d| ≤ a := abs_le.2 ⟨by simp only [a, hd]; linarith, by simp only [a, hd]; linarith⟩
  have hd2 : |2 * (u.re + s.re)| ≤ a := abs_le.2 ⟨by simp only [a]; linarith, by simp only [a]; linarith⟩
  clear_value a
  have hP' : P = (2 * Real.pi) ^ a := rfl
  clear_value P
  have e : (starRingEnd ℂ) z + (d : ℂ) = z' + (J : ℕ) := by
    apply Complex.ext
    · (simp [hz, hz', hd, map_ofNat]; try ring)
    · (simp [hz, hz', hd, map_ofNat]; try ring)
  obtain ⟨g1, g2⟩ := hSt ((starRingEnd ℂ) z) d hda (by rw [Complex.conj_re, zr]; linarith)
    (by rw [Complex.conj_re, zr, hd]; linarith)
  rw [Complex.Gamma_conj, Complex.norm_conj, Complex.norm_conj, e] at g1 g2
  have zp : 0 < ‖Complex.Gamma z‖ := norm_pos_iff.2 (Complex.Gamma_ne_zero_of_re_pos (by rw [zr]; linarith))
  set X := 1 + ‖s‖ + M + ‖u‖ with hX
  have X1 : 1 ≤ X := by
    have := norm_nonneg s; have := norm_nonneg u
    simp only [hX]; linarith
  have hh : ‖(M : ℂ) / 2‖ ≤ M := by simp
  have hh2 : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
  have bz : 1 + ‖z‖ ≤ ((2 : ℝ) + J) * X := by
    have h1 : ‖z‖ ≤ X := by
      have := norm_add_le (1 / 2 - u - s) ((M : ℂ) / 2)
      have := norm_sub_le (1 / 2 - u) s
      have := norm_sub_le (1 / 2 : ℂ) u
      simp only [hz, hX]; linarith
    nlinarith
  have bz' : ∀ j < J, ‖z' + (j : ℂ)‖ ≤ ((2 : ℝ) + J) * X := fun j hj => by
    have h1 : ‖z'‖ ≤ X := by
      have := norm_add_le (1 / 2 + u + s) ((M : ℂ) / 2)
      have := norm_add_le (1 / 2 + u) s
      have := norm_add_le (1 / 2 : ℂ) u
      simp only [hz', hX]; linarith
    have h2 := norm_add_le z' (j : ℂ)
    have h3 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    simp only [Complex.norm_natCast] at h2
    nlinarith
  set Y := ((2 : ℝ) + J) * X with hY
  have Y1 : 1 ≤ Y := by nlinarith
  have w0 : 0 < 1 + ‖z‖ := by positivity
  have w1 : (1 + ‖z‖) ^ d ≤ Y ^ a :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (abs_le.1 hda).2).trans
      (Real.rpow_le_rpow w0.le bz ha.le)
  have w2 : ((1 + ‖z‖) ^ d)⁻¹ ≤ Y ^ a := by
    rw [← Real.rpow_neg w0.le]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (neg_le.1 (abs_le.1 hda).1)).trans
      (Real.rpow_le_rpow w0.le bz ha.le)
  have wp : 0 < (1 + ‖z‖) ^ d := Real.rpow_pos_of_pos w0 _
  have gp : 0 < ‖Complex.Gamma (z' + (J : ℕ))‖ := lt_of_lt_of_le (by positivity) g1
  have r1 : ‖Complex.Gamma z‖ * ‖Complex.Gamma (z' + (J : ℕ))‖⁻¹ ≤ C * Y ^ a := by
    rw [← div_eq_mul_inv, div_le_iff₀ gp]
    calc ‖Complex.Gamma z‖ = C * ((1 + ‖z‖) ^ d)⁻¹ * (C⁻¹ * (1 + ‖z‖) ^ d * ‖Complex.Gamma z‖) := by field_simp
      _ ≤ C * Y ^ a * _ := by gcongr
  have r2 : ‖Complex.Gamma z‖⁻¹ * ‖Complex.Gamma (z' + (J : ℕ))‖ ≤ C * Y ^ a := by
    rw [← div_eq_inv_mul, div_le_iff₀ zp]
    exact g2.trans (by gcongr)
  have nf : ‖fac M s u‖ = (2 * Real.pi) ^ (2 * (u.re + s.re)) *
      (‖Complex.Gamma z‖ * ((∏ j ∈ Finset.range J, ‖z' + (j : ℂ)‖) * ‖Complex.Gamma (z' + (J : ℕ))‖⁻¹)) := by
    rw [fac_eq, ← hz, ← hz', inv_gamma_shift z' J]
    simp only [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_inv, norm_prod]
    congr 1
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp
  have K' : P * C * Y ^ a * Y ^ (J : ℕ) ≤ max 1 (P * C * ((2 : ℝ) + J) ^ a * ((2 : ℝ) + J) ^ J) * X ^ (a + J) := by
    rw [Real.rpow_add (y := a) (z := (J : ℝ)) (by linarith), Real.rpow_natCast, hY, Real.mul_rpow (by positivity) (by linarith), mul_pow]
    refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  refine ⟨?_, fun ρ hρ hρ' hZ => ?_⟩
  · rw [nf]
    refine le_trans ?_ K'
    have b1 : (2 * Real.pi) ^ (2 * (u.re + s.re)) ≤ P := hP' ▸ (pow2pi hd2).2
    have b2 : ∏ j ∈ Finset.range J, ‖z' + (j : ℂ)‖ ≤ Y ^ (J : ℕ) := by
      refine (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j hj => bz' j (Finset.mem_range.1 hj)).trans ?_
      simp
    calc _ = (2 * Real.pi) ^ (2 * (u.re + s.re)) * (‖Complex.Gamma z‖ * ‖Complex.Gamma (z' + (J : ℕ))‖⁻¹) *
          ∏ j ∈ Finset.range J, ‖z' + (j : ℂ)‖ := by ring
      _ ≤ P * (C * Y ^ a) * Y ^ (J : ℕ) := by gcongr
      _ = _ := by ring
  · have lj : ∀ j < J, ρ ≤ ‖z' + (j : ℂ)‖ := fun j hj => by
      have := hZ j hj
      rwa [show z' + (j : ℂ) = u - (-(1 / 2 + s + (M : ℂ) / 2) - j) by rw [hz']; ring]
    have pp : ρ ^ J ≤ ∏ j ∈ Finset.range J, ‖z' + (j : ℂ)‖ := by
      simpa using Finset.prod_le_prod₀ (s := Finset.range J) (f := fun _ => ρ) (fun _ _ => hρ.le)
        fun j hj => lj j (Finset.mem_range.1 hj)
    have pp0 := (pow_pos hρ J).trans_le pp
    have ne : 0 < ‖fac M s u‖ := by rw [nf]; positivity
    refine ⟨norm_pos_iff.1 ne, ?_⟩
    rw [norm_inv, nf]
    have b1 : ((2 * Real.pi) ^ (2 * (u.re + s.re)))⁻¹ ≤ P := by
      rw [← Real.rpow_neg (by positivity), hP']
      exact (pow2pi ((abs_neg _).le.trans hd2)).2
    have b2 := inv_anti₀ (pow_pos hρ J) pp
    have Y0 : 1 ≤ Y ^ (J : ℕ) := one_le_pow₀ Y1
    have rJ : ρ ^ (-(J : ℝ)) = (ρ ^ J)⁻¹ := by rw [Real.rpow_neg hρ.le, Real.rpow_natCast]
    calc _ = ((2 * Real.pi) ^ (2 * (u.re + s.re)))⁻¹ * (‖Complex.Gamma z‖⁻¹ * ‖Complex.Gamma (z' + (J : ℕ))‖) *
          (∏ j ∈ Finset.range J, ‖z' + (j : ℂ)‖)⁻¹ := by simp only [mul_inv, inv_inv]; ring
      _ ≤ P * (C * Y ^ a) * (ρ ^ J)⁻¹ :=
        mul_le_mul (mul_le_mul b1 r2 (by positivity) (by linarith)) b2 (by positivity)
          (mul_nonneg (by linarith) (by positivity))
      _ ≤ P * (C * Y ^ a) * (ρ ^ J)⁻¹ * Y ^ (J : ℕ) := le_mul_of_one_le_right (by positivity) Y0
      _ = P * C * Y ^ a * Y ^ (J : ℕ) * ρ ^ (-(J : ℝ)) := by rw [rJ]; ring
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right K' (by positivity)).trans (le_of_eq ?_)
        ring

end ArtinGaloisProofs.EpsilonGammaBounds
