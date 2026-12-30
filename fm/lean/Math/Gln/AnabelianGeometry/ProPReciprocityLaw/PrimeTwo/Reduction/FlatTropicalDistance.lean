import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.ThetaDomination

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Tropical
open Matrix Family Reduction.Rosati Reduction.Fock Real
open Reduction (IsFlat IsDivisible)

variable {K : Type} [NormedField K] (ι : ℂ →+* K) {g g' g'' k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
  {Ω' : Matrix (Fin g') (Fin g') ℂ} {Ω'' : Matrix (Fin g'') (Fin g'') ℂ}

variable (Ω) in
def peak : Fin (g + g) → ℚ := (6⁻¹ : ℚ) • (Int.cast ∘
  Classical.epsilon fun n : Fin (g + g) → ℤ => thetaAbs ι Ω ((6⁻¹ : ℚ) • (Int.cast ∘ n)) = thetaSup ι Ω)

variable (Ω) in
def distSq (x : Fin (g + g) → ℚ) : ℝ := tropicalTheta ι Ω (x + (3 : ℚ) • peak ι Ω)

variable (Ω) in
theorem exists_smul_peak_eq : ∃ n : Fin (g + g) → ℤ, (3 : ℚ) • peak ι Ω = (2⁻¹ : ℚ) • (Int.cast ∘ n) :=
  ⟨_, (smul_smul ..).trans (congrArg (· • _) (by norm_num))⟩

variable [IsUltrametricDist K] (h₃ : ‖(3 : K)‖ = 1) (hΩ : IsPeriodMatrix Ω)
include h₃ hΩ

theorem thetaAbs_peak : thetaAbs ι Ω (peak ι Ω) = thetaSup ι Ω :=
  Classical.epsilon_spec (exists_thetaAbs_eq_thetaSup ι h₃ hΩ)

theorem isTriadic_distSq : IsTriadic (distSq ι Ω) := by
  obtain ⟨n, hn⟩ := exists_smul_peak_eq ι Ω
  have := (isTriadic_tropicalTheta ι h₃ hΩ).translate n
  rwa [← hn] at this

theorem tropicalTheta_add_peak (hk : k ≠ 0) (x : Fin (g + g) → ℚ) :
    tropicalTheta ι Ω (x + (3 : ℚ) ^ k • peak ι Ω) = distSq ι Ω x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
  obtain ⟨n, hn⟩ := exists_smul_peak_eq ι Ω
  obtain ⟨l, hl⟩ : Odd ((3 : ℤ) ^ k) := Odd.pow (by decide)
  rw [distSq, pow_succ, mul_smul, hn, show (3 : ℚ) ^ k = 2 * l + 1 from mod_cast hl]
  exact (isTriadic_tropicalTheta ι h₃ hΩ).periodic.eq (l • n) fun i => by simp; ring

theorem thetaAbs_add_peak_le (hk : k ≠ 0) (z : Fin (g + g) → ℚ) :
    thetaAbs ι Ω (z + peak ι Ω) ≤ thetaSup ι Ω * exp (-distSq ι Ω ((3 : ℚ) ^ k • z) / 9 ^ k) := by
  simpa only [smul_add, tropicalTheta_add_peak ι h₃ hΩ hk] using thetaAbs_le_exp ι h₃ hΩ hk (z + peak ι Ω)

theorem distSq_zero : distSq ι Ω 0 = 0 := by
  refine le_antisymm ?_ ((isTriadic_distSq ι h₃ hΩ).nonneg 0)
  simpa [thetaAbs_peak ι h₃ hΩ, (thetaSup_pos ι h₃ hΩ).ne', distSq] using
    div_pow_le_exp ι h₃ hΩ one_ne_zero (peak ι Ω)

omit [IsUltrametricDist K] h₃ in
theorem isThetaAbs_cube (a w : Fin (g + g) → ℚ) : IsThetaAbs ι Ω (3 ^ 2) ((3 : ℚ) • w) fun x u =>
    (weylAbs ι Ω x (u + a) * weylAbs ι Ω x (u + -a) * weylAbs ι Ω x (u + w)) ^ 3 :=
  have h := (isThetaAbs_weylAbs ι hΩ).translate
  ((((h a).mul (h (-a))).mul (h w)).pow 3).of_eq rfl (by simp)

theorem tropicalTheta_parallelogram (x y : Fin (g + g) → ℚ) :
    tropicalTheta ι Ω (x + y) + tropicalTheta ι Ω (x - y) ≤ 2 * (distSq ι Ω x + tropicalTheta ι Ω y) := by
  have hc := thetaSup_pos ι h₃ hΩ
  obtain ⟨m, hm⟩ := (isPeriodic_thetaAbs ι Ω).exists_eq_divisionMax (3 ^ 2) y
  obtain ⟨n, hn⟩ := (isThetaAbs_cube ι hΩ ((((3 ^ 2 : ℕ) : ℚ)⁻¹) • (y + Int.cast ∘ m))
    (peak ι Ω)).exists_mul_exp_le (k := 1) h₃ hΩ one_ne_zero 0 x
  simp only [weylAbs_zero, zero_add, thetaAbs_neg, hm, thetaAbs_peak ι h₃ hΩ] at hn
  have le := @IsPeriodic.le_divisionMax_of_mul_eq _ _ (isPeriodic_thetaAbs ι Ω) (3 ^ 2) _
  have nn := thetaAbs_nonneg ι (Ω := Ω)
  replace hn := hn.trans (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (nn _) (nn _)) (nn _))
    (mul_le_mul (mul_le_mul (le (y := x + y) (n + m) fun i => by simp; ring)
      (le (y := x - y) (n - m) fun i => by simp; ring) (nn _) (divisionMax_nonneg nn _))
      (le (y := x + (3 : ℚ) ^ 2 • peak ι Ω) n fun i => by simp; ring) (nn _)
      (mul_nonneg (divisionMax_nonneg nn _) (divisionMax_nonneg nn _))) 3)
  simp only [divisionMax_three_pow ι h₃ hΩ two_ne_zero, tropicalTheta_add_peak ι h₃ hΩ two_ne_zero] at hn
  rw [← exp_log hc, ← distSq] at hn
  simp only [← exp_add, ← exp_nat_mul, exp_le_exp, Nat.cast_ofNat] at hn
  linarith

theorem distSq_parallelogram (x y : Fin (g + g) → ℚ) :
    distSq ι Ω (x + y) + distSq ι Ω (x - y) ≤ 2 * (distSq ι Ω x + distSq ι Ω y) := by
  refine le_of_eq_of_le ?_ (tropicalTheta_parallelogram ι h₃ hΩ x (y + (3 : ℚ) • peak ι Ω))
  obtain ⟨n, hn⟩ := exists_smul_peak_eq ι Ω
  rw [distSq, distSq, add_assoc x, hn]
  exact congrArg _ ((isTriadic_tropicalTheta ι h₃ hΩ).periodic.eq n fun i => by simp; ring)

theorem exists_distSq_le (hΩ' : IsPeriodMatrix Ω') (hΩ'' : IsPeriodMatrix Ω'') {α β}
    (hα : IsRationalHom Ω Ω' α) (hβ : IsRationalHom Ω Ω'' β) (l : ℕ)
    (hB : αᵀ * riemannForm ℚ g' * α + l • (βᵀ * riemannForm ℚ g'' * β) = riemannForm ℚ g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∃ n : Fin (g + g) → ℤ, distSq ι Ω' (α *ᵥ (x + Int.cast ∘ n)) ≤ C * distSq ι Ω x := by
  have level := ((hasLevel_weylTheta hΩ' (peak ι Ω')).pullback hα).mul
    (((hasLevel_weylTheta hΩ'' (peak ι Ω'')).pullback hβ).pow l)
  rw [hB] at level
  obtain ⟨i, hi, k, hk, E, hE, H⟩ := level.exists_mul_exp_le ι h₃ hΩ
  refine ⟨9 ^ k / E, by positivity, fun x => (H 0 (peak ι Ω) x).imp fun n hn => ?_⟩
  simp only [Pi.mul_apply, Pi.pow_apply, map_mul, map_pow, norm_mul, norm_pow, norm_pullback_weylTheta,
    mulVec_zero, zero_add, thetaAbs_peak ι h₃, hΩ, hΩ', hΩ'', tropicalTheta_add_peak ι h₃ hΩ hi] at hn
  have hc := thetaSup_pos ι h₃ hΩ
  have hc' := thetaSup_pos ι h₃ hΩ'
  replace hn := hn.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg (thetaAbs_nonneg ..) (pow_nonneg (thetaAbs_nonneg ..) _))
    (mul_le_mul (thetaAbs_add_peak_le ι h₃ hΩ' hk _)
      (pow_le_pow_left₀ (thetaAbs_nonneg ..) (thetaAbs_le_thetaSup ι h₃ hΩ'' _) l)
      (pow_nonneg (thetaAbs_nonneg ..) _) (by positivity)) E) (by positivity))
  rw [mulVec_smul, smul_inv_smul₀ (by positivity), ← exp_log hc, ← exp_log hc',
    ← exp_log (thetaSup_pos ι h₃ hΩ'')] at hn
  simp only [← exp_add, ← exp_nat_mul, exp_le_exp] at hn
  rw [← inv_div, le_inv_mul_iff₀ (by positivity)]
  linear_combination hn

theorem isDivisible_distSq (N : ℕ) (hN : N ≠ 0) : IsDivisible (distSq ι Ω) N := by
  have hα : IsRationalHom Ω Ω ((N⁻¹ : ℚ) • 1) := IsRationalHom.one.smul _
  obtain ⟨C, -, H⟩ := exists_distSq_le ι h₃ hΩ hΩ hΩ hα hα (N * N - 1) <| by
    rw [← succ_nsmul', Nat.sub_one_add_one (by positivity), ← Nat.cast_smul_eq_nsmul ℚ]
    simp [mul_smul, hN]
  exact ⟨C, by simpa only [smul_mulVec, one_mulVec] using H⟩

theorem isFlat_distSq : IsFlat (distSq ι Ω) :=
  (isTriadic_distSq ι h₃ hΩ).isFlat (distSq_parallelogram ι h₃ hΩ) (distSq_zero ι h₃ hΩ)
    (isDivisible_distSq ι h₃ hΩ 2 two_ne_zero)

end MainClauses.AnabelianReciprocity.ProP.Two.Tropical
