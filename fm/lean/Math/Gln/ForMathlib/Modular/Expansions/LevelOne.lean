import Gln.ForMathlib.Modular.Expansions.Holomorphic
import Gln.ForMathlib.Compatibility02.LemmasPart03
import Gln.ForMathlib.Compatibility02.LevelOne
later_mathlib

open UpperHalfPlane ModularForm Derivative Real LaurentSeries
open Function.Periodic (qParam)
open GeneralLemmas.LevelOne
open scoped PowerSeries MatrixGroups ArithmeticFunction.sigma

namespace Modular

theorem normalizedDeriv_jInvariant (τ : ℍ) :
    normalizedDerivOfComplex jInvariant τ = -(E₄ τ ^ 2 * E₆ τ / discriminant τ) := by
  have j_mul : jInvariant * discriminant = ⇑E₄ ^ 3 := by
    ext z
    rw [Pi.mul_apply, Pi.pow_apply, jInvariant, div_mul_cancel₀ _ (discriminant_ne_zero z)]
  have leibniz : D jInvariant * discriminant + jInvariant * D discriminant =
      (3 : ℕ) * ⇑E₄ ^ 2 * D E₄ := by
    rw [← normalizedDerivOfComplex_mul _ _ mdifferentiable_jInvariant
      mdifferentiable_discriminant, j_mul,
      normalizedDerivOfComplex_pow _ _ (ModularFormClass.holo E₄)]
  rw [normalizedDerivOfComplex_discriminant, GeneralLemmas.LevelOne.normalizedDerivOfComplex_E₄, mul_left_comm jInvariant,
    j_mul] at leibniz
  have at_τ := congrFun leibniz τ
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, Pi.sub_apply,
    Pi.natCast_apply, smul_eq_mul] at at_τ
  rw [← neg_div, eq_div_iff (discriminant_ne_zero τ)]
  linear_combination at_τ

theorem hasQExpansion_modularForm {k : ℤ} (F : ModularForm 𝒮ℒ k) :
    HasQExpansion 1 F (qExpansion 1 F) :=
  hasQExpansion_ofPowerSeries_iff.2 fun τ => by
    simpa using ModularForm.hasSum_qExpansion F one_pos one_mem_strictPeriods_SL τ

theorem qExpansion_E₄_coeff (n : ℕ) :
    (qExpansion 1 E₄).coeff n = if n = 0 then 1 else 240 * (σ 3 n : ℂ) := by
  norm_num [E₄, EisensteinSeries.E_qExpansion_coeff _ (show Even 4 by decide),
    show bernoulli 4 = -1 / 30 by decide +kernel]

theorem qExpansion_E₆_coeff (n : ℕ) :
    (qExpansion 1 E₆).coeff n = if n = 0 then 1 else -504 * (σ 5 n : ℂ) := by
  norm_num [E₆, EisensteinSeries.E_qExpansion_coeff _ (show Even 6 by decide),
    show bernoulli 6 = 1 / 42 by decide +kernel]

theorem hasQExpansion_eulerFunction : HasQExpansion 1 (fun τ => GeneralLemmas.LevelOne.eulerFunction (qParam 1 τ))
    (HahnSeries.ofPowerSeries ℤ ℂ (.pentagonalSeries ℂ)) :=
  hasQExpansion_ofPowerSeries_iff.2 fun τ => by
    simpa using GeneralLemmas.LevelOne.hasSum_eulerFunction_pentagonalSeries (norm_qParam_lt_one 1 τ)

theorem discriminant_eq_mul_eulerFunction (τ : ℍ) :
    discriminant τ = qParam 1 τ * GeneralLemmas.LevelOne.eulerFunction (qParam 1 τ) ^ 24 := by
  simpa [discriminant_eq_q_prod, eta_q, Function.Periodic.qParam_ne_zero] using
    ((GeneralLemmas.LevelOne.hasProd_eulerFunction (norm_qParam_lt_one 1 τ)).pow 24).tprod_eq

noncomputable def discriminantSeries : ℂ⟦X⟧ := .X * .pentagonalSeries ℂ ^ 24

theorem hasQExpansion_discriminant : HasQExpansion 1 discriminant discriminantSeries := by
  convert (hasQExpansion_single 1 1).mul (hasQExpansion_eulerFunction.pow 24) using 1
  · ext τ
    simp [discriminant_eq_mul_eulerFunction]
  · simp [discriminantSeries]

theorem coeff_zero_pentagonalSeries : (PowerSeries.pentagonalSeries ℂ).coeff 0 = 1 := by
  simpa [pentagonal] using PowerSeries.coeff_pentagonalSeries_pentagonal ℂ 0

theorem startsWith_discriminant : StartsWith (discriminantSeries : ℂ⸨X⸩) 1 1 := by
  rw [discriminantSeries]
  generalize 24 = k
  simpa [↓coeff_zero_pentagonalSeries] using
    (startsWith_single 1 1).mul ((startsWith_ofPowerSeries (.pentagonalSeries ℂ)).pow k)

variable (N : ℕ) [NeZero N] (a b : ℕ) (n : ℤ)

theorem hasQExpansion_monomial : HasQExpansion N (⇑E₄ ^ a * ⇑E₆ ^ b * discriminant ^ n)
    (substXPow N (qExpansion 1 E₄ ^ a * qExpansion 1 E₆ ^ b * discriminantSeries ^ n)) := by
  have product :=
    (((hasQExpansion_modularForm E₄).pow a).mul ((hasQExpansion_modularForm E₆).pow b)).mul
    (hasQExpansion_discriminant.zpow discriminant_ne_zero n)
  simpa only [mul_one] using (hasQExpansion_substXPow_iff (n := N)).2 product

noncomputable def levelOneMonomial : QSeriesFunction N :=
  (hasQExpansion_monomial N a b n).toQSeriesFunction

@[simp] theorem levelOneMonomial_apply (τ : ℍ) :
    levelOneMonomial N a b n τ = E₄ τ ^ a * E₆ τ ^ b * discriminant τ ^ n := (rfl)

theorem startsWith_levelOneMonomial : StartsWith (levelOneMonomial N a b n).series (N * n) 1 := by
  have numerator := ((startsWith_ofPowerSeries (qExpansion 1 E₄)).pow a).mul
    ((startsWith_ofPowerSeries (qExpansion 1 E₆)).pow b)
  rw [qExpansion_E₄_coeff, qExpansion_E₆_coeff] at numerator
  simpa [levelOneMonomial] using (numerator.mul (startsWith_discriminant.zpow n)).substXPow N

variable {N a b n} in
theorem levelOneMonomial_mem_coeffSubring (S : Subring ℂ) :
    (levelOneMonomial N a b n).series ∈ coeffSubring S := by
  have h₄ : ↑(qExpansion 1 E₄) ∈ coeffSubring S :=
    ofPowerSeries_mem_coeffSubring fun n => by simp [qExpansion_E₄_coeff, ite_mem, mul_mem]
  have h₆ : ↑(qExpansion 1 E₆) ∈ coeffSubring S :=
    ofPowerSeries_mem_coeffSubring fun n => by simp [qExpansion_E₆_coeff, ite_mem, mul_mem]
  have euler : HahnSeries.ofPowerSeries ℤ ℂ (.pentagonalSeries ℂ) ∈ coeffSubring S :=
    ofPowerSeries_mem_coeffSubring fun n => by
      simp only [PowerSeries.pentagonalSeries, PowerSeries.coeff_mk]
      split_ifs <;> simp [pow_mem]
  have hΔ : ↑discriminantSeries ∈ coeffSubring S := by
    rw [discriminantSeries, map_mul, map_pow, HahnSeries.ofPowerSeries_X]
    generalize 24 = k
    exact mul_mem (single_mem_coeffSubring 1 S.one_mem) (pow_mem euler k)
  exact substXPow_mem_coeffSubring N (mul_mem (mul_mem (pow_mem h₄ a) (pow_mem h₆ b))
    (Subring.zpow_mem_of_inv_mem hΔ (startsWith_discriminant.inv_mem_coeffSubring hΔ) n))

variable {τ : ℍ}

theorem twenty_le_exp_three : 20 ≤ exp 3 :=
  calc (20 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
    _ ≤ exp 1 ^ 3 := by grw [exp_one_gt_d9]
    _ = exp 3 := by simp

theorem norm_qParam_le (hτ : 1 / 2 ≤ τ.im) : ‖qParam 1 τ‖ ≤ 1 / 20 := by
  grw [Function.Periodic.norm_qParam_le_of_one_half_le_im hτ, ← pi_gt_three, exp_neg,
    ← twenty_le_exp_three, one_div]

theorem HasQExpansion.norm_sub_one_le {f : ℍ → ℂ} {P : ℂ⟦X⟧} {C : ℝ}
    (hf : HasQExpansion 1 f (HahnSeries.ofPowerSeries ℤ ℂ P)) (zero : P.coeff 0 = 1)
    (growth : ∀ n : ℕ, ‖P.coeff (n + 1)‖ ≤ C * 3 ^ n) (hτ : 1 / 2 ≤ τ.im) :
    ‖f τ - 1‖ ≤ 2 * C * ‖qParam 1 τ‖ := by
  have hq := norm_qParam_le hτ
  set q := qParam 1 τ
  have C_nonneg : 0 ≤ C := by simpa using (norm_nonneg _).trans (growth 0)
  have tail : HasSum (fun n : ℕ => P.coeff (n + 1) * q ^ (n + 1)) (f τ - 1) := by
    simpa [zero, -PowerSeries.coeff_zero_eq_constantCoeff] using
      (hasSum_nat_add_iff' 1).2 (hasQExpansion_ofPowerSeries_iff.1 hf τ)
  have geometric := hasSum_geometric_two.mul_left (C * ‖q‖)
  refine (tail.norm_le_of_bounded geometric fun n : ℕ => ?_).trans_eq (by ring)
  grw [norm_mul, norm_pow, growth, ← show 3 * ‖q‖ ≤ 1 / 2 by linarith]
  exact le_of_eq (by ring)

theorem norm_eisenstein_sub_one_le {w : ℤ} {F : ModularForm 𝒮ℒ w} {c : ℂ} {k : ℕ}
    (coeff_eq : ∀ n : ℕ, (qExpansion 1 F).coeff n = if n = 0 then 1 else c * (σ k n : ℂ))
    (hτ : 1 / 2 ≤ τ.im) :
    ‖F τ - 1‖ ≤ 2 * (3 * ‖c‖ * (k + 1).factorial) * ‖qParam 1 τ‖ := by
  refine (hasQExpansion_modularForm F).norm_sub_one_le (coeff_eq 0) (fun n : ℕ => ?_) hτ
  have sigma_le (n : ℕ) : (σ k n : ℝ) ≤ (k + 1).factorial * 3 ^ n := by
    grw [ArithmeticFunction.sigma_le_pow_succ, ← div_le_iff₀' (by positivity), Nat.cast_pow,
      pow_div_factorial_le_exp _ n.cast_nonneg, ← exp_one_pow, exp_one_lt_three]
  grw [coeff_eq, if_neg n.succ_ne_zero, norm_mul, Complex.norm_natCast, sigma_le]
  exact le_of_eq (by ring)

theorem norm_E₄_le (hτ : 1 / 2 ≤ τ.im) : ‖E₄ τ‖ ≤ exp 3 ^ 3 := by
  grw [norm_le_norm_sub_add (E₄ τ) 1, norm_eisenstein_sub_one_le qExpansion_E₄_coeff hτ,
    norm_qParam_le hτ, ← twenty_le_exp_three]
  norm_num [Nat.factorial]

theorem norm_E₆_le (hτ : 1 / 2 ≤ τ.im) : ‖E₆ τ‖ ≤ exp 3 ^ 4 := by
  grw [norm_le_norm_sub_add (E₆ τ) 1, norm_eisenstein_sub_one_le qExpansion_E₆_coeff hτ,
    norm_qParam_le hτ, ← twenty_le_exp_three]
  norm_num [Nat.factorial]

theorem norm_discriminant_mem (hτ : 1 / 2 ≤ τ.im) :
    ‖discriminant τ‖ ∈ Set.Icc (‖qParam 1 τ‖ / 20) 1 := by
  have close : ‖GeneralLemmas.LevelOne.eulerFunction (qParam 1 τ) - 1‖ ≤ 1 / 10 := by
    grw [hasQExpansion_eulerFunction.norm_sub_one_le
      (C := 1) coeff_zero_pentagonalSeries (fun n => ?_) hτ,
      norm_qParam_le hτ]
    · norm_num
    · simp only [PowerSeries.pentagonalSeries, PowerSeries.coeff_mk]
      split_ifs <;> simp [one_le_pow₀]
  obtain ⟨lower, upper⟩ : ‖GeneralLemmas.LevelOne.eulerFunction (qParam 1 τ)‖ ∈ Set.Icc (9 / 10) (11 / 10) := by
    grind [abs_norm_sub_norm_le (GeneralLemmas.LevelOne.eulerFunction (qParam 1 τ)) 1, norm_one]
  rw [discriminant_eq_mul_eulerFunction, norm_mul, norm_pow]
  constructor
  · grw [← lower, div_eq_mul_inv]
    gcongr
    norm_num
  · grw [upper, norm_qParam_le hτ]
    norm_num

end Modular
