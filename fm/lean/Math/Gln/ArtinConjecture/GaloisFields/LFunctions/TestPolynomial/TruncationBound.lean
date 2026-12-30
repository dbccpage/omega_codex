import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomial.Majorant
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open Filter MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s12
open ArtinGalois.AW ArtinGalois.AW.Places

section cutb2
variable {B : Places} {G : Type}

theorem pow_bound (l : B.P → G → ℂ) (g : G) : ∀ (k : ℕ) (μ : B.P →₀ ℕ),
    ‖MvPowerSeries.coeff μ ((lin l - (1 / 2 : ℂ) • quad : MvPowerSeries B.P (G → ℂ)) ^ k) g‖ ≤
      MvPowerSeries.coeff μ ((LinearQuadraticMajorant l g) ^ k)
  | 0, μ => by
    rw [pow_zero, pow_zero, MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
    split_ifs <;> simp
  | k + 1, μ => by
    rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, Finset.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (pow_bound l g k q.1) le_rfl (norm_nonneg _) ((norm_nonneg _).trans (pow_bound l g k q.1))

theorem quadraticExpSeries_bound (l : B.P → G → ℂ) (g : G) (μ : B.P →₀ ℕ) :
    ‖MvPowerSeries.coeff μ (QuadraticExpSeries l) g‖ ≤ ∑ k ∈ Finset.range (μ.sum (fun _ k => k) + 1),
      ((k.factorial : ℝ))⁻¹ * MvPowerSeries.coeff μ ((LinearQuadraticMajorant l g) ^ k) := by
  show ‖(∑ k ∈ Finset.range (μ.sum (fun _ k => k) + 1), ((k.factorial : ℂ)⁻¹) •
    MvPowerSeries.coeff μ ((lin l - (1 / 2 : ℂ) • quad : MvPowerSeries B.P (G → ℂ)) ^ k)) g‖ ≤ _
  rw [Finset.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (pow_bound l g k μ) (by positivity)

theorem eta_norm (ν : ℝ) : ‖((η₀ ν : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  unfold η₀
  exact ⟨by linarith [Real.smoothTransition.nonneg (1 - ν)], Real.smoothTransition.le_one _⟩

theorem cut_bound (hq : ∀ p : B.P, 1 ≤ nm p) (l : B.P → G → ℂ) (g : G) (Bx : ℝ) (hB0 : 0 ≤ Bx)
    (hB : ∀ p, ‖l p g‖ ≤ Bx) (w : B.P → ℝ) (hw : ∀ p, 0 ≤ w p) (hs : Summable w) (a : B.P → ℂ)
    (ha : ∀ p, ‖a p‖ ≤ w p) (Y : ℝ) (hY : 0 < Y) (F : Finset (B.P →₀ ℕ))
    (hFd : ∀ μ ∈ F, ∀ ν ≤ μ, ν ∈ F) (hF : ∀ μ : B.P →₀ ℕ, (len μ : ℝ) < 3 * Y → μ ∈ F) :
    ‖cut (QuadraticExpSeries l) a Y g‖ ≤ Real.exp ((Bx + 1) * (1 + ∑' p, w p) ^ 2) := by
  rw [cut_eq hq _ a Y hY F hF, Finset.sum_apply]
  set Kb := F.sup fun μ : B.P →₀ ℕ => μ.sum (fun _ k => k) + 1 with hKb
  set c : ℕ → ℝ := fun k => ((k.factorial : ℝ))⁻¹ with hc
  have hmono : ∀ μ, ‖mono a μ‖ ≤ mw w μ := fun μ => by
    unfold mono mw Finsupp.prod
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p _ => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ha p) _
  have h1 : ∀ μ ∈ F, ‖(((η₀ (Real.log (len μ / Y)) : ℂ) * mono a μ) • MvPowerSeries.coeff μ (QuadraticExpSeries l)) g‖ ≤
      mw w μ * ∑ k ∈ Finset.range Kb, c k * MvPowerSeries.coeff μ ((LinearQuadraticMajorant l g) ^ k) := by
    intro μ hμ
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul]
    have e1 := eta_norm (Real.log (len μ / Y))
    have e2 := hmono μ
    have e3 : ‖MvPowerSeries.coeff μ (QuadraticExpSeries l) g‖ ≤ ∑ k ∈ Finset.range Kb, c k * MvPowerSeries.coeff μ ((LinearQuadraticMajorant l g) ^ k) :=
      (quadraticExpSeries_bound l g μ).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.2 (Finset.le_sup (f := fun μ : B.P →₀ ℕ => μ.sum (fun _ k => k) + 1) hμ))
        fun k _ _ => mul_nonneg (by positivity) (coeffNonneg_pow (Lr_nn l g) k μ))
    calc ‖((η₀ (Real.log (len μ / Y)) : ℝ) : ℂ)‖ * ‖mono a μ‖ * ‖MvPowerSeries.coeff μ (QuadraticExpSeries l) g‖
        ≤ 1 * mw w μ * ∑ k ∈ Finset.range Kb, c k * MvPowerSeries.coeff μ ((LinearQuadraticMajorant l g) ^ k) := by
          gcongr
          · exact mul_nonneg zero_le_one (mw_nonneg_of_nonneg w hw μ)
      _ = _ := by ring
  have hSL : WeightedCoefficientSum F w (LinearQuadraticMajorant l g) ≤ (Bx + 1) * (1 + ∑' p, w p) ^ 2 := by
    have s1 : WeightedCoefficientSum F w (LinearQuadraticMajorant l g) ≤ (Bx + 1) * WeightedCoefficientSum F w ((OnePlusVariablesSeries : MvPowerSeries B.P ℝ) * OnePlusVariablesSeries) := by
      unfold WeightedCoefficientSum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun μ _ => ?_
      have := mul_le_mul_of_nonneg_left (Lr_le l g Bx hB0 hB μ) (mw_nonneg_of_nonneg w hw μ)
      linarith
    have s2 := weightedCoefficientSum_mul_le F hFd w hw (NN_Es (B := B)) NN_Es
    have s3 := weightedSum_Es_le F w hw hs
    have s4 : 0 ≤ WeightedCoefficientSum F w (OnePlusVariablesSeries : MvPowerSeries B.P ℝ) := weightedSum_nonneg F w hw NN_Es
    calc WeightedCoefficientSum F w (LinearQuadraticMajorant l g) ≤ (Bx + 1) * WeightedCoefficientSum F w ((OnePlusVariablesSeries : MvPowerSeries B.P ℝ) * OnePlusVariablesSeries) := s1
      _ ≤ (Bx + 1) * (WeightedCoefficientSum F w OnePlusVariablesSeries * WeightedCoefficientSum F w OnePlusVariablesSeries) := by gcongr
      _ ≤ (Bx + 1) * (1 + ∑' p, w p) ^ 2 := by rw [← pow_two]; gcongr
  have hS0 : 0 ≤ WeightedCoefficientSum F w (LinearQuadraticMajorant l g) := weightedSum_nonneg F w hw (Lr_nn l g)
  calc ‖∑ μ ∈ F, (((η₀ (Real.log (len μ / Y)) : ℂ) * mono a μ) • MvPowerSeries.coeff μ (QuadraticExpSeries l)) g‖
      ≤ ∑ μ ∈ F, mw w μ * ∑ k ∈ Finset.range Kb, c k * MvPowerSeries.coeff μ ((LinearQuadraticMajorant l g) ^ k) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum h1)
    _ = ∑ k ∈ Finset.range Kb, c k * WeightedCoefficientSum F w ((LinearQuadraticMajorant l g) ^ k) := by
        unfold WeightedCoefficientSum
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun μ _ => by ring
    _ ≤ ∑ k ∈ Finset.range Kb, WeightedCoefficientSum F w (LinearQuadraticMajorant l g) ^ k / k.factorial := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [hc, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (weightedSum_pow_le F hFd w hw (Lr_nn l g) k) (by positivity)
    _ ≤ Real.exp (WeightedCoefficientSum F w (LinearQuadraticMajorant l g)) := Real.sum_le_exp_of_nonneg hS0 _
    _ ≤ _ := Real.exp_le_exp.2 hSL

end cutb2
end ArtinGaloisProofs.a12_s12
