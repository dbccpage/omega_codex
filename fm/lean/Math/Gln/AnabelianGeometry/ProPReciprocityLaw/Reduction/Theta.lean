import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Transformation
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Analytic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Reduction
open Matrix Family Complex
open Forms.Siegel (e realTheta)
open Forms.Siegel.Theta (gaussian isPositive_of_posDef)

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem dotProduct_riemannForm_mulVec {R : Type} [CommRing R] (x y : Fin (g + g) → R) :
    x ⬝ᵥ riemannForm R g *ᵥ y =
      ∑ i, (x (Fin.castAdd g i) * y (Fin.natAdd g i) - x (Fin.natAdd g i) * y (Fin.castAdd g i)) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_add, riemannForm, reindex_apply, submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  simp [Matrix.one_apply, sub_eq_add_neg, Finset.sum_add_distrib]

theorem periods_mulVec (Ω : Matrix (Fin g) (Fin g) ℂ) (x : Fin (g + g) → ℂ) :
    periods Ω *ᵥ x = Ω *ᵥ (fun i => x (Fin.castAdd g i)) + fun i => x (Fin.natAdd g i) := by
  ext i
  simp only [mulVec, dotProduct, Fin.sum_univ_add, periods, of_apply, Fin.append_left,
    Fin.append_right, Pi.add_apply]
  simp [Pi.single_apply]

theorem theta_eq_realTheta (Ω : Matrix (Fin g) (Fin g) ℂ) (x : Fin (g + g) → ℝ) :
    theta Ω x = realTheta Ω (Sum.elim (fun i => x (Fin.natAdd g i)) fun i => -x (Fin.castAdd g i)) := by
  refine tsum_congr fun m => congrArg exp ?_
  simp only [Sum.elim_inl, Sum.elim_inr, ofReal_neg, sub_neg_eq_add, Pi.add_def, dotProduct,
    Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem continuous_theta (hΩ : IsPeriodMatrix Ω) : Continuous (theta Ω) := by
  rw [funext (theta_eq_realTheta Ω)]
  refine (Forms.Siegel.Theta.continuous_realTheta hΩ).comp (continuous_pi ?_)
  rintro (i | i)
  exacts [continuous_apply _, (continuous_apply _).neg]

theorem exists_theta_ne_zero (hΩ : IsPeriodMatrix Ω) : ∃ x, theta Ω x ≠ 0 := by
  obtain ⟨y, hy⟩ := Forms.Siegel.Theta.exists_realTheta_ne_zero (τ := Ω) hΩ
  refine ⟨Fin.append (fun i => -y (.inr i)) fun i => y (.inl i), ?_⟩
  simp only [theta_eq_realTheta, Fin.append_left, Fin.append_right, neg_neg]
  rwa [← Sum.elim_comp_inl_inr y] at hy

theorem theta_add_intCast (Ω : Matrix (Fin g) (Fin g) ℂ) (x : Fin (g + g) → ℝ) (n : Fin (g + g) → ℤ) :
    theta Ω (x + Int.cast ∘ n) = exp (Real.pi * I * (x ⬝ᵥ riemannForm ℝ g *ᵥ (Int.cast ∘ n) -
      (∑ i, n (Fin.castAdd g i) * n (Fin.natAdd g i) : ℤ) : ℝ)) * theta Ω x := by
  rw [theta_eq_realTheta, theta_eq_realTheta]
  refine .trans (congrArg _ ?_) ((Forms.Siegel.realTheta_add_int Ω _
    (Sum.elim (fun i => n (Fin.natAdd g i)) fun i => -n (Fin.castAdd g i))).trans
    (congrArg (exp · * _) ?_))
  · ext (i | i) <;> simp [add_comm]
  · simp only [dotProduct_riemannForm_mulVec, Forms.Siegel.pairing, Forms.Siegel.splitForm,
      Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    push_cast
    simp only [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

def riemannTheta (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : ℂ :=
  ∑' m : Fin g → ℤ, letI k : Fin g → ℂ := fun i => m i
    exp (Real.pi * I * (k ⬝ᵥ Ω *ᵥ k + 2 * k ⬝ᵥ z))

theorem theta_eq_exp_mul_riemannTheta (hΩ : Ω.IsSymm) (x : Fin (g + g) → ℝ) :
    theta Ω x = exp (Real.pi * I *
      (fun i => (x (Fin.castAdd g i) : ℂ)) ⬝ᵥ periods Ω *ᵥ fun i => (x i : ℂ)) *
      riemannTheta Ω (periods Ω *ᵥ fun i => (x i : ℂ)) := by
  rw [riemannTheta, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← exp_add, periods_mulVec]
  generalize (fun i => (m i : ℂ)) = k
  generalize (fun i => (x (Fin.castAdd g i) : ℂ)) = a
  have : a ⬝ᵥ Ω *ᵥ k = k ⬝ᵥ Ω *ᵥ a := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hΩ, dotProduct_comm]
  simp only [mulVec_add, dotProduct_add, add_dotProduct, smul_dotProduct, smul_eq_mul, this]
  ring_nf

theorem norm_exp_quadratic (Ω : Matrix (Fin g) (Fin g) ℂ) (x : Fin g → ℝ) :
    ‖exp (Real.pi * I * (fun i => (x i : ℂ)) ⬝ᵥ Ω *ᵥ fun i => (x i : ℂ))‖ =
      gaussian (Ω.map im) x := by
  rw [← Forms.Siegel.Theta.norm_e_quadratic, e]
  ring_nf

theorem summable_gaussian_mul_exp (hΩ : IsPeriodMatrix Ω) (R : ℝ) :
    Summable fun m : Fin g → ℤ =>
      gaussian (Ω.map im) (Int.cast ∘ m) * Real.exp (R * ∑ i, |(m i : ℝ)|) := by
  obtain ⟨c, hc, H⟩ := (isPositive_of_posDef hΩ.2).eventually_le
  obtain ⟨s, rfl⟩ : ∃ s, R = Real.pi * c * s := ⟨R / (Real.pi * c), by field_simp⟩
  refine ((Forms.Siegel.Theta.summable_exp_neg_dotProduct (c := Real.pi * c / 2)
    (by positivity)).mul_left (Real.exp (Real.pi * c / 2 * ∑ _ : Fin g, s ^ 2))).of_nonneg_of_le
    (fun m => by unfold gaussian; positivity) fun m => ?_
  have : 2 * s * ∑ i, |(m i : ℝ)| ≤ (Int.cast ∘ m) ⬝ᵥ (Int.cast ∘ m) + ∑ _ : Fin g, s ^ 2 := by
    rw [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp
    nlinarith [sq_nonneg (s - |(m i : ℝ)|), sq_abs (m i : ℝ)]
  rw [gaussian, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linear_combination Real.pi * H.self_of_nhds (Int.cast ∘ m) + Real.pi * c / 2 * this

theorem norm_intCast_dotProduct_le (m : Fin g → ℤ) (z : Fin g → ℂ) :
    ‖2 * Real.pi * I * (fun i => (m i : ℂ)) ⬝ᵥ z‖ ≤ 2 * Real.pi * (∑ i, |(m i : ℝ)|) * ‖z‖ := by
  have : ‖(fun i => (m i : ℂ)) ⬝ᵥ z‖ ≤ (∑ i, |(m i : ℝ)|) * ‖z‖ := by
    rw [Finset.sum_mul]
    exact norm_sum_le_of_le _ fun i _ => by grw [norm_mul, norm_le_pi_norm z i, norm_intCast]
  simpa [abs_of_pos, Real.pi_pos, mul_assoc]

theorem norm_riemannTheta_term_le (Ω : Matrix (Fin g) (Fin g) ℂ) (m : Fin g → ℤ) (z : Fin g → ℂ) :
    letI k : Fin g → ℂ := fun i => m i
    ‖exp (Real.pi * I * (k ⬝ᵥ Ω *ᵥ k + 2 * k ⬝ᵥ z))‖ ≤
      gaussian (Ω.map im) (Int.cast ∘ m) * Real.exp (2 * Real.pi * ‖z‖ * ∑ i, |(m i : ℝ)|) := by
  rw [mul_add, exp_add, norm_mul, ← norm_exp_quadratic]
  refine mul_le_mul_of_nonneg_left ((norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_))
    (norm_nonneg _)
  convert norm_intCast_dotProduct_le m z using 1 <;> ring_nf

theorem summable_riemannTheta (hΩ : IsPeriodMatrix Ω) (z : Fin g → ℂ) :
    Summable fun m : Fin g → ℤ => letI k : Fin g → ℂ := fun i => m i
      exp (Real.pi * I * (k ⬝ᵥ Ω *ᵥ k + 2 * k ⬝ᵥ z)) :=
  (summable_gaussian_mul_exp hΩ _).of_norm_bounded (norm_riemannTheta_term_le Ω · z)

theorem analyticAt_riemannTheta (hΩ : IsPeriodMatrix Ω) (z : Fin g → ℂ) :
    AnalyticAt ℂ (riemannTheta Ω) z := by
  let L (m : Fin g → ℤ) : (Fin g → ℂ) →L[ℂ] ℂ := (2 * Real.pi * I) • ∑ i, (m i : ℂ) • .proj i
  have hL (m w) : L m w = 2 * Real.pi * I * (fun i => (m i : ℂ)) ⬝ᵥ w := by simp [L, dotProduct]
  have hb (m) : ‖L m‖ ≤ 2 * Real.pi * ∑ i, |(m i : ℝ)| :=
    (L m).opNorm_le_bound (by positivity) fun w => hL m w ▸ norm_intCast_dotProduct_le m w
  have := Forms.Siegel.Theta.analyticAt_tsum_exp (L := L)
    (a := fun m => letI k : Fin g → ℂ := fun i => m i
      exp (Real.pi * I * (k ⬝ᵥ Ω *ᵥ k + 2 * k ⬝ᵥ z))) one_pos
    ((summable_gaussian_mul_exp hΩ (2 * Real.pi * ‖z‖ + 2 * Real.pi)).of_nonneg_of_le
      (fun _ => by positivity) fun m => by
        grw [mul_one, hb, norm_riemannTheta_term_le, add_mul, Real.exp_add, mul_assoc])
  refine (this.comp_of_eq (f := (· - z)) (by fun_prop) (sub_self z)).congr
    (.of_forall fun w => tsum_congr fun m => ?_)
  rw [← exp_add, hL, dotProduct_sub]
  ring_nf

theorem differentiable_riemannTheta (hΩ : IsPeriodMatrix Ω) : Differentiable ℂ (riemannTheta Ω) :=
  fun z => (analyticAt_riemannTheta hΩ z).differentiableAt

variable {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])

theorem norm_map_exp_ratCast (q : ℚ) : ‖ι (exp (Real.pi * I * q))‖ = 1 := by
  have : exp (Real.pi * I * q) ^ (2 * q.den) = 1 := by
    rw [← exp_nat_mul, ← exp_int_mul_two_pi_mul_I q.num, Rat.cast_def]
    push_cast
    field_simp
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (mul_ne_zero two_ne_zero q.den_nz), ← norm_pow,
    ← map_pow, this, map_one, norm_one]

theorem norm_two_eq_one (hp : p ≠ 2) : ‖(2 : ℂ_[p])‖ = 1 := by
  have := Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 hp)
  rwa [← norm_algebraMap' ℂ_[p], map_natCast] at this

def thetaNorm (Ω : Matrix (Fin g) (Fin g) ℂ) (x : Fin (g + g) → ℚ) : ℝ := ‖ι (theta Ω fun i => x i)‖

theorem thetaNorm_nonneg (Ω : Matrix (Fin g) (Fin g) ℂ) (x : Fin (g + g) → ℚ) :
    0 ≤ thetaNorm ι Ω x := norm_nonneg _

theorem thetaNorm_add_intCast (Ω : Matrix (Fin g) (Fin g) ℂ) (x : Fin (g + g) → ℚ)
    (n : Fin (g + g) → ℤ) : thetaNorm ι Ω (x + Int.cast ∘ n) = thetaNorm ι Ω x := by
  have := norm_map_exp_ratCast ι (x ⬝ᵥ riemannForm ℚ g *ᵥ (Int.cast ∘ n) -
    (∑ i, n (Fin.castAdd g i) * n (Fin.natAdd g i) : ℤ))
  rw [thetaNorm, show (fun i => ((x + Int.cast ∘ n : _ → ℚ) i : ℝ)) =
    (fun i => (x i : ℝ)) + Int.cast ∘ n by ext; simp, theta_add_intCast, map_mul, norm_mul,
    ← one_mul (thetaNorm ι Ω x), ← this]
  simp [dotProduct_riemannForm_mulVec, thetaNorm]

end MainClauses.AnabelianReciprocity.ProP.Reduction
