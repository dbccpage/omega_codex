import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylIntegralMean.UnitaryTorusIntegral
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Topology Matrix Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MatchedMeanOne
open ArtinGalois.AutomorphicAnalyticInputs

def symplecticTorusUnits {n : ℕ} (θ : Fin n → ℝ) : Fin n → ℂˣ := fun i => Units.mk0 (ep θ i) (torusExp_ne_zero θ i)

theorem symplecticEigenvalues_zU {n : ℕ} (θ : Fin n → ℝ) (a : Fin n ⊕ Fin n) :
    UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) a = Sum.elim (fun i => ep θ i) (fun i => (ep θ i)⁻¹) a := by
  rcases a with i | i
  · rfl
  · show (((Units.mk0 (ep θ i) (torusExp_ne_zero θ i))⁻¹ : ℂˣ) : ℂ) = (ep θ i)⁻¹
    rw [Units.val_inv_eq_inv_val, Units.val_mk0]

theorem norm_symplecticEigenvalues {n : ℕ} (θ : Fin n → ℝ) (a : Fin n ⊕ Fin n) : ‖UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) a‖ = 1 := by
  rcases a with i | i
  · rw [symplecticEigenvalues_zU, Sum.elim_inl]; exact norm_torusExp θ i
  · rw [symplecticEigenvalues_zU, Sum.elim_inr, norm_inv, norm_torusExp, inv_one]

theorem cont_symplecticEigenvalues (n : ℕ) : Continuous fun θ : Fin n → ℝ => UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) := by
  refine continuous_pi fun a => ?_
  rcases a with i | i
  · simp only [symplecticEigenvalues_zU, Sum.elim_inl]; exact (continuous_apply i).comp continuous_torusExp
  · simp only [symplecticEigenvalues_zU, Sum.elim_inr]; exact ((continuous_apply i).comp continuous_torusExp).inv₀ fun θ => torusExp_ne_zero θ i

theorem cont_hc {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℤ) : Continuous fun t : ι → ℂ => SymplecticTransfer.hc t k := by
  unfold SymplecticTransfer.hc
  split_ifs
  · exact MvPolynomial.continuous_eval _
  · exact continuous_const

theorem cont_symplecticCharacter {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Fin n → ℤ) :
    Continuous fun t : ι → ℂ => UnitaryLift.symplecticCharacter μ t := by
  unfold UnitaryLift.symplecticCharacter
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  simp only [of_apply]
  split_ifs
  · exact cont_hc _
  · exact (cont_hc _).add (cont_hc _)

theorem norm_alternantC_zero_le {n : ℕ} (θ : Fin n → ℝ) : ‖weylNumeratorSp (0 : Fin n → ℤ) (ep θ)‖ ≤ n.factorial * 2 ^ n := by
  have := WhittakerFunctionals.det_rows (A := Matrix.of fun i j : Fin n =>
      ep θ j ^ ((0 : Fin n → ℤ) i + n - i.val) - ep θ j ^ (-((0 : Fin n → ℤ) i + n - i.val)))
    (B := fun _ => 2) fun i j => by
      simp only [of_apply]
      refine (norm_sub_le _ _).trans ?_
      simp [norm_zpow, norm_torusExp]; norm_num
  unfold weylNumeratorSp
  simpa using this

theorem continuous_alternantC_zero (n : ℕ) : Continuous fun θ : Fin n → ℝ => weylNumeratorSp (0 : Fin n → ℤ) (ep θ) := by
  unfold weylNumeratorSp
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  have hc : ∀ k : ℤ, Continuous fun θ : Fin n → ℝ => ep θ j ^ k := fun k =>
    Continuous.zpow₀ ((continuous_apply j).comp continuous_torusExp) _ fun θ => Or.inl (torusExp_ne_zero θ j)
  exact (hc _).sub (hc _)

theorem zD_symplecticCharacter_eq {n : ℕ} : ((zD n).1 : Fin n → ℤ) = 0 := rfl

theorem torusSp (n : ℕ) (y : Fin n → ℂ) (hy : ∀ i, ‖y i‖ < 1) :
    ∫ θ, (∏ i, ∏ j ∈ Ioi i, (1 - y i * y j)) / (∏ a, ∏ i, (1 - UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) a * y i)) *
      (((‖weylNumeratorSp (0 : Fin n → ℤ) (ep θ)‖ ^ 2 : ℝ)) : ℂ) ∂nu n = (((2 ^ n * n.factorial : ℕ)) : ℂ) := by
  set r := ‖y‖ with hr
  have hyr : ∀ i, ‖y i‖ ≤ r := fun i => norm_le_pi_norm y i
  have hr1 : r < 1 := (pi_norm_lt_iff one_pos).2 hy
  have r0 : 0 ≤ r := norm_nonneg y
  set r' := (r + 1) / 2 with hr'
  have h2 : r < r' := by rw [hr']; linarith
  have h3 : r' < 1 := by rw [hr']; linarith
  have p' : 0 < r' := r0.trans_lt h2
  obtain ⟨ρ, hρ1, hρN⟩ := exists_rho 1 h3
  rw [pow_one] at hρN
  obtain ⟨C₀, C₀0, hC₀⟩ := schur_bd_y n r0 h2 h3.le
  obtain ⟨C₁, C₁0, hC₁⟩ := symplecticCharacter_bd n hρ1
  set K : ℝ := C₁ * C₀ * ((n.factorial : ℝ) * 2 ^ n) ^ 2 with hK
  set w : (Fin n → ℝ) → ℂ := fun θ => (((‖weylNumeratorSp (0 : Fin n → ℤ) (ep θ)‖ ^ 2 : ℝ)) : ℂ) with hw
  have hwc : Continuous w := continuous_ofReal.comp ((continuous_norm.comp (continuous_alternantC_zero n)).pow 2)
  have hwb : ∀ θ, ‖w θ‖ ≤ ((n.factorial : ℝ) * 2 ^ n) ^ 2 := by
    intro θ
    simp only [hw, norm_real, Real.norm_eq_abs, abs_pow, abs_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_alternantC_zero_le θ) 2
  set F : UnitaryLift.Dom n → (Fin n → ℝ) → ℂ := fun μ θ =>
    UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ)) * SymplecticTransfer.schur μ.1 y * w θ with hF
  set bd : UnitaryLift.Dom n → ℝ := fun μ => K * ∏ i, (ρ * r') ^ μ.1 i with hbd
  have hFb : ∀ μ θ, ‖F μ θ‖ ≤ bd μ := by
    intro μ θ
    simp only [hF, hbd, norm_mul]
    have a1 := hC₁ μ _ fun a => (norm_symplecticEigenvalues θ a).le
    have a2 := hC₀ μ y hyr
    have a4 := hwb θ
    calc _ ≤ (C₁ * ∏ i, ρ ^ μ.1 i) * (C₀ * ∏ i, r' ^ μ.1 i) * ((n.factorial : ℝ) * 2 ^ n) ^ 2 := by gcongr
      _ = _ := by simp only [hK, mul_zpow, Finset.prod_mul_distrib]; ring
  have hbd_s : Summable bd :=
    (summable_dom n (mul_nonneg (one_pos.trans hρ1).le p'.le) hρN).mul_left K
  have hlim : ∀ θ, HasSum (fun μ => F μ θ) ((∏ i, ∏ j ∈ Ioi i, (1 - y i * y j)) /
      (∏ a, ∏ i, (1 - UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) a * y i)) * w θ) := by
    intro θ
    have := UnitaryLift.symplecticCauchyIdentity_holds n (symplecticTorusUnits θ) y fun a i => by rw [norm_mul, norm_symplecticEigenvalues θ a, one_mul]; exact hy i
    exact this.mul_right (w θ)
  have hmeas : ∀ μ, AEStronglyMeasurable (F μ) (nu n) := by
    intro μ
    exact ((((cont_symplecticCharacter μ.1).comp (cont_symplecticEigenvalues n)).mul continuous_const).mul hwc).aestronglyMeasurable
  have hsum := hasSum_integral_of_dominated_convergence (μ := nu n) (fun μ _ => bd μ) hmeas
    (fun μ => Eventually.of_forall (hFb μ)) (Eventually.of_forall fun _ => hbd_s)
    (integrable_const _) (Eventually.of_forall hlim)
  have hval : ∀ μ, ∫ θ, F μ θ ∂nu n = if μ = zD n then (((2 ^ n * n.factorial : ℕ)) : ℂ) else 0 := by
    intro μ
    have e : ∀ θ, F μ θ = SymplecticTransfer.schur μ.1 y * (UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ)) * w θ) := fun θ => by
      simp only [hF]; ring
    have ho : ∫ θ, UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ)) * w θ ∂nu n =
        if μ.1 = 0 then (((2 ^ n * n.factorial : ℕ)) : ℂ) else 0 := integral_symplecticCharacter_mul_weight μ
    simp only [e, integral_const_mul, ho, dominantWeight_eq_zero_iff]
    split_ifs with h
    · subst h
      have hz : ∀ v : Fin n → ℂ, SymplecticTransfer.schur (0 : Fin n → ℤ) v = 1 := fun v => WhittakerFunctionals.schur_zero v
      simp [zD, hz]
    · simp
  simp only [hval] at hsum
  exact hsum.unique (hasSum_ite_eq _ _)

end ArtinGaloisProofs.MatchedMeanOne
