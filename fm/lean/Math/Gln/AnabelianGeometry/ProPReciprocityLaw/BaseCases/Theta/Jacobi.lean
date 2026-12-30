import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Steps

set_option autoImplicit false

open scoped MatrixGroups ModularForm UpperHalfPlane Real
open Complex

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Theta

def thetaTerm (a b τ : ℂ) (n : ℤ) : ℂ := cexp (π * I * (τ * (n + a) ^ 2 + 2 * (n + a) * b))

def theta (a b : ℂ) (τ : ℍ) : ℂ := ∑' n, thetaTerm a b τ n

theorem thetaTerm_eq (a b τ : ℂ) (n : ℤ) : thetaTerm a b τ n =
    cexp (π * I * (τ * a ^ 2 + 2 * a * b)) * jacobiTheta₂_term n (a * τ + b) τ := by
  rw [thetaTerm, jacobiTheta₂_term, ← exp_add]
  congr 1
  ring

theorem theta_eq (a b : ℂ) (τ : ℍ) :
    theta a b τ = cexp (π * I * (τ * a ^ 2 + 2 * a * b)) * jacobiTheta₂ (a * τ + b) τ := by
  simp only [theta, thetaTerm_eq, tsum_mul_left, jacobiTheta₂]

theorem hasSum_theta (a b : ℂ) (τ : ℍ) : HasSum (thetaTerm a b τ) (theta a b τ) := by
  rw [theta_eq, funext (thetaTerm_eq a b τ)]
  exact (hasSum_jacobiTheta₂_term _ τ.im_pos).mul_left _

theorem theta_add_left (a b : ℂ) (m : ℤ) (τ : ℍ) : theta (a + m) b τ = theta a b τ := by
  conv_rhs => rw [theta, ← (Equiv.addRight m).tsum_eq]
  refine tsum_congr fun n => congrArg cexp ?_
  simp only [Equiv.coe_addRight, Int.cast_add]
  ring

theorem theta_add_right {a : ℂ} (b : ℂ) {m k : ℤ} (h : a * m = k) (τ : ℍ) :
    theta a (b + m) τ = theta a b τ := by
  refine tsum_congr fun n => exp_eq_exp_iff_exists_int.2 ⟨n * m + k, ?_⟩
  push_cast
  rw [← h]
  ring

theorem theta_T (a b : ℂ) (τ : ℍ) : theta a b (ModularGroup.T • τ) =
    cexp (π * I * (-a * (a + 1))) * theta a (a + b + 1 / 2) τ := by
  rw [theta, theta, ← tsum_mul_left, UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
  refine tsum_congr fun n => ?_
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self n
  have hk' : (n : ℂ) * (n - 1) = k + k := by exact_mod_cast hk
  rw [thetaTerm, thetaTerm, ← exp_add]
  refine exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
  push_cast
  linear_combination π * I * hk'

theorem theta_S (a b : ℂ) (τ : ℍ) : theta a b (ModularGroup.S • τ) =
    (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * (2 * a * b)) * theta b (-a) τ := by
  have hτ := τ.ne_zero
  have hs : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by simp [hτ]
  have h1 : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / τ := by
    rw [UpperHalfPlane.modular_S_smul]
    simp [neg_div]
  have h2 : (b * τ + -a) / τ = a * (-1 / τ) + b := by field_simp; ring
  have h3 : cexp (π * I * (-1 / τ * a ^ 2 + 2 * a * b)) = cexp (π * I * (2 * a * b)) *
      cexp (π * I * (τ * b ^ 2 + 2 * b * -a)) * cexp (-π * I * (b * τ + -a) ^ 2 / τ) := by
    rw [← exp_add, ← exp_add]
    congr 1
    field_simp
    ring
  rw [theta_eq, theta_eq, jacobiTheta₂_functional_equation _ τ, h1, h2, h3]
  generalize (-I * τ) ^ (1 / 2 : ℂ) = s at hs
  field_simp

def thetaPair (K : ℕ) (p : Fin 5 → ℤ) (τ : ℍ) : ℂ :=
  cexp (π * I * (p 0 / K ^ 2)) * (theta (p 1 / K) (p 2 / K) τ * theta (p 3 / K) (p 4 / K) τ)

variable {K : ℕ}

theorem finite_range_thetaPair (hK : K ≠ 0) : (Set.range (thetaPair K)).Finite := by
  have hK' : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hK
  have hpos : (0 : ℤ) < 2 * K ^ 2 := by positivity
  have shift (a m : ℤ) : ((a + 2 * K ^ 2 * m : ℤ) : ℂ) / K = a / K + (2 * K * m : ℤ) := by
    push_cast
    field_simp
  have right (a m : ℤ) (b : ℂ) (τ : ℍ) : theta (a / K) (b + (2 * K * m : ℤ)) τ = theta (a / K) b τ :=
    theta_add_right b (k := 2 * a * m) (by push_cast; field_simp) τ
  have periodic (p m : Fin 5 → ℤ) : (thetaPair K fun i => p i + 2 * K ^ 2 * m i) = thetaPair K p := by
    funext τ
    simp only [thetaPair, shift, theta_add_left, right]
    congr 1
    exact exp_eq_exp_iff_exists_int.2 ⟨m 0, by push_cast; field_simp⟩
  refine ((Set.finite_Icc (0 : Fin 5 → ℤ) fun _ => 2 * K ^ 2).image (thetaPair K)).subset ?_
  rintro _ ⟨p, rfl⟩
  refine ⟨fun i => p i % (2 * K ^ 2), ⟨fun i => Int.emod_nonneg _ hpos.ne',
    fun i => (Int.emod_lt_of_pos _ hpos).le⟩, ?_⟩
  rw [← periodic _ fun i => p i / (2 * K ^ 2)]
  simp only [Int.emod_add_mul_ediv]

theorem thetaPair_slash_T (hK : K ≠ 0) (p : Fin 5 → ℤ) :
    thetaPair (2 * K) p ∣[(1 : ℤ)] ModularGroup.T ∈ Set.range (thetaPair (2 * K)) := by
  have hK' : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hK
  refine ⟨![p 0 - p 1 * (p 1 + 2 * K) - p 3 * (p 3 + 2 * K), p 1, p 1 + p 2 + K, p 3, p 3 + p 4 + K],
    funext fun τ => ?_⟩
  have hd : UpperHalfPlane.denom (ModularGroup.T : GL (Fin 2) ℝ) τ = 1 := by
    simp [ModularGroup.denom_apply, ModularGroup.coe_T]
  have half (a b : ℤ) : ((a + b + K : ℤ) : ℂ) / (2 * K : ℕ) =
      a / (2 * K : ℕ) + b / (2 * K : ℕ) + 1 / 2 := by
    push_cast
    field_simp
  rw [ModularForm.SL_slash_apply, hd, one_zpow, mul_one]
  simp only [thetaPair, theta_T, Matrix.cons_val, half]
  conv_rhs => rw [mul_mul_mul_comm, ← mul_assoc, ← exp_add, ← exp_add]
  congr 2
  push_cast
  field_simp
  ring

theorem thetaPair_slash_S (hK : K ≠ 0) (p : Fin 5 → ℤ) :
    thetaPair (2 * K) p ∣[(1 : ℤ)] ModularGroup.S ∈ Set.range (thetaPair (2 * K)) := by
  have hK' : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hK
  refine ⟨![p 0 + 2 * p 1 * p 2 + 2 * p 3 * p 4 - 2 * K ^ 2, p 2, -p 1, p 4, -p 3], funext fun τ => ?_⟩
  have hτ := τ.ne_zero
  have hs : (-I * τ) ^ (1 / 2 : ℂ) * (-I * τ) ^ (1 / 2 : ℂ) * (τ : ℂ)⁻¹ = cexp (-π / 2 * I) := by
    rw [← cpow_add _ _ (by simp [hτ]), add_halves, cpow_one, mul_inv_cancel_right₀ hτ,
      exp_neg_pi_div_two_mul_I]
  have reorder (e s e₁ e₂ x y t : ℂ) :
      e * (s * e₁ * x * (s * e₂ * y)) * t = e * e₁ * e₂ * (s * s * t) * (x * y) := by ring
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S, zpow_neg_one]
  simp only [thetaPair, theta_S, Matrix.cons_val, Int.cast_neg, neg_div]
  rw [reorder, hs, ← exp_add, ← exp_add, ← exp_add]
  congr 2
  push_cast
  field_simp
  ring

theorem thetaPair_slash (hK : K ≠ 0) (γ : SL(2, ℤ)) :
    Set.MapsTo (· ∣[(1 : ℤ)] γ) (Set.range (thetaPair (2 * K))) (Set.range (thetaPair (2 * K))) := by
  have hγ : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  induction hγ using Subgroup.closure_induction with
  | mem γ hγ =>
    rintro _ ⟨p, rfl⟩
    rcases hγ with rfl | rfl
    exacts [thetaPair_slash_S hK p, thetaPair_slash_T hK p]
  | one => exact fun f hf => by simpa only [SlashAction.slash_one] using hf
  | mul γ δ _ _ hγ hδ => exact fun f hf => by simpa only [SlashAction.slash_mul] using hδ (hγ hf)
  | inv γ _ hγ =>
    have cancel : Function.LeftInverse (fun f : ℍ → ℂ => f ∣[(1 : ℤ)] γ⁻¹) (· ∣[(1 : ℤ)] γ) :=
      fun f => by simp only [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    intro f hf
    obtain ⟨f, hf, rfl⟩ := (((finite_range_thetaPair (by omega)).injOn_iff_bijOn_of_mapsTo hγ).1
      cancel.injective.injOn).surjOn hf
    rwa [cancel f]

variable {R : Subring ℂ}

theorem exp_rat_mem (hR : IsCoefficientRing R) (r : ℚ) : cexp (π * I * r) ∈ R := by
  refine hR.closed _ (IsIntegral.tower_top (R := ℤ) ?_)
  convert Complex.isIntegral_exp_rat_mul_pi_mul_I r using 2
  ring

theorem two_inv_mem (hR : IsCoefficientRing R) : (2 : ℂ)⁻¹ ∈ R := by
  convert mul_mem (ofNat_mem R 3) hR.six using 1
  norm_num

theorem hasFourierSeriesOver_of_hasSum (hR : IsCoefficientRing R) {M : ℕ} (hM : M ≠ 0)
    (hMR : (M : ℂ)⁻¹ ∈ R) {ι : Type} (r : ι → ℚ) (d : ι → ℕ) {f : ℍ → ℂ}
    (h : ∀ τ : ℍ, HasSum (fun i => cexp (π * I * r i) * Function.Periodic.qParam M τ ^ d i) (f τ)) :
    HasFourierSeriesOver R f := by
  have fibre (n : ℕ) (i : d ⁻¹' {n}) : d i = n := i.2
  refine ⟨M, fun n => ∑' i : d ⁻¹' {n}, cexp (π * I * r i), hM, hMR, fun n => ?_, fun τ => ?_⟩
  · have hs := ((h UpperHalfPlane.I).summable.subtype (d ⁻¹' {n})).norm
    have unit (i : ι) : ‖cexp (π * I * r i)‖ = 1 := by simp [norm_exp]
    simp only [Function.comp, fibre, norm_mul, unit, one_mul] at hs
    have : Finite (d ⁻¹' {n}) :=
      Finite.of_summable_const (norm_pos_iff.2 (pow_ne_zero _ (exp_ne_zero _))) hs
    have := Fintype.ofFinite (d ⁻¹' {n})
    simp only [tsum_fintype]
    exact sum_mem fun i _ => exp_rat_mem hR _
  · simpa only [fibre, tsum_mul_right] using (h τ).tsum_fiberwise d

theorem hasSum_mul {ι κ : Type} {f : ι → ℂ} {h : κ → ℂ} {x y : ℂ} (hf : HasSum f x) (hh : HasSum h y) :
    HasSum (fun i : ι × κ => f i.1 * h i.2) (x * y) :=
  hf.mul hh (summable_mul_of_summable_norm hf.summable.norm hh.summable.norm)

theorem hasFourierSeriesOver_thetaPair (hR : IsCoefficientRing R) (hK : K ≠ 0) (hKR : (K : ℂ)⁻¹ ∈ R)
    (p : Fin 5 → ℤ) : HasFourierSeriesOver R (thetaPair K p) := by
  have hK' : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hK
  refine hasFourierSeriesOver_of_hasSum hR (M := 2 * K ^ 2) (by positivity)
    (by simpa using mul_mem (pow_mem hKR 2) (two_inv_mem hR))
    (fun n : ℤ × ℤ => (p 0 + 2 * (K * n.1 + p 1) * p 2 + 2 * (K * n.2 + p 3) * p 4) / K ^ 2)
    (fun n => ((K * n.1 + p 1) ^ 2 + (K * n.2 + p 3) ^ 2).toNat) fun τ => ?_
  refine ((hasSum_mul (hasSum_theta _ _ τ) (hasSum_theta _ _ τ)).mul_left _).congr_fun fun n => ?_
  rw [← zpow_natCast (Function.Periodic.qParam _ _), Int.toNat_of_nonneg (by positivity)]
  simp only [Function.Periodic.qParam, ← exp_int_mul, thetaTerm, ← exp_add]
  congr 1
  push_cast
  field_simp
  ring

theorem isFormOver_thetaPair (hR : IsCoefficientRing R) (hK : K ≠ 0) (hKR : (K : ℂ)⁻¹ ∈ R)
    (p : Fin 5 → ℤ) : IsFormOver R 1 (thetaPair (2 * K) p) where
  finite := (finite_range_thetaPair (by omega)).subset
    (Set.range_subset_iff.2 fun γ => thetaPair_slash hK γ ⟨p, rfl⟩)
  fourier γ := by
    obtain ⟨p', hp'⟩ := thetaPair_slash hK γ ⟨p, rfl⟩
    simp only at hp'
    rw [← hp']
    exact hasFourierSeriesOver_thetaPair hR (by omega) (by simpa using mul_mem hKR (two_inv_mem hR)) p'

def fractions (R : Subring ℂ) : Subring ℂ where
  carrier := {x | ∃ (K : ℕ) (m : ℤ), K ≠ 0 ∧ (K : ℂ)⁻¹ ∈ R ∧ x = m / K}
  zero_mem' := ⟨1, 0, by simp⟩
  one_mem' := ⟨1, 1, by simp⟩
  neg_mem' := fun ⟨K, m, hK, hKR, e⟩ => ⟨K, -m, hK, hKR, by simp [e, neg_div]⟩
  add_mem' := fun ⟨K, m, hK, hKR, e⟩ ⟨L, n, hL, hLR, e'⟩ => ⟨K * L, m * L + K * n, mul_ne_zero hK hL,
    by simpa using mul_mem hLR hKR, by rw [e, e']; push_cast; field_simp⟩
  mul_mem' := fun ⟨K, m, hK, hKR, e⟩ ⟨L, n, hL, hLR, e'⟩ => ⟨K * L, m * n, mul_ne_zero hK hL,
    by simpa using mul_mem hLR hKR, by rw [e, e']; push_cast; field_simp⟩

theorem exp_fraction_mem (hR : IsCoefficientRing R) {x : ℂ} (hx : x ∈ fractions R) :
    cexp (π * I * x) ∈ R := by
  obtain ⟨K, m, -, -, rfl⟩ := hx
  simpa using exp_rat_mem hR (m / K)

theorem isFormOver_theta_mul (hR : IsCoefficientRing R) {a b c d : ℂ} (ha : a ∈ fractions R)
    (hb : b ∈ fractions R) (hc : c ∈ fractions R) (hd : d ∈ fractions R) :
    IsFormOver R 1 (theta a b * theta c d) := by
  obtain ⟨A, a, hA, hAR, rfl⟩ := ha
  obtain ⟨B, b, hB, hBR, rfl⟩ := hb
  obtain ⟨C, c, hC, hCR, rfl⟩ := hc
  obtain ⟨D, d, hD, hDR, rfl⟩ := hd
  convert isFormOver_thetaPair hR (K := A * B * C * D) (by positivity)
    (by simpa using mul_mem hDR (mul_mem hCR (mul_mem hBR hAR)))
    ![0, 2 * a * B * C * D, 2 * A * b * C * D, 2 * A * B * c * D, 2 * A * B * C * d]
  funext τ
  simp only [thetaPair, Matrix.cons_val, Int.cast_zero, zero_div, mul_zero, exp_zero, one_mul,
    Pi.mul_apply]
  congr 2 <;> push_cast <;> field_simp

end MainClauses.AnabelianReciprocity.ProP.Seeds.Theta
