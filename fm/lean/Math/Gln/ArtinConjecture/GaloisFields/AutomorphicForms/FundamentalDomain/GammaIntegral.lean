import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FundamentalDomain.SizeDeterminantBound
set_option autoImplicit false
open Matrix Complex ArtinGalois.Z MeasureTheory
open scoped ComplexOrder

namespace ArtinGaloisProofs.PosDefFormDomain
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem gam_pt (M : ℕ) {t c : ℝ} (ht : (M : ℝ) < t) (hc : 0 < c) : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∃ e : ℕ, ∀ x ∈ X.cone,
    ‖X.sz x ^ M * X.detProduct₂ x ^ t * Real.exp (-c * ∑ σ, ∑ i, x σ i i)‖ ≤
      K₁ * (1 + ‖x‖) ^ e * Real.exp (-(c / 2) * (1 + ‖x‖)) := by
  set k := Fintype.card X.Φ
  set n₀ := ⌈t - M⌉₊
  set b₀ : ℝ := N.factorial * 2 ^ N
  have hb₀ : 0 ≤ b₀ := by positivity
  refine ⟨((1 + k * N * N) * b₀ ^ (k + 1)) ^ M * (b₀ ^ k) ^ n₀ * Real.exp (c / 2), by positivity,
    M * (1 + N * (k + 1)) + N * k * n₀, fun x hx => ?_⟩
  have hD := ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx
  have hsz : 0 ≤ X.sz x := by unfold Setup.sz; positivity
  have hBx : Bd X x = b₀ * (1 + ‖x‖) ^ N := by simp only [Bd, b₀, mul_pow]; ring
  have hB := one_le_Bd X x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have e1 : X.detProduct₂ x ^ t = X.detProduct₂ x ^ M * X.detProduct₂ x ^ (t - M) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hD]; congr 1; ring
  have h2 : X.detProduct₂ x ^ (t - M) ≤ (Bd X x ^ k) ^ n₀ := by
    calc X.detProduct₂ x ^ (t - M) ≤ (Bd X x ^ k) ^ (t - M) :=
          Real.rpow_le_rpow hD.le (dete_le_pow X hx) (by linarith)
      _ ≤ (Bd X x ^ k) ^ (n₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hB) (Nat.le_ceil _)
      _ = _ := Real.rpow_natCast _ _
  have h3 : (X.sz x * X.detProduct₂ x) ^ M ≤ ((1 + k * N * N) * (1 + ‖x‖) * Bd X x ^ (k + 1)) ^ M :=
    pow_le_pow_left₀ (by positivity) (size_mul_dete_le X hx) M
  have h4 : Real.exp (-c * ∑ σ, ∑ i, x σ i i) ≤ Real.exp (c / 2) * Real.exp (-(c / 2) * (1 + ‖x‖)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := norm_le_tr X hx
    simp only [tr] at this
    nlinarith
  calc X.sz x ^ M * X.detProduct₂ x ^ t * Real.exp (-c * ∑ σ, ∑ i, x σ i i)
      = (X.sz x * X.detProduct₂ x) ^ M * X.detProduct₂ x ^ (t - M) * Real.exp (-c * ∑ σ, ∑ i, x σ i i) := by
        rw [e1, mul_pow]; ring
    _ ≤ ((1 + k * N * N) * (1 + ‖x‖) * Bd X x ^ (k + 1)) ^ M * (Bd X x ^ k) ^ n₀ *
          (Real.exp (c / 2) * Real.exp (-(c / 2) * (1 + ‖x‖))) := by
        gcongr
    _ = _ := by
        rw [hBx]; generalize (1 + ‖x‖) = L; generalize ((1 : ℝ) + k * N * N) = a; ring

theorem pow_exp_bd (e : ℕ) (r : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → L ^ e * Real.exp (-c * L) ≤ C * L ^ (-r) := by
  set n := ⌈(e : ℝ) + r⌉₊
  refine ⟨n.factorial / c ^ n, by positivity, fun L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  have h1 : L ^ e = L ^ ((e : ℝ) + r) * L ^ (-r) := by
    rw [← Real.rpow_add hL0, add_neg_cancel_right, Real.rpow_natCast]
  have h2 : L ^ ((e : ℝ) + r) ≤ L ^ n := by
    rw [← Real.rpow_natCast L n]; exact Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil _)
  have h3 : L ^ n ≤ n.factorial / c ^ n * Real.exp (c * L) := by
    have := Real.pow_div_factorial_le_exp (c * L) (mul_nonneg hc.le hL0.le) n
    rw [mul_pow, div_le_iff₀ (by positivity)] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have h5 : Real.exp (c * L) * Real.exp (-c * L) = 1 := by
    rw [← Real.exp_add, show c * L + -c * L = 0 by ring, Real.exp_zero]
  calc L ^ e * Real.exp (-c * L) = L ^ ((e : ℝ) + r) * Real.exp (-c * L) * L ^ (-r) := by rw [h1]; ring
    _ ≤ n.factorial / c ^ n * Real.exp (c * L) * Real.exp (-c * L) * L ^ (-r) := by
        gcongr; exact h2.trans h3
    _ = n.factorial / c ^ n * (Real.exp (c * L) * Real.exp (-c * L)) * L ^ (-r) := by ring
    _ = _ := by rw [h5, mul_one]

theorem gam_meas (M : ℕ) (t c : ℝ) :
    Measurable fun x : X.H => X.sz x ^ M * X.detProduct₂ x ^ t * Real.exp (-c * ∑ σ, ∑ i, x σ i i) := by
  have hmc : ∀ σ : X.Φ, Continuous fun x : X.H => hm (x σ) := fun σ =>
    ArtinGaloisProofs.z6quo.continuous_hermitianMatrix₂.comp (continuous_apply σ)
  have hinv : ∀ (σ : X.Φ) (i j : Fin N), Measurable fun x : X.H => (hm (x σ))⁻¹ i j := fun σ i j => by
    have e : (fun x : X.H => (hm (x σ))⁻¹ i j) = fun x => ((hm (x σ)).det)⁻¹ * (hm (x σ)).adjugate i j := by
      funext x; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [e]
    exact ((hmc σ).matrix_det.measurable.inv).mul ((hmc σ).matrix_adjugate.matrix_elem i j).measurable
  have hsz : Measurable X.sz := by
    show Measurable fun x : X.H => 1 + ‖x‖ + ∑ σ : X.Φ, ∑ i, ∑ j, ‖(hm (x σ))⁻¹ i j‖
    exact (measurable_const.add continuous_norm.measurable).add (Finset.measurable_sum _ fun σ _ =>
      Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => (hinv σ i j).norm)
  have hexp : Continuous fun x : X.H => Real.exp (-c * ∑ σ, ∑ i, x σ i i) := by fun_prop
  exact ((hsz.pow_const M).mul ((ArtinGaloisProofs.z6quo.continuous_dete₂ X).measurable.pow_const t)).mul hexp.measurable

theorem gammaIntegral_holds : GamInt := by
  intro K _ _ N X M
  refine ⟨M, fun t c ht hc => ?_⟩
  obtain ⟨K₁, hK₁, e, hb⟩ := gam_pt X M ht hc
  obtain ⟨C₂, hC₂, hC⟩ := pow_exp_bd e ((Module.finrank ℝ X.H : ℝ) + 1) (c := c / 2) (by positivity)
  have hg : Integrable (fun x : X.H => K₁ * (C₂ * (1 + ‖x‖) ^ (-((Module.finrank ℝ X.H : ℝ) + 1)))) volume :=
    ((integrable_one_add_norm (by linarith)).const_mul _).const_mul _
  refine hg.integrableOn.mono' (gam_meas X M t c).aestronglyMeasurable
    (ae_restrict_of_forall_mem (ArtinGaloisProofs.z6quo.cone_meas X) fun x hx => ?_)
  refine (hb x hx).trans ?_
  have := hC (1 + ‖x‖) (by linarith [norm_nonneg x])
  calc K₁ * (1 + ‖x‖) ^ e * Real.exp (-(c / 2) * (1 + ‖x‖)) =
        K₁ * ((1 + ‖x‖) ^ e * Real.exp (-(c / 2) * (1 + ‖x‖))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this hK₁

end ArtinGaloisProofs.PosDefFormDomain
