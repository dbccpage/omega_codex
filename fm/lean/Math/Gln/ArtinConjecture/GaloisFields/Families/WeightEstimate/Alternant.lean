import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.EvenTraceMean
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate

theorem sum_scale_det {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (c : Fin n → R) :
    (∑ j, c j) * M.det = ∑ i, (M.updateRow i (fun j => c j * M i j)).det := by
  simp only [Matrix.det_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have key : ∀ i, ∏ j, (M.updateRow i (fun j => c j * M i j)) (σ j) j = c (σ.symm i) * ∏ j, M (σ j) j := by
    intro i
    have e : ∀ j, (M.updateRow i (fun j => c j * M i j)) (σ j) j = (if j = σ.symm i then c j else 1) * M (σ j) j := by
      intro j
      by_cases h : σ j = i
      · have hj : j = σ.symm i := by rw [← h, Equiv.symm_apply_apply]
        rw [Matrix.updateRow_apply, if_pos h, if_pos hj, h]
      · have hj : j ≠ σ.symm i := fun e => h (by rw [e, Equiv.apply_symm_apply])
        rw [Matrix.updateRow_apply, if_neg h, if_neg hj, one_mul]
    rw [Finset.prod_congr rfl fun j _ => e j, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ (σ.symm i),
      if_pos (Finset.mem_univ _)]
  simp only [key]
  have hsum : ∑ i, c (σ.symm i) = ∑ j, c j := Equiv.sum_comp σ.symm c
  rw [← Finset.smul_sum, ← Finset.sum_mul, hsum]
  simp only [Units.smul_def, zsmul_eq_mul]
  ring


def SymplecticAlternant₃ {n : ℕ} (k : Fin n → ℤ) (x : Fin n → ℂ) : ℂ := (Matrix.of fun i j => x j ^ k i - x j ^ (-k i)).det

theorem altC_zero_eq_alternant {n : ℕ} (x : Fin n → ℂ) : ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorSp 0 x = SymplecticAlternant₃ (fun i => (n : ℤ) - i.val) x := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorSp SymplecticAlternant₃
  simp

theorem updateRow_zpow_sub_zpow_neg_eq_of {n : ℕ} (k : Fin n → ℤ) (x : Fin n → ℂ) (i : Fin n) (a : ℤ) :
    (Matrix.of fun i j => x j ^ k i - x j ^ (-k i)).updateRow i (fun j => x j ^ a - x j ^ (-a)) =
      Matrix.of fun i' j => x j ^ (Function.update k i a i') - x j ^ (-(Function.update k i a i')) := by
  ext i' j
  rw [Matrix.updateRow_apply]
  by_cases h : i' = i
  · subst h; simp
  · rw [if_neg h]; simp [Function.update_of_ne h]

theorem scale_row {n : ℕ} (k : Fin n → ℤ) (x : Fin n → ℂ) (hx : ∀ j, x j ≠ 0) (m : ℕ) :
    (∑ j, (x j ^ m + (x j)⁻¹ ^ m)) * SymplecticAlternant₃ k x =
      ∑ i, (SymplecticAlternant₃ (Function.update k i (k i + m)) x + SymplecticAlternant₃ (Function.update k i (k i - m)) x) := by
  unfold SymplecticAlternant₃
  rw [sum_scale_det]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (fun j => (x j ^ m + (x j)⁻¹ ^ m) * (Matrix.of fun i j => x j ^ k i - x j ^ (-k i)) i j) =
      (fun j => x j ^ (k i + m) - x j ^ (-(k i + m))) + (fun j => x j ^ (k i - m) - x j ^ (-(k i - m))) := by
    funext j
    simp only [Matrix.of_apply, Pi.add_apply]
    have h0 := hx j
    rw [show (x j ^ m : ℂ) = x j ^ (m : ℤ) from (zpow_natCast _ _).symm,
      show ((x j)⁻¹ ^ m : ℂ) = x j ^ (-(m : ℤ)) by rw [_root_.zpow_neg, zpow_natCast, inv_pow]]
    rw [add_mul, mul_sub, mul_sub, ← zpow_add₀ h0, ← zpow_add₀ h0, ← zpow_add₀ h0, ← zpow_add₀ h0]
    ring_nf
  rw [e, Matrix.det_updateRow_add, updateRow_zpow_sub_zpow_neg_eq_of, updateRow_zpow_sub_zpow_neg_eq_of]

theorem neg_row {n : ℕ} (k : Fin n → ℤ) (x : Fin n → ℂ) (i : Fin n) :
    SymplecticAlternant₃ (Function.update k i (-k i)) x = -SymplecticAlternant₃ k x := by
  unfold SymplecticAlternant₃
  rw [← updateRow_zpow_sub_zpow_neg_eq_of]
  have e : (fun j => x j ^ (-k i) - x j ^ (-(-k i))) = (-1 : ℂ) • fun j => (Matrix.of fun i j => x j ^ k i - x j ^ (-k i)) i j := by
    funext j; simp
  rw [e, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  ring


theorem integral_Ioc_exp_two_pi_I_zpow (a : ℤ) :
    ∫ t in Set.Ioc (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * t) ^ a = if a = 0 then 1 else 0 := by
  have e : ∀ t : ℝ, Complex.exp (2 * Real.pi * Complex.I * t) ^ a = Complex.exp ((2 * Real.pi * Complex.I * a) * t) := by
    intro t
    rw [← Complex.exp_int_mul]; congr 1; ring
  simp only [e]
  by_cases ha : a = 0
  · subst ha; simp
  · rw [if_neg ha, ← intervalIntegral.integral_of_le zero_le_one]
    have hc : (2 * Real.pi * Complex.I * a : ℂ) ≠ 0 := by
      have := Real.pi_pos
      simp [ha, Real.pi_ne_zero, Complex.I_ne_zero]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * a * ((1 : ℝ) : ℂ)) = 1 := by
      rw [show (2 * Real.pi * Complex.I * a * ((1 : ℝ) : ℂ)) = (a : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I a
    rw [h1]; simp

theorem torusMean_mono {n : ℕ} (e : Fin n → ℤ) :
    ArtinGalois.AutomorphicAnalyticInputs.torusMean (fun x : Fin n → ℂ => ∏ j, x j ^ e j) = if e = 0 then 1 else 0 := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.torusMean
  rw [volume_pi, Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod (f := fun j (t : ℝ) => Complex.exp (2 * Real.pi * Complex.I * t) ^ e j)]
  simp only [integral_Ioc_exp_two_pi_I_zpow]
  rw [Finset.prod_boole]
  simp [funext_iff]


def tpt {n : ℕ} (θ : Fin n → ℝ) : Fin n → ℂ := fun i => Complex.exp (2 * Real.pi * Complex.I * θ i)

theorem norm_torusPoint_apply {n : ℕ} (θ : Fin n → ℝ) (j : Fin n) : ‖tpt θ j‖ = 1 := by
  unfold tpt
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (θ j : ℂ)) = ((2 * Real.pi * θ j : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem box_vol (n : ℕ) : volume (Set.univ.pi fun _ : Fin n => Set.Ioc (0 : ℝ) 1) = 1 := by
  rw [volume_pi, Measure.pi_pi]; simp

theorem mono_int {n : ℕ} (e : Fin n → ℤ) :
    IntegrableOn (fun θ : Fin n → ℝ => ∏ j, tpt θ j ^ e j) (Set.univ.pi fun _ : Fin n => Set.Ioc (0 : ℝ) 1) := by
  refine Measure.integrableOn_of_bounded (M := 1) (by rw [box_vol]; exact ENNReal.one_ne_top) ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    refine continuous_finsetProd _ fun j _ => ?_
    have hc : Continuous fun θ : Fin n → ℝ => tpt θ j :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j)))
    exact hc.zpow₀ _ fun θ => Or.inl (by rw [← norm_ne_zero_iff, norm_torusPoint_apply]; exact one_ne_zero)
  · refine ae_of_all _ fun θ => ?_
    rw [norm_prod]
    simp [norm_zpow, norm_torusPoint_apply]

theorem torusMean_eq {n : ℕ} (F : (Fin n → ℂ) → ℂ) :
    ArtinGalois.AutomorphicAnalyticInputs.torusMean F = ∫ θ in Set.univ.pi (fun _ : Fin n => Set.Ioc (0 : ℝ) 1), F (tpt θ) := rfl

theorem torusMean_congr {n : ℕ} (F G : (Fin n → ℂ) → ℂ) (h : ∀ x : Fin n → ℂ, (∀ j, ‖x j‖ = 1) → F x = G x) :
    ArtinGalois.AutomorphicAnalyticInputs.torusMean F = ArtinGalois.AutomorphicAnalyticInputs.torusMean G := by
  rw [torusMean_eq, torusMean_eq]
  congr 1
  funext θ
  exact h _ (norm_torusPoint_apply θ)

theorem torusMean_sum_monomial {n : ℕ} {ι : Type} (S : Finset ι) (c : ι → ℂ) (e : ι → Fin n → ℤ) :
    ArtinGalois.AutomorphicAnalyticInputs.torusMean (fun x => ∑ a ∈ S, c a * ∏ j, x j ^ e a j) = ∑ a ∈ S, c a * (if e a = 0 then 1 else 0) := by
  rw [torusMean_eq, integral_finsetSum _ fun a _ => (mono_int (e a)).const_mul (c a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, ← torusMean_mono (e a), torusMean_eq]

theorem integrableOn_sum_monomial_tpt {n : ℕ} {ι : Type} (S : Finset ι) (c : ι → ℂ) (e : ι → Fin n → ℤ) :
    IntegrableOn (fun θ : Fin n → ℝ => ∑ a ∈ S, c a * ∏ j, tpt θ j ^ e a j) (Set.univ.pi fun _ : Fin n => Set.Ioc (0 : ℝ) 1) :=
  integrable_finsetSum _ fun a _ => (mono_int (e a)).const_mul (c a)


def boolSign (b : Bool) : ℤ := if b then 1 else -1

def SignedPermutedExponent {n : ℕ} (k : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool) : Fin n → ℤ := fun j => boolSign (s j) * k (σ j)

def signedPermutationSign {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool) : ℂ := ((σ.sign : ℤ) : ℂ) * ∏ j, ((boolSign (s j) : ℤ) : ℂ)

theorem alternant_eq_sum_perm_sum_prod {n : ℕ} (k : Fin n → ℤ) (x : Fin n → ℂ) :
    SymplecticAlternant₃ k x = ∑ σ : Equiv.Perm (Fin n), ∑ s : Fin n → Bool, signedPermutationSign σ s * ∏ j, x j ^ SignedPermutedExponent k σ s j := by
  unfold SymplecticAlternant₃
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have e1 : ∀ j, (Matrix.of fun i j => x j ^ k i - x j ^ (-k i)) (σ j) j =
      ∑ b : Bool, ((boolSign b : ℤ) : ℂ) * x j ^ (boolSign b * k (σ j)) := fun j => by
    simp [boolSign, Fintype.sum_bool]; ring
  rw [Finset.prod_congr rfl fun j _ => e1 j, Finset.prod_univ_sum]
  rw [Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun s => ?_
  unfold signedPermutationSign SignedPermutedExponent
  rw [Finset.prod_mul_distrib]
  ring

theorem conj_mono {n : ℕ} (x : Fin n → ℂ) (hx : ∀ j, ‖x j‖ = 1) (e : Fin n → ℤ) :
    conj (∏ j, x j ^ e j) = ∏ j, x j ^ (-e j) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hc : conj (x j) = (x j)⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hx j]; simp
  rw [map_zpow₀, hc, _root_.zpow_neg, _root_.inv_zpow]

theorem alternant_mul_conj_eq_sum {n : ℕ} (k ρ : Fin n → ℤ) (x : Fin n → ℂ) (hx : ∀ j, ‖x j‖ = 1) :
    SymplecticAlternant₃ k x * conj (SymplecticAlternant₃ ρ x) = ∑ a : (Equiv.Perm (Fin n) × (Fin n → Bool)) × (Equiv.Perm (Fin n) × (Fin n → Bool)),
      (signedPermutationSign a.2.1 a.2.2 * conj (signedPermutationSign a.1.1 a.1.2)) * ∏ j, x j ^ (SignedPermutedExponent k a.2.1 a.2.2 j - SignedPermutedExponent ρ a.1.1 a.1.2 j) := by
  have hx0 : ∀ j, x j ≠ 0 := fun j h => by have := hx j; rw [h, norm_zero] at this; exact zero_ne_one this
  rw [alternant_eq_sum_perm_sum_prod k x, alternant_eq_sum_perm_sum_prod ρ x]
  simp only [map_sum, map_mul, conj_mono x hx]
  simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun t _ => ?_
  have : ∏ j, x j ^ (SignedPermutedExponent k τ t j - SignedPermutedExponent ρ σ s j) = (∏ j, x j ^ SignedPermutedExponent k τ t j) * ∏ j, x j ^ (-SignedPermutedExponent ρ σ s j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_add₀ (hx0 j), sub_eq_add_neg]
  rw [this]; ring

end ArtinGaloisProofs.TraceWeightEstimate
