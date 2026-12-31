import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.ArchimedeanKernel.Integrals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanKernelExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

lemma binom {A : Type} [Ring A] [Algebra ℂ A] (a : A) (N : ℕ) :
    (1 - a) ^ N = ∑ j ∈ Finset.range (N + 1), ((-1 : ℂ) ^ j * N.choose j) • a ^ j := by
  have h : Commute (-a) 1 := Commute.one_right _
  rw [sub_eq_neg_add, h.add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one, neg_pow, Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast]
  rw [mul_assoc, mul_assoc, (Nat.cast_commute (N.choose j) (a ^ j)).eq]

lemma norm_flip {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] (a : B →L[ℂ] B) (N : ℕ) (φ : B) :
    ‖((1 - a) ^ N) φ‖ = ‖((a - 1) ^ N) φ‖ := by
  rw [← neg_sub a 1, neg_pow]
  rcases neg_one_pow_eq_or (B →L[ℂ] B) N with h | h <;> simp [h]

variable {ν : Measure (GL (Fin (m + 1)) (EE k))} {r : ℕ}

lemma tr_int [ν.IsMulLeftInvariant] (ρ : GL (Fin (m + 1)) (EE k) →* (Lp ℂ 1 (mu ν r) →L[ℂ] Lp ℂ 1 (mu ν r)))
    (hρ : ∀ y f, ρ y f =ᵐ[mu ν r] fun x => f (y⁻¹ * x)) (W : GL (Fin (m + 1)) (EE k) → ℂ) (y) (f : Lp ℂ 1 (mu ν r)) :
    ∫ x, W x * (ρ y f) x ∂ν = ∫ x, W (y * x) * f x ∂ν := by
  rw [← integral_mul_left_eq_self (fun x => W (y * x) * f x) y⁻¹]
  refine integral_congr_ae ?_
  filter_upwards [(ac2 ν r) (hρ y f)] with x hx
  rw [hx, mul_inv_cancel_left]

lemma fd_int (ρ : GL (Fin (m + 1)) (EE k) →* (Lp ℂ 1 (mu ν r) →L[ℂ] Lp ℂ 1 (mu ν r)))
    (hρ : ∀ y f, ρ y f =ᵐ[mu ν r] fun x => f (y⁻¹ * x)) (κ : Lp ℂ 1 (mu ν r)) (N : ℕ) (y) :
    ∫⁻ x, ‖∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * κ ((y ^ j)⁻¹ * x)‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν
      = ENNReal.ofReal ‖((ρ y - 1) ^ N) κ‖ := by
  rw [← norm_flip, binom]
  set F : Lp ℂ 1 (mu ν r) := (∑ j ∈ Finset.range (N + 1), ((-1 : ℂ) ^ j * N.choose j) • ρ y ^ j) κ with hF
  have e1 : F = ∑ j ∈ Finset.range (N + 1), ((-1 : ℂ) ^ j * N.choose j) • ρ (y ^ j) κ := by
    rw [hF, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.smul_apply, map_pow]
  have e2 : ∀ᵐ x ∂(mu ν r), F x = ∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * κ ((y ^ j)⁻¹ * x) := by
    have h1 := Lp.coeFn_fun_finsetSum (Finset.range (N + 1)) fun j => ((-1 : ℂ) ^ j * N.choose j) • ρ (y ^ j) κ
    have h2 : ∀ j ∈ Finset.range (N + 1), ∀ᵐ x ∂(mu ν r),
        (((-1 : ℂ) ^ j * N.choose j) • ρ (y ^ j) κ : Lp ℂ 1 (mu ν r)) x = (-1 : ℂ) ^ j * N.choose j * κ ((y ^ j)⁻¹ * x) := by
      intro j _
      filter_upwards [Lp.coeFn_smul ((-1 : ℂ) ^ j * N.choose j) (ρ (y ^ j) κ), hρ (y ^ j) κ] with x h3 h4
      rw [h3, Pi.smul_apply, h4, smul_eq_mul]
    rw [← e1] at h1
    filter_upwards [h1, (Finset.eventually_all _).2 h2] with x h3 h4
    rw [h3]
    exact Finset.sum_congr rfl h4
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top F), eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable F),
    lintegral_withDensity_eq_lintegral_mul ν (dens_meas r) (Lp.stronglyMeasurable F).measurable.enorm]
  refine lintegral_congr_ae ?_
  filter_upwards [(ac2 ν r) e2] with x hx
  rw [Pi.mul_apply, hx, mul_comm]

end GeneralLinearForms.Proofs₂.ArchimedeanKernelExistence
