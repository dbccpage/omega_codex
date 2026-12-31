import Gln.ForMathlib.Modular.Functions.Basic
import Gln.ForMathlib.Modular.Hecke.Isogeny
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane ModularForm Derivative Filter Topology Real LaurentSeries
open scoped MatrixGroups Manifold

namespace Modular

variable {N μ : ℕ} {f g : ℍ → ℂ} {τ : ℍ}

noncomputable def invariantDeriv (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  E₄ τ * E₆ τ / discriminant τ * normalizedDerivOfComplex f τ

noncomputable def taylorCoeff (μ : ℕ) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  invariantDeriv^[μ] f τ / μ.factorial

theorem mdifferentiable_invariantDeriv (hf : MDiff f) : MDiff (invariantDeriv f) :=
  ((E₄.holo'.mul E₆.holo').div CuspForm.discriminant.holo' discriminant_ne_zero).mul
    (normalizedDerivOfComplex_mdifferentiable hf)

theorem invariantDeriv_comp_smul (hf : MDiff f) (γ : SL(2, ℤ)) :
    invariantDeriv (fun τ => f (γ • τ)) = fun τ => invariantDeriv f (γ • τ) := by
  ext τ
  rw [invariantDeriv, invariantDeriv, normalizedDeriv_comp_smul hf, E₄_smul, E₆_smul,
    discriminant_smul]
  field_simp

@[simp] theorem taylorCoeff_zero : taylorCoeff 0 f τ = f τ := by simp [taylorCoeff]

theorem taylorCoeff_succ :
    taylorCoeff (μ + 1) f τ = taylorCoeff μ (invariantDeriv f) τ / (μ + 1) := by
  simp [taylorCoeff, Nat.factorial_succ, div_div, mul_comm]

theorem taylorCoeff_pow_mul {t K : ℍ → ℂ} (ht : MDiff t) (hK : MDiff K) (zero : t τ = 0) :
    taylorCoeff μ (t ^ μ * K) τ = invariantDeriv t τ ^ μ * K τ := by
  induction μ generalizing K with
  | zero => simp
  | succ μ ih =>
    let K' := (μ + 1 : ℂ) • invariantDeriv t * K + t * invariantDeriv K
    have hK' : MDiff K' := (((mdifferentiable_invariantDeriv ht).const_smul _).mul hK).add
      (ht.mul (mdifferentiable_invariantDeriv hK))
    have leibniz : invariantDeriv (t ^ (μ + 1) * K) = t ^ μ * K' := by
      ext z
      simp [K', invariantDeriv, normalizedDerivOfComplex_mul _ _ (ht.pow (μ + 1)) hK,
        normalizedDerivOfComplex_pow _ _ ht]
      ring
    rw [taylorCoeff_succ, leibniz, ih hK', div_eq_iff (Nat.cast_add_one_ne_zero μ)]
    simp [K', zero]
    ring

theorem taylorCoeff_mul (hg : MDiff g) (hf : MDiff f) (le_order : μ ≤ orderAt f τ) :
    taylorCoeff μ (g * f) τ = g τ * taylorCoeff μ f τ := by
  obtain ⟨K, hK, rfl⟩ := exists_eq_sub_pow_mul hf le_order
  have holo := mdifferentiable_coe_sub τ
  rw [mul_left_comm, taylorCoeff_pow_mul holo (hg.mul hK) (sub_self _),
    taylorCoeff_pow_mul holo hK (sub_self _), Pi.mul_apply, mul_left_comm]

theorem taylorCoeff_sub_pow_mul {K : ℍ → ℂ} (hK : MDiff K) :
    taylorCoeff μ ((fun z : ℍ => (z - τ : ℂ)) ^ μ * K) τ =
      (E₄ τ * E₆ τ / discriminant τ * (2 * π * Complex.I)⁻¹) ^ μ * K τ := by
  have deriv_eq : deriv ((fun z : ℍ => (z - τ : ℂ)) ∘ ofComplex) τ = 1 := by
    simpa [Function.comp_def] using (eventuallyEq_coe_comp_ofComplex τ.im_pos).deriv_eq
  rw [taylorCoeff_pow_mul (mdifferentiable_coe_sub τ) hK (sub_self _), invariantDeriv,
    normalizedDerivOfComplex, deriv_eq, mul_one]

theorem taylorCoeff_eq_zero_iff (hf : MDiff f) (nonCM : HasNoComplexMultiplication τ)
    (le_order : μ ≤ orderAt f τ) : taylorCoeff μ f τ = 0 ↔ orderAt f τ ≠ μ := by
  obtain ⟨K, hK, rfl⟩ := exists_eq_sub_pow_mul hf le_order
  have holo := mdifferentiable_coe_sub τ
  simp [taylorCoeff_sub_pow_mul hK, orderAt_mul (holo.pow μ) hK, orderAt_pow holo, orderAt_coe_sub,
    orderAt_eq_zero_iff hK, discriminant_ne_zero, mul_ne_zero_iff.1 nonCM.E₄_mul_E₆_ne_zero]

theorem norm_taylorCoeff_le (hf : MDiff f) (le_order : μ ≤ orderAt f τ) (hτ : 3 / 4 ≤ τ.im)
    {a : ℕ} {B : ℝ} (size : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z * discriminant z ^ a‖ ≤ B) :
    ‖taylorCoeff μ f τ‖ ≤ exp (log⁺ ‖jInvariant τ‖ + 58) ^ (μ + a) * B := by
  obtain ⟨K, hK, rfl⟩ := exists_eq_sub_pow_mul hf le_order
  let Φ := K * discriminant ^ a
  have near {z : ℂ} (hz : z ∈ Metric.closedBall (τ : ℂ) (1 / 4)) : |z.im - τ.im| ≤ 1 / 4 :=
    (Complex.abs_im_le_norm (z - τ)).trans (mem_closedBall_iff_norm.1 hz)
  have holo : DiffContOnCl ℂ (Φ ∘ ofComplex) (Metric.ball τ (1 / 4)) :=
    (UpperHalfPlane.mdifferentiable_iff.1 (hK.mul (mdifferentiable_discriminant.pow a)))
      |>.diffContOnCl_ball fun z hz => by grind [near hz]
  have on_circle (z : ℂ) (hz : z ∈ Metric.sphere (τ : ℂ) (1 / 4)) :
      ‖Φ (ofComplex z)‖ ≤ 4 ^ μ * B := by
    have lower := (abs_le.1 (near (Metric.sphere_subset_closedBall hz))).1
    lift z to ℍ using by linarith
    grw [← size z (by linarith [coe_im z])]
    simp [Φ, mem_sphere_iff_norm.1 hz, mul_assoc]
  have Φ_le : ‖Φ τ‖ ≤ 4 ^ μ * B := by
    simpa using
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 0 (by norm_num) holo on_circle
  replace hτ : 1 / 2 ≤ τ.im := by linarith
  have B_nonneg := (norm_nonneg _).trans (size τ hτ)
  calc _ = (‖E₄ τ‖ * ‖E₆ τ‖ / (2 * π)) ^ μ * ‖Φ τ‖ * ‖discriminant τ‖⁻¹ ^ (μ + a) := by
        simp [taylorCoeff_sub_pow_mul hK, Φ, abs_of_pos pi_pos, pow_add, mul_pow, div_pow]
        field [norm_ne_zero_iff.2 (discriminant_ne_zero τ)]
    _ ≤ (exp 3 ^ 3 * exp 3 ^ 4 / (2 * 2)) ^ μ * (4 ^ μ * B) *
          exp (log⁺ ‖jInvariant τ‖ + 37) ^ (μ + a) := by
        grw [norm_E₄_le hτ, norm_E₆_le hτ, ← two_le_pi, Φ_le, inv_norm_discriminant_le hτ]
    _ = exp 21 ^ μ * exp (log⁺ ‖jInvariant τ‖ + 37) ^ (μ + a) * B := by
        norm_num [← exp_nat_mul _ 3, ← exp_nat_mul _ 4, ← exp_add, div_pow]; field_simp
    _ ≤ _ := by
        grw [pow_le_pow_right₀ (one_le_exp (by norm_num)) (μ.le_add_right a), ← mul_pow, ← exp_add]
        exact le_of_eq (by ring_nf)

variable [NeZero N] {S : Subring ℂ} {O : ValuationSubring ℂ} {a : ℕ} {σ : ℂ ≃+* ℂ}
  {f f' : SL(2, ZMod N) → QSeriesFunction N}

noncomputable def QSeriesFunction.invariantDeriv (F : QSeriesFunction N) : QSeriesFunction N :=
  levelOneMonomial N 1 1 (-1) * (N⁻¹ : ℂ) • F.deriv

@[simp] theorem QSeriesFunction.coe_invariantDeriv (F : QSeriesFunction N) :
    F.invariantDeriv = Modular.invariantDeriv F := by
  simp [funext_iff, invariantDeriv, deriv, Modular.invariantDeriv, div_eq_mul_inv, NeZero.ne]

theorem invariantDeriv_mem_weightZeroForms (hf : f ∈ weightZeroForms N SL(2, ZMod N)) :
    (fun g => (f g).invariantDeriv) ∈ weightZeroForms N SL(2, ZMod N) :=
  mem_weightZeroForms.2 fun γ g τ => by
    simpa only [QSeriesFunction.coe_invariantDeriv, ← smul_eq_mul, mem_weightZeroForms.1 hf] using
      congrFun (invariantDeriv_comp_smul (f (γ * g)).mdifferentiable γ).symm τ

theorem smul_invariantDeriv_mem_coeffSubring {F : QSeriesFunction N} {c t : ℂ}
    (hF : (c • F).series ∈ coeffSubring S) (ht : t / N ∈ S) :
    ((t * c) • F.invariantDeriv).series ∈ coeffSubring S := by
  rw [QSeriesFunction.invariantDeriv, ← mul_smul_comm, map_mul]
  refine mul_mem (levelOneMonomial_mem_coeffSubring S) fun n => ?_
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm c] using
    S.mul_mem ht (S.mul_mem (intCast_mem S n) (hF n))

theorem invariantDeriv_mem_modularFunctions (hg : g ∈ modularFunctions N O) (hN : (1 / N : ℂ) ∈ O) :
    invariantDeriv g ∈ modularFunctions N O := by
  have commutes := invariantDeriv_comp_smul (mdifferentiable_of_mem_modularFunctions hg)
  refine ⟨fun γ hγ => by rw [← commutes, hg.1 γ hγ], fun γ => ?_⟩
  obtain ⟨F, mem, F_eq⟩ := hg.2 γ
  refine ⟨F.invariantDeriv, ?_, by rw [F.coe_invariantDeriv, F_eq, commutes]⟩
  simpa using smul_invariantDeriv_mem_coeffSubring (S := O.toSubring) (c := 1) (by simpa) hN

theorem pow_mul_iterate_invariantDeriv_mem {c s : ℂ}
    (hf : f ∈ weightZeroForms N SL(2, ZMod N))
    (mem : ∀ g, (c • f g).series ∈ coeffSubring O.toSubring)
    (pole_le : ∀ g, PoleOrderLE (a * N) (f g).series) (hs : s ∈ O) (hsj : s * jInvariant τ ∈ O)
    (hsN : s / N ∈ O) : s ^ (a + 2 * μ) * (c * invariantDeriv^[μ] (f 1) τ) ∈ O := by
  induction μ generalizing f a c with
  | zero =>
    simpa using pow_mul_apply_mem_valuationSubring (Subalgebra.smul_mem _ hf c) mem
      (fun g => by simpa using (pole_le g).smul c) hs hsj 1
  | succ μ ih =>
    have pole (g) : PoleOrderLE (N + a * N) (f g).invariantDeriv.series := by
      rw [QSeriesFunction.invariantDeriv, map_mul, QSeriesFunction.series_smul]
      exact .mul (startsWith_levelOneMonomial N 1 1 (-1)).poleOrderLE
        fun m hm ↦ by simp [pole_le g m hm]
    have next : s ^ (a + 1 + 2 * μ) * (s * c * invariantDeriv^[μ] (f 1).invariantDeriv τ) ∈ O :=
      ih (f := fun g => (f g).invariantDeriv) (invariantDeriv_mem_weightZeroForms hf)
        (fun g => smul_invariantDeriv_mem_coeffSubring (mem g) hsN)
        fun g => (pole g).mono (by grind)
    convert next using 1
    simp only [Function.iterate_succ_apply, QSeriesFunction.coe_invariantDeriv]
    ring

theorem exists_map_taylorCoeff_eq_of_isConjugate (hf : f ∈ weightZeroForms N SL(2, ZMod N))
    (conj : ∀ g, (f g).IsConjugate σ (f' g)) {τ' : ℍ} (hj : σ (jInvariant τ) = jInvariant τ') :
    ∃ g, ∀ μ, σ (taylorCoeff μ (f 1) τ) = taylorCoeff μ (f' g) τ' := by
  refine (exists_sheet_map_apply_eq_of_isConjugate (N := N) hj 1).imp fun g hg μ => ?_
  induction μ generalizing f f' with
  | zero => simpa using hg f hf f' conj
  | succ μ ih =>
    have deriv_conj (g) : (f g).invariantDeriv.IsConjugate σ (f' g).invariantDeriv := by
      refine .mul (mapRingHom_eq_self_of_mem_coeffSubring_bot
        (levelOneMonomial_mem_coeffSubring ⊥) _) ?_
      ext n
      simpa [NeZero.ne] using .inl congr(($(conj g)).coeff n)
    have deriv_eq : σ (taylorCoeff μ (invariantDeriv (f 1)) τ) =
        taylorCoeff μ (invariantDeriv (f' g)) τ' := by
      simpa using ih (invariantDeriv_mem_weightZeroForms hf) deriv_conj
    simp [taylorCoeff_succ, deriv_eq]

end Modular
