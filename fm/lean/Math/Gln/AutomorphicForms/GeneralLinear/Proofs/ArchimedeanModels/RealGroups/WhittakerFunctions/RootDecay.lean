import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.PeelingInduction.RowVectorFields
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InfinitesimalCharacter.WhittakerDerivative
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.WhittakerFunctions.Growth
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.IwasawaBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Estimates.SchwarzLemma

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RealWhittakerFunctions
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.JacquetWhittakerGrowth (uu unipotent_elementaryMatrix superdiagonalSum_elementaryMatrix sq_S)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem exp_single_eq_rootUnipotent {i j : Fin n} (h : i ≠ j) (c : 𝕜) (τ : ℝ) :
    (Matrix.isUnit_exp ((τ : 𝕜) • single i j c)).unit = uu i j h ((τ : 𝕜) * c) := by
  apply Units.ext
  rw [IsUnit.unit_spec, smul_single, InfinitesimalCharacterLowerRank.exp_sq0 _ (sq_S h _)]
  rfl

theorem dg_mul_uu {i j : Fin n} (h : i ≠ j) (c : 𝕜) (t : Fin n → 𝕜ˣ) :
    dg t * uu i j h c = uu i j h (c * ((t i).val * ((t j)⁻¹ : 𝕜ˣ).val)) * dg t := by
  apply Units.ext
  show diagonal (fun i => (t i : 𝕜)) * (1 + single i j c) = (1 + single i j _) * diagonal (fun i => (t i : 𝕜))
  rw [mul_add, add_mul, mul_one, one_mul]
  congr 1
  ext a b
  rw [diagonal_mul, mul_diagonal]
  simp only [single_apply]
  split_ifs with hh
  · obtain ⟨rfl, rfl⟩ := hh
    have := (t j).ne_zero
    simp only [Units.val_inv_eq_inv_val]
    field_simp
  · simp

theorem norm_le_abs_re_add_abs_im₂ (a : 𝕜) : ‖a‖ ≤ |RCLike.re a| + |RCLike.im a| := by
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
    by_cases h : (RCLike.I : 𝕜) = 0
    · rw [h]; simp
    · exact (RCLike.norm_I_of_ne_zero h).le
  calc ‖a‖ = ‖(RCLike.re a : 𝕜) + (RCLike.im a : 𝕜) * RCLike.I‖ := by rw [RCLike.re_add_im]
    _ ≤ ‖(RCLike.re a : 𝕜)‖ + ‖(RCLike.im a : 𝕜) * RCLike.I‖ := norm_add_le _ _
    _ ≤ |RCLike.re a| + |RCLike.im a| := by
      rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
      have := mul_le_mul_of_nonneg_left hI (abs_nonneg (RCLike.im a))
      linarith

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)} {𝒱 : Submodule ℂ X} {𝔑 : ℕ → X → ℝ → Prop}

theorem whittaker_rootField_diagonal (ℓ : X →ₗ[ℂ] ℂ) (hR : SmoothVectorSpace R 𝒱 𝔑) (hc : Ctv 𝔑 𝒱 ℓ) (ty : ∀ v ∈ 𝒱, ∀ y : GL (Fin n) 𝕜, Uni y → ℓ (R y v) = ek (sup 0 y) * ℓ v)
    (v : X) (hv : v ∈ 𝒱) (t : Fin n → 𝕜ˣ) (i : Fin n) (hi : i.val + 1 < n) (ε : Bool) :
    ℓ (R (dg t) (vectorDerivative R (i, ⟨i.val + 1, hi⟩, ε) v)) =
      (2 * Real.pi * I * dd 𝕜 * (RCLike.re ((if ε then (RCLike.I : 𝕜) else 1) * (rt t i).val) : ℝ)) * ℓ (R (dg t) v) := by
  rw [← ((hR.smoothAtAndDerivativeEq ℓ hc v hv).2 _ _)]
  set c : 𝕜 := if ε then (RCLike.I : 𝕜) else 1 with hcd
  set j : Fin n := ⟨i.val + 1, hi⟩ with hj
  have hlt : i < j := Fin.lt_def.2 (by simp [hj])
  have hrt : (rt t i).val = (t i).val * ((t j)⁻¹ : 𝕜ˣ).val := by simp [rt, dif_pos hi, hj]
  have e : (fun τ : ℝ => ℓ (R (dg t * (MonoidHom.id _) (Matrix.isUnit_exp ((τ : 𝕜) • single i j c)).unit) v)) =
      fun τ : ℝ => ek ((τ : 𝕜) * (c * (rt t i).val)) * ℓ (R (dg t) v) := by
    ext τ
    rw [MonoidHom.id_apply, exp_single_eq_rootUnipotent hlt.ne, dg_mul_uu, map_mul]
    show ℓ (R _ (R (dg t) v)) = _
    rw [ty _ (hR.tr v hv _) _ (unipotent_elementaryMatrix hlt _), superdiagonalSum_elementaryMatrix (by simp [hj]), hrt, mul_assoc]
  show deriv (fun τ : ℝ => ℓ (R (dg t * (MonoidHom.id _) (Matrix.isUnit_exp ((τ : 𝕜) • single i j c)).unit) v)) 0 = _
  rw [e, ((PeelingUnipotentInvariance.hasDerivAt_addChar_mul _).mul_const _).deriv]

theorem step (ℓ : X →ₗ[ℂ] ℂ) (hR : SmoothVectorSpace R 𝒱 𝔑) (hc : Ctv 𝔑 𝒱 ℓ) (ty : ∀ v ∈ 𝒱, ∀ y : GL (Fin n) 𝕜, Uni y → ℓ (R y v) = ek (sup 0 y) * ℓ v)
    (t : Fin n → 𝕜ˣ) (i : Fin n) (hi : i.val + 1 < n) (v : X) (hv : v ∈ 𝒱) :
    ‖(rt t i).val‖ * ‖ℓ (R (dg t) v)‖ ≤ ‖ℓ (R (dg t) (vectorDerivative R (i, ⟨i.val + 1, hi⟩, false) v))‖ + ‖ℓ (R (dg t) (vectorDerivative R (i, ⟨i.val + 1, hi⟩, true) v))‖ := by
  rw [whittaker_rootField_diagonal ℓ hR hc ty v hv t i hi false, whittaker_rootField_diagonal ℓ hR hc ty v hv t i hi true]
  simp only [Bool.false_eq_true, if_false, if_true, one_mul, RCLike.I_mul_re, norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_natCast, Real.norm_eq_abs, abs_neg, mul_one, Complex.norm_ofNat]
  have h1 : (1 : ℝ) ≤ dd 𝕜 := by
    have : 0 < dd 𝕜 := Module.finrank_pos
    exact_mod_cast this
  have h2 : (1 : ℝ) ≤ 2 * |Real.pi| * dd 𝕜 := by
    rw [abs_of_pos Real.pi_pos]; nlinarith [Real.pi_gt_three]
  have h3 := norm_le_abs_re_add_abs_im₂ (rt t i).val
  set w := ‖ℓ (R (dg t) v)‖ with hw
  have hw0 : 0 ≤ w := norm_nonneg _
  set x := |RCLike.re (rt t i).val|
  set y := |RCLike.im (rt t i).val|
  have hx : 0 ≤ x := abs_nonneg _
  have hy : 0 ≤ y := abs_nonneg _
  calc ‖(rt t i).val‖ * w ≤ (x + y) * w := mul_le_mul_of_nonneg_right h3 hw0
    _ ≤ (2 * |Real.pi| * dd 𝕜) * ((x + y) * w) := le_mul_of_one_le_left (by positivity) h2
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.RealWhittakerFunctions
