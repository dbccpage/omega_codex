import Gln.GaussianModel.ArthurParameters.BaseChange.Convolution
import Gln.GaussianModel.ArthurParameters.BaseChange.PeakPolynomial
import Gln.GaussianModel.ArthurParameters.BaseChange.JointSpectrum

set_option backward.isDefEq.respectTransparency false
noncomputable section
set_option linter.unusedSectionVars false
namespace ArthurParameters.Change
open MeasureTheory Filter Topology
open Polynomial (aeval X)
open scoped InnerProductSpace CompactlySupported Pointwise
variable {R H : Type} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R] [MeasurableSpace R] [BorelSpace R] [LocallyCompactSpace R]
  [SecondCountableTopology R] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : R →* H ≃ₗᵢ[ℂ] H) [IsCont π] (ρ : Measure R)
  [ρ.IsHaarMeasure] (m : ℕ) (ψ f : C_c(R, ℝ))

local notation "ρ'" => Measure.pi fun _ => ρ

def power : ℕ → C_c(R, ℝ)
  | 0 => ψ
  | k + 1 => convolve ρ (power k) ψ

theorem conv_power (k) : conv π ρ (power ρ ψ k) = conv π ρ ψ ^ (k + 1) := by induction k <;> simp [power, conv_convolve, pow_succ, *]

theorem power_mem {Y : Set R} (h : ∀ r, ψ r ≠ 0 → r ∈ Y) {k r} (ne : power ρ ψ k r ≠ 0) : r ∈ Y ^ (k + 1) := by
  induction k generalizing r with
  | zero => simpa using h r ne
  | succ k ih =>
    obtain ⟨a, ne⟩ := exists_ne_zero_of_integral_ne_zero ne
    exact ⟨a, ih (left_ne_zero_of_mul ne), _, h _ (right_ne_zero_of_mul ne), mul_inv_cancel_left a r⟩

def tensor : C_c(Fin m → R, ℝ) := ⟨⟨fun y => ∏ k, ψ (y k), by fun_prop⟩,
  .of_support_subset_isCompact (isCompact_univ_pi fun _ => ψ.2) fun _ ne k _ => subset_closure (Finset.prod_ne_zero_iff.1 ne k (by simp))⟩

theorem tensor_apply (y) : tensor m ψ y = ∏ k, ψ (y k) := rfl

theorem tensor_convolve : tensor m (convolve ρ ψ f) = convolve ρ' (tensor m ψ) (tensor m f) := by
  ext y
  simp [tensor_apply, convolve_apply, ← Finset.prod_mul_distrib, integral_fintype_prod_eq_prod fun k a => ψ a * f (a⁻¹ * y k)]

theorem tensor_power (k) : tensor m (power ρ ψ k) = power ρ' (tensor m ψ) k := by induction k <;> simp [power, tensor_convolve, *]

structure Damps : Prop where
  square : ∃ f, ψ = convolve ρ f (reflect f)
  norm (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : R →* H ≃ₗᵢ[ℂ] H) [IsCont π] : ‖conv π ρ ψ‖ ≤ 1

variable {ρ ψ} in
theorem Damps.tensor (h : Damps ρ ψ) : Damps ρ' (tensor m ψ) where
  square := let ⟨f, e⟩ := h.square; ⟨Change.tensor m f, by rw [e, tensor_convolve]; rfl⟩
  norm H _ _ _ π _ := by
    induction m with
    | zero => exact (norm_conv_le ..).trans (by simp [tensor_apply, Measure.real])
    | succ m ih =>
      let a : R →* Fin (m + 1) → R := .mk' (Matrix.vecCons · 1) fun _ _ => funext (Fin.cases (by simp) (by simp))
      let b : (Fin m → R) →* Fin (m + 1) → R := .mk' (Matrix.vecCons 1) fun _ _ => funext (Fin.cases (by simp) (by simp))
      have := IsCont.comp π (j := a) (continuous_id.matrixVecCons continuous_const)
      have := IsCont.comp π (j := b) (continuous_const.matrixVecCons continuous_id)
      refine le_of_eq_of_le (congrArg _ (ContinuousLinearMap.ext fun x => ?_)) ((norm_mul_le_of_le (h.norm H (π.comp a)) (ih (π.comp b) this)).trans (one_mul _).le)
      have p := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ρ) 0).symm
      rw [conv_apply, ← p.integral_comp', integral_prod _ (by exact p.integrable_comp_of_integrable (integrable_smul _ _ (IsCont.out (π := π) x)))]
      refine integral_congr_ae (.of_forall fun r => .trans ?_ (map_conv (π.comp b) ρ' _ (ψ r • op π (a r)) x).symm)
      refine integral_congr_ae (.of_forall fun z => ?_)
      have : Fin.cons r z = a r * b z := funext (Fin.cases (by simp [a, b]) (by simp [a, b]))
      simp [tensor_apply, Fin.prod_univ_succ, Fin.insertNthEquiv]
      simp [this, smul_smul, mul_comm]

theorem exists_polynomial_mul_X_eval_eq_one_abs_le_one {a : ℝ} (ne : a ≠ 0) (le : |a| ≤ 1) : ∃ p : Polynomial ℝ, (p * X).eval a = 1 ∧ ∀ t, |t| ≤ 1 → |(p * X).eval t| ≤ 1 := by
  obtain ⟨N, h⟩ := (dini ((isCompact_closedBall 0 1).inter_right (isClosed_le (f := fun _ => 2) (g := fun t : ℝ => (1 - t / a) ^ 2) continuous_const (by fun_prop)))
    (f := fun t => (1 - (t - a) ^ 2 / 4 : ℝ)) (g := fun t => (1 - (1 - t / a) ^ 2 : ℝ)) (by fun_prop) (by fun_prop) fun t m => .inl (by
      have : 0 < (t - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 (by rintro rfl; norm_num [ne] at m))
      have := abs_le.1 ((abs_sub t a).trans (add_le_add (mem_closedBall_zero_iff.1 m.1) le))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> nlinarith)).exists
  have e (t) : ((1 - (X - .C a) ^ 2 * .C 4⁻¹) ^ N * (.C (2 / a) - X * .C (a ^ 2)⁻¹) * X : Polynomial ℝ).eval t = (1 - (t - a) ^ 2 / 4) ^ N * (1 - (1 - t / a) ^ 2) := by simp; ring
  refine ⟨_, (e a).trans (by simp [ne]), fun t m => e t ▸ (le_total 2 ((1 - t / a) ^ 2)).elim (fun k => ?_) fun k => ?_⟩
  · exact_mod_cast (h t ⟨mem_closedBall_zero_iff.2 m, k⟩).le
  have := abs_le.1 ((abs_sub t a).trans (add_le_add m le))
  rw [abs_mul, abs_pow]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨by nlinarith, by nlinarith [sq_nonneg (t - a)]⟩))).trans
    (abs_le.2 ⟨by linarith, by linarith [sq_nonneg (1 - t / a)]⟩)

variable [ρ.IsInvInvariant]

theorem exists_density : ∃ ψ, Damps ρ ψ ∧ ∫ r, ψ r ∂ρ = 1 := by
  obtain ⟨f, sym, pos, one, -⟩ := exists_bump ρ univ_mem
  refine ⟨convolve ρ f f, ⟨⟨f, by rw [sym]⟩, fun H _ _ _ π _ => ?_⟩, ?_⟩
  · simpa [conv_convolve, abs_of_nonneg (pos _), one] using norm_mul_le_of_le (norm_conv_le π ρ f) (norm_conv_le π ρ f)
  have : IsCont (1 : R →* ℂ ≃ₗᵢ[ℂ] ℂ) := ⟨fun x => continuous_const (y := x)⟩
  simpa [conv_apply, integral_complex_ofReal, one] using DFunLike.congr_fun (conv_convolve (1 : R →* ℂ ≃ₗᵢ[ℂ] ℂ) ρ f f) 1

set_option maxHeartbeats 800000 in
theorem exists_damps (W : Submodule ℂ H) [CompleteSpace W] (stable : ∀ f, ∀ x ∈ W, conv π ρ f x ∈ W) {x} (mem : x ∈ W) (ne : x ≠ 0) :
    ∃ (ψ : _) (φ : ℕ → H), Damps ρ ψ ∧ (∀ k, ‖φ k‖ = 1) ∧ (∀ k, φ k ∈ W) ∧ Acts φ (conv π ρ ψ) 1 := by
  obtain ⟨f, sym, pos, one, near⟩ := exists_bump ρ (isSmooth_const π x _ (half_pos (norm_pos_iff.2 ne)))
  have total : ∫ r, |f r| ∂ρ = 1 := by simpa [abs_of_nonneg (pos _)]
  have self : IsSelfAdjoint (conv π ρ f) := by rw [IsSelfAdjoint, star_conv, sym]
  obtain ⟨a, φ, a0, le, norm, mem, acts⟩ : ∃ (a : ℝ) (φ : ℕ → H), a ≠ 0 ∧ |a| ≤ 1 ∧ (∀ k, ‖φ k‖ = 1) ∧ (∀ k, φ k ∈ W) ∧ Acts φ (conv π ρ f) a := by
    have : Nontrivial W := ⟨⟨x, mem⟩, 0, by simpa⟩
    let T : W →L[ℂ] W := (conv π ρ f).restrict (stable f)
    have s : IsSelfAdjoint T := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun x y => self.isSymmetric x y
    obtain ⟨z, max, h⟩ := exists_peripheral_approx_eigenvalue T
    have app : Approx (fun _ : Unit => T) {()} fun _ => z := fun ε p => (h ε p).imp fun x h => ⟨by rintro rfl; simp at h, fun _ _ => h⟩
    obtain ⟨φ, norm, acts⟩ := exists_acts fun _ => app
    replace acts : Acts (H := H) (φ ·) (conv π ρ f) z := (continuous_subtype_val.tendsto _).comp (acts () (by simp))
    obtain ⟨a, rfl⟩ := Complex.conj_eq_iff_real.1 (tendsto_nhds_unique ((acts.inner norm).star.congr fun _ => (inner_conj_symm ..).trans (self.isSymmetric ..)) (acts.inner norm))
    refine ⟨a, (φ ·), ?_, ?_, norm, fun k => (φ k).2, acts⟩
    · rintro rfl
      obtain ⟨y, m, e⟩ := spectrum.exists_nnnorm_eq_spectralRadius T
      obtain rfl : y = 0 := by simpa using max y m
      have : T = 0 := (nnnorm_eq_zero (E := W →L[ℂ] W)).1 <| by simpa [-nnnorm_eq_zero, IsSelfAdjoint.spectralRadius_eq_nnnorm (A := W →L[ℂ] W) (a := T) s] using e.symm
      have le := norm_conv_sub (π := π) pos one fun r ne => near r ne 0
      rw [show conv π ρ f x = 0 from congr(($this ⟨x, mem⟩).1), zero_sub, norm_neg] at le
      linarith [norm_pos_iff.2 ne]
    simpa using (app.norm_le (Finset.mem_singleton_self _)).trans (T.opNorm_le_bound zero_le_one fun x => (conv π ρ f).le_of_opNorm_le (total ▸ norm_conv_le ..) x)
  obtain ⟨p, top, small⟩ := exists_polynomial_mul_X_eval_eq_one_abs_le_one a0 le
  obtain ⟨g, e⟩ : ∃ g, ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : R →* H ≃ₗᵢ[ℂ] H) [IsCont π],
      conv π ρ g = aeval (conv π ρ f) (p * X) := by
    clear top small
    induction p using Polynomial.induction_on' with
    | add p q a b => obtain ⟨⟨g, e⟩, g', e'⟩ := And.intro a b; exact ⟨g + g', fun H _ _ _ π _ => by rw [conv_add, e, e', add_mul, map_add]⟩
    | monomial k c => exact ⟨c • power ρ f k, fun H _ _ _ π _ => by rw [conv_smul, conv_power, Polynomial.monomial_mul_X, Polynomial.aeval_monomial, Algebra.smul_def]⟩
  have key (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : R →* H ≃ₗᵢ[ℂ] H) [IsCont π] :
      conv π ρ (convolve ρ g (reflect g)) = conv π ρ g * conv π ρ g ∧ ‖conv π ρ g‖ ≤ 1 := by
    rw [conv_convolve, ← star_conv, e, ← cfc_polynomial _ _ (show IsSelfAdjoint (conv π ρ f) by rw [IsSelfAdjoint, star_conv, sym])]
    refine ⟨congrArg _ IsSelfAdjoint.cfc, norm_cfc_le zero_le_one fun t m => small t ((spectrum.norm_le_norm_mul_of_mem m).trans ?_)⟩
    exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans (total ▸ norm_conv_le ..)
  have (p : Polynomial ℝ) : Acts φ (aeval (conv π ρ f) p) (p.eval a :) := by
    induction p using Polynomial.induction_on' with
    | add p q a b => simpa using a.add b
    | monomial k c => simpa [← Algebra.smul_def] using (acts.pow k).smul c
  refine ⟨_, φ, ⟨⟨g, rfl⟩, fun H _ _ _ π _ => ?_⟩, norm, mem, ?_⟩ <;> rw [(key H π).1]
  · exact (norm_mul_le_of_le (key H π).2 (key H π).2).trans (one_mul _).le
  specialize this (p * X)
  rw [← e, top] at this
  simpa using this.mul this

end ArthurParameters.Change
