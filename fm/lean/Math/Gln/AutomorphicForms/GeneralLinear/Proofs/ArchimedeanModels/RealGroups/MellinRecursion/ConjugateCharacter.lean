import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MellinRecursion.WordEvaluation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MatrixDerivatives.DirectionalDerivative

open Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinTransformRecursion
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {𝕜 : Type} [RCLike 𝕜]

theorem cc_conj (t : 𝕜) : cc t * conj (cc t) = ((‖t‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, RCLike.norm_sq_eq_def]
  unfold cc
  rw [Complex.normSq_add_mul_I]; ring_nf

theorem cc_ne (t : 𝕜ˣ) : cc t.val ≠ 0 := fun h => by
  have := cc_conj t.val
  rw [h, zero_mul] at this
  have h2 : (‖t.val‖ ^ 2 : ℝ) = 0 := by exact_mod_cast this.symm
  exact t.ne_zero (norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h2))

theorem exp_d (t : 𝕜ˣ) : exp (1 / (dd 𝕜 : ℂ) * Real.log (md t.val)) = (‖t.val‖ : ℂ) := by
  have hp : 0 < ‖t.val‖ := norm_pos_iff.2 t.ne_zero
  have hd := GeneralLinearForms.Proofs₂.MatrixDerivatives.realDegree_ne_zero (𝕜 := 𝕜)
  unfold md
  rw [Real.log_pow]
  push_cast
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hd, one_mul, ← ofReal_exp, Real.exp_log hp]

theorem character_basicParameter_eq (t : 𝕜ˣ) : ch (e1 𝕜) t = cc t.val := by
  have hp : (‖t.val‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_pos_iff.2 t.ne_zero).ne'
  simp only [ch, e1, zpow_one, exp_d]
  field_simp

theorem ch_e1b_eq_conj_cc (t : 𝕜ˣ) : ch (e1b 𝕜) t = conj (cc t.val) := by
  have hp : (‖t.val‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_pos_iff.2 t.ne_zero).ne'
  have h := cc_conj t.val
  have hc := cc_ne t
  simp only [ch, e1b, zpow_neg, zpow_one, exp_d]
  rw [inv_div, div_mul_eq_mul_div, div_eq_iff hc, mul_comm (conj _), h]
  push_cast; ring

def cj (ξ : CharacterEntry) : CharacterEntry := (-ξ.1, conj ξ.2)

theorem conj_character_eq (ξ : CharacterEntry) (t : 𝕜ˣ) : conj (ch ξ t) = ch (cj ξ) t := by
  have hp : (‖t.val‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_pos_iff.2 t.ne_zero).ne'
  have hc := cc_ne t
  have e : conj (cc t.val) / (‖t.val‖ : ℂ) = (cc t.val / (‖t.val‖ : ℂ))⁻¹ := by
    rw [inv_div, div_eq_div_iff hp hc, mul_comm, cc_conj]; push_cast; ring
  simp only [ch, cj, map_mul, map_zpow₀, map_div₀, conj_ofReal, ← Complex.exp_conj, e, zpow_neg, inv_zpow']

theorem conjParameter_conjParameter₆ (ξ : CharacterEntry) : cj (cj ξ) = ξ := by simp [cj]

theorem conj_holExponent_conjParameter (ξ : CharacterEntry) : conj (rA 𝕜 (cj ξ)) = rB 𝕜 ξ := by
  simp only [rA, rB, cj, map_add, map_sub, map_mul, map_div₀, conj_conj, map_natCast, map_one, map_ofNat]
  push_cast; simp; ring

variable [MeasurableSpace 𝕜] (μ : Measure 𝕜)

theorem unitsIntegral_mul_add {k₁ k₂ : 𝕜ˣ → ℂ} (h₁ : IUc μ k₁) (h₂ : IUc μ k₂) (a : ℂ) :
    IUc μ (fun t => a * k₁ t + k₂ t) ∧ UnitsIntegral μ (fun t => a * k₁ t + k₂ t) = a * UnitsIntegral μ k₁ + UnitsIntegral μ k₂ := by
  unfold IUc UnitsIntegral at *
  have e : (fun t : 𝕜 => (if h : t = 0 then 0 else a * k₁ (Units.mk0 t h) + k₂ (Units.mk0 t h)) / (md t : ℂ)) =
      fun t => a * ((if h : t = 0 then 0 else k₁ (Units.mk0 t h)) / (md t : ℂ)) + (if h : t = 0 then 0 else k₂ (Units.mk0 t h)) / (md t : ℂ) := by
    funext t; split_ifs <;> ring
  rw [e]
  exact ⟨(h₁.const_mul a).add h₂, by rw [integral_add (h₁.const_mul a) h₂, integral_const_mul]⟩

theorem unitsIntegral_zero : IUc μ (fun _ : 𝕜ˣ => (0 : ℂ)) ∧ UnitsIntegral μ (fun _ : 𝕜ˣ => (0 : ℂ)) = 0 := by
  unfold IUc UnitsIntegral
  have e : (fun t : 𝕜 => (if h : t = 0 then 0 else (0 : ℂ)) / (md t : ℂ)) = fun _ => 0 := by funext t; simp
  rw [e]; exact ⟨integrable_zero _ _ _, by simp⟩

theorem unitsIntegral_sum {ι : Type} (S : Finset ι) (c : ι → ℂ) (k : ι → 𝕜ˣ → ℂ) (h : ∀ j ∈ S, IUc μ (k j)) :
    IUc μ (fun t => ∑ j ∈ S, c j * k j t) ∧ UnitsIntegral μ (fun t => ∑ j ∈ S, c j * k j t) = ∑ j ∈ S, c j * UnitsIntegral μ (k j) := by
  induction S using Finset.induction_on with
  | empty => simpa using unitsIntegral_zero μ
  | insert a s ha ih =>
    have ih' := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have := unitsIntegral_mul_add μ (h a (Finset.mem_insert_self a s)) ih'.1 (c a)
    simp only [Finset.sum_insert ha]
    exact ⟨this.1, by rw [this.2, ih'.2]⟩

theorem unitsIntegral_conj (k : 𝕜ˣ → ℂ) : UnitsIntegral μ (fun t => conj (k t)) = conj (UnitsIntegral μ k) ∧ (IUc μ k → IUc μ fun t => conj (k t)) := by
  unfold IUc UnitsIntegral
  have e : (fun t : 𝕜 => (if h : t = 0 then 0 else conj (k (Units.mk0 t h))) / (md t : ℂ)) =
      fun t => conj ((if h : t = 0 then 0 else k (Units.mk0 t h)) / (md t : ℂ)) := by
    funext t; split_ifs <;> simp
  rw [e]
  refine ⟨integral_conj, fun h => ?_⟩
  exact (Complex.conjLIE.toContinuousLinearEquiv.integrable_comp_iff).2 h

end GeneralLinearForms.Proofs₂.MellinTransformRecursion
