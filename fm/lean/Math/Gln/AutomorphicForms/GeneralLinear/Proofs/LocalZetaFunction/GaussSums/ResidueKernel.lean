import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.BallIndicators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalGaussSumMatrix
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

variable {K : Type} [NormedField K] {n : ℕ}

def UltrametricIntegers₃ (hU : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    rw [Set.mem_ofPred_eq] at *
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => (hU a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simpa using ha

def IK (hU : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (r : ℝ) (hr : 0 ≤ r) : Ideal (UltrametricIntegers₃ hU) where
  carrier := {x | ‖x.1‖ ≤ r}
  add_mem' := fun {a b} ha hb => (hU a.1 b.1).trans (max_le ha hb)
  zero_mem' := by simpa using hr
  smul_mem' := fun c x hx => by
    rw [Set.mem_ofPred_eq] at *
    have : ‖c.1 * x.1‖ ≤ 1 * r := by rw [norm_mul]; exact mul_le_mul c.2 hx (norm_nonneg _) zero_le_one
    simpa using this

def lft (hU : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (M : Matrix (Fin n) (Fin n) K) (hM : ∀ a b, ‖M a b‖ ≤ 1) : Matrix (Fin n) (Fin n) (UltrametricIntegers₃ hU) :=
  fun a b => ⟨M a b, hM a b⟩

theorem mapMatrix_integralLift₂ (hU : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (M : Matrix (Fin n) (Fin n) K) (hM : ∀ a b, ‖M a b‖ ≤ 1) :
    (UltrametricIntegers₃ hU).subtype.mapMatrix (lft hU M hM) = M := by
  ext a b; rfl

theorem det_integralLift₂ (hU : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (M : Matrix (Fin n) (Fin n) K) (hM : ∀ a b, ‖M a b‖ ≤ 1) :
    ((lft hU M hM).det : K) = M.det := by
  have := RingHom.map_det (UltrametricIntegers₃ hU).subtype (lft hU M hM)
  rw [mapMatrix_integralLift₂] at this
  exact this

theorem det_int (hU : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (M : Matrix (Fin n) (Fin n) K) (hM : ∀ a b, ‖M a b‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [← det_integralLift₂ hU M hM]; exact (lft hU M hM).det.2

theorem adj_int (hU : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (M : Matrix (Fin n) (Fin n) K) (hM : ∀ a b, ‖M a b‖ ≤ 1) (a b : Fin n) : ‖M.adjugate a b‖ ≤ 1 := by
  have := RingHom.map_adjugate (UltrametricIntegers₃ hU).subtype (lft hU M hM)
  rw [mapMatrix_integralLift₂] at this
  rw [← this]; exact ((lft hU M hM).adjugate a b).2

theorem det_congr (hU : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (M N : Matrix (Fin n) (Fin n) K) (hM : ∀ a b, ‖M a b‖ ≤ 1) (hN : ∀ a b, ‖N a b‖ ≤ 1)
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ a b, ‖M a b - N a b‖ ≤ r) : ‖M.det - N.det‖ ≤ r := by
  have e : (Ideal.Quotient.mk (IK hU r hr)).mapMatrix (lft hU M hM) = (Ideal.Quotient.mk (IK hU r hr)).mapMatrix (lft hU N hN) := by
    ext a b
    exact (Ideal.Quotient.eq).2 (h a b)
  have e2 : Ideal.Quotient.mk (IK hU r hr) (lft hU M hM).det = Ideal.Quotient.mk (IK hU r hr) (lft hU N hN).det := by
    rw [RingHom.map_det, RingHom.map_det, e]
  have e3 : ‖((lft hU M hM).det - (lft hU N hN).det : UltrametricIntegers₃ hU).1‖ ≤ r := (Ideal.Quotient.eq).1 e2
  rw [← det_integralLift₂ hU M hM, ← det_integralLift₂ hU N hN]
  exact e3

theorem norm_sum_le_of_norm_add_le_max (hU : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {ι : Type} (s : Finset ι) (f : ι → K) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hU _ _).trans (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem exists_primitive_vector_norm_mulVec_lt_one (w : Matrix (Fin n) (Fin n) K) (f0 : Fin n → K) (i0 : Fin n) (h : ∀ a, ‖(w *ᵥ f0) a‖ < ‖f0 i0‖) :
    ∃ (f : Fin n → K) (j : Fin n), f j = 1 ∧ (∀ i, ‖f i‖ ≤ 1) ∧ ∀ a, ‖(w *ᵥ f) a‖ < 1 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖f0 i‖) ⟨i0, Finset.mem_univ _⟩
  have hp : 0 < ‖f0 j‖ := lt_of_le_of_lt (norm_nonneg _) ((h i0).trans_le (hj i0 (Finset.mem_univ _)))
  have hne : f0 j ≠ 0 := norm_pos_iff.1 hp
  refine ⟨(f0 j)⁻¹ • f0, j, by simp [hne], fun i => ?_, fun a => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_iff₀ hp, mul_one]
    exact hj i (Finset.mem_univ _)
  · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_lt_iff₀ hp, mul_one]
    exact (h a).trans_le (hj i0 (Finset.mem_univ _))

theorem ker (hU : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (w : Matrix (Fin n) (Fin n) K) (hw : ∀ a b, ‖w a b‖ ≤ 1) (hd : ‖w.det‖ ≠ 1) :
    ∃ (f : Fin n → K) (j : Fin n), f j = 1 ∧ (∀ i, ‖f i‖ ≤ 1) ∧ ∀ a, ‖(w *ᵥ f) a‖ < 1 := by
  by_cases h0 : w.det = 0
  · obtain ⟨f0, hf0, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hf0
    exact exists_primitive_vector_norm_mulVec_lt_one w f0 i0 fun a => by rw [hw0]; simpa using hi0
  · have hlt : ‖w.det‖ < 1 := lt_of_le_of_ne (det_int hU w hw) hd
    have hp : 0 < ‖w.det‖ := norm_pos_iff.2 h0
    have : ∃ a b, ‖w.det‖ < ‖w.adjugate a b‖ := by
      by_contra hc
      push Not at hc
      have h1 : ‖((w.det)⁻¹ • w.adjugate).det‖ ≤ 1 := det_int hU _ fun a b => by
        rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_iff₀ hp, mul_one]; exact hc a b
      have h2 : w.det * ((w.det)⁻¹ • w.adjugate).det = 1 := by
        rw [← Matrix.det_mul, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ h0, one_smul, Matrix.det_one]
      have h3 : ‖w.det‖ * ‖((w.det)⁻¹ • w.adjugate).det‖ = 1 := by rw [← norm_mul, h2, norm_one]
      nlinarith [norm_nonneg ((w.det)⁻¹ • w.adjugate).det]
    obtain ⟨a, b, hab⟩ := this
    refine exists_primitive_vector_norm_mulVec_lt_one w (fun i => w.adjugate i b) a fun c => lt_of_le_of_lt ?_ hab
    have : (w *ᵥ fun i => w.adjugate i b) c = (w * w.adjugate) c b := by rw [Matrix.mul_apply]; rfl
    rw [this, Matrix.mul_adjugate, Matrix.smul_apply, smul_eq_mul, norm_mul]
    by_cases hcb : c = b
    · subst hcb; simp
    · simp [Matrix.one_apply_ne hcb]

end GeneralLinearForms.Proofs₂.LocalGaussSumMatrix
