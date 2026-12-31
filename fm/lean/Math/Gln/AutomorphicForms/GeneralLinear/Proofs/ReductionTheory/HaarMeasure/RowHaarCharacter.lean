import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01

open NumberField Filter MeasureTheory Matrix
open scoped ENNReal NNReal Topology
open RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicRowHaarMeasure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def phi (g : G k n) : (Fin n → Ad k) ≃ₜ+ (Fin n → Ad k) where
  toFun x := x ᵥ* g.val
  invFun x := x ᵥ* (g⁻¹).val
  left_inv x := by simp [Matrix.vecMul_vecMul]
  right_inv x := by simp [Matrix.vecMul_vecMul]
  map_add' x y := by simp only [Matrix.add_vecMul]
  continuous_toFun := Continuous.matrix_vecMul continuous_id continuous_const
  continuous_invFun := Continuous.matrix_vecMul continuous_id continuous_const

theorem phi_apply (g : G k n) (x : Fin n → Ad k) : phi g x = x ᵥ* g.val := rfl

theorem phi_mul (g h : G k n) : phi (g * h) = (phi g).trans (phi h) := by
  refine DFunLike.ext _ _ fun x => ?_
  show x ᵥ* (g * h).val = (x ᵥ* g.val) ᵥ* h.val
  rw [Units.val_mul, Matrix.vecMul_vecMul]

theorem phi_one : phi (1 : G k n) = ContinuousAddEquiv.refl _ := by
  refine DFunLike.ext _ _ fun x => ?_
  show x ᵥ* (1 : G k n).val = x
  simp

variable [AdeleTopologyProperties k]

def chi (g : G k n) : ℝ≥0 := addEquivAddHaarChar (phi g)

theorem chi_pos (g : G k n) : 0 < chi g := addEquivAddHaarChar_pos _

theorem chi_mul (g h : G k n) : chi (g * h) = chi g * chi h := by
  unfold chi; rw [phi_mul, addEquivAddHaarChar_trans]

theorem chi_one : chi (1 : G k n) = 1 := by
  unfold chi; rw [phi_one, addEquivAddHaarChar_refl]

theorem chi_inv (g : G k n) : chi g⁻¹ = (chi g)⁻¹ := by
  have h := chi_mul g g⁻¹
  rw [mul_inv_cancel, chi_one] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem map_phi (μ : Measure (Fin n → Ad k)) [μ.IsAddHaarMeasure] [μ.Regular] (g : G k n) :
    μ.map (phi g) = (chi g)⁻¹ • μ := by
  have h := addEquivAddHaarChar_smul_map μ (phi g)
  have hne : (chi g) ≠ 0 := (chi_pos g).ne'
  unfold chi at hne ⊢
  conv_rhs => rw [← h]
  rw [smul_smul, inv_mul_cancel₀ hne, one_smul]

theorem ideleLogNorm_one₅ (hL : AdelicAnalysis.IdeleLogNormProperties k) : ln (1 : (Ad k)ˣ) = 0 := by
  have h := hL.mul 1 1
  rw [mul_one] at h
  linarith

theorem ideleLogNorm_prod₂ (hL : AdelicAnalysis.IdeleLogNormProperties k) {ι : Type} (s : Finset ι) (f : ι → (Ad k)ˣ) :
    ln (∏ i ∈ s, f i) = ∑ i ∈ s, ln (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [ideleLogNorm_one₅ hL]
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.sum_insert ha, hL.mul, ih]

theorem isAddHaarMeasure_adeleMeasure (hA : AdelicAnalysis.St_avg) : (muA k).IsAddHaarMeasure := by
  have := (hA k (Fin 1)).haar
  have h := (measurePreserving_funUnique (muA k) (Fin 1)).map_eq
  have h2 : muA k = (muP k (Fin 1)).map (ContinuousLinearEquiv.funUnique (Fin 1) (Ad k) (Ad k)) :=
    h.symm.trans rfl
  rw [h2]
  infer_instance

end GeneralLinearForms.Proofs₂.AdelicRowHaarMeasure
