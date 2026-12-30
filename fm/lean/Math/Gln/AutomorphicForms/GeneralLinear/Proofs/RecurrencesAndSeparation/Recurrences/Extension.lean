import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.WhittakerFunctions.FormsOfClass
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.PointMassAction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RecurrenceExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.ClassAdmissibilityAction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.MinimalRecurrence GeneralLinearForms.Proofs₂.HeckeRecurrence GeneralLinearForms.Proofs₂.RecurrenceRationality GeneralLinearForms.Proofs₂.RecurrenceEigenvector

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → ClassAdmissibility.ClassFiniteTranslateCombination → RecurrencesAndSeparation.St_ext := by
  intro hb hc _ _ _ _ _ _ co1 _ clA k _ _ _ _ v c f φ α ϖ P hα hϖ hCl hfix hrc ⟨y₀, hy₀, hne⟩
  have C := hc k f.n
  have A := co1 k f.n c
  obtain ⟨φb, rfl⟩ := exists_boundedContinuous_of_class hCl
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r = (√(q v) : ℂ) ^ (f.n - 1) := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : G k f.n →₀ ℂ, μ = ∑ i ∈ P.support, Finsupp.single (finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ ^ i))) (P.coeff i * r ^ i) := ⟨_, rfl⟩
  have μon : ∀ y ∈ μ.support, IsTrivialOffPlaces {v} y := fun y hy => by
    rw [hμ] at hy
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hy)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hi)]
    exact on_jFin C v _
  have W' : ∀ g, co c 0 (act μ ⇑φb) g = ∑ i ∈ P.support, P.coeff i * r ^ i * co c 0 ⇑φb (g * finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ ^ i))) := fun g => by
    rw [co_act A, hμ, act_finset_sum_left, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => act_single _ _ _ _
  have Wfix : ∀ (u : (v.adicCompletion k)ˣ), Valued.v u.val = 1 → ∀ g, co c 0 ⇑φb (g * finitePlaceEmbedding v (blockScalarDiagonal 1 u)) = co c 0 ⇑φb g := fun u hu g => by
    rw [← A.rt]
    congr 1
    funext x
    exact hfix u hu x
  have key : ∀ y (t : (v.adicCompletion k)ˣ) (j : ℕ), Valued.v t.val = WithZero.exp (-(j : ℤ)) →
      co c 0 (act μ ⇑φb) (y * finitePlaceEmbedding v (blockScalarDiagonal 1 t)) * (√(q v) : ℂ) ^ (j * (f.n - 1)) = auxiliaryTransform P (RecurrencesAndSeparation.sq v c ϖ ⇑φb y) j := fun y t j ht => by
    have hu : Valued.v (t * (ϖ ^ j)⁻¹).val = 1 := by
      rw [Units.val_mul, map_mul, ht, Units.val_inv_eq_inv_val, map_inv₀, Units.val_pow_eq_pow_val, map_pow, hϖ, ← WithZero.exp_nsmul, ← WithZero.exp_neg, ← WithZero.exp_add]
      simp
    rw [W', Finset.sum_mul]
    unfold auxiliaryTransform
    rw [Polynomial.sum_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : y * finitePlaceEmbedding v (blockScalarDiagonal 1 t) * finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ ^ i)) = y * finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ ^ (j + i))) * finitePlaceEmbedding v (blockScalarDiagonal 1 (t * (ϖ ^ j)⁻¹)) := by
      rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, ← blockScalar_mul, ← blockScalar_mul]
      congr 3
      rw [pow_add]
      have : (ϖ ^ j)⁻¹ * ϖ ^ j = 1 := inv_mul_cancel _
      calc t * ϖ ^ i = t * ((ϖ ^ j)⁻¹ * ϖ ^ j) * ϖ ^ i := by rw [this, mul_one]
        _ = ϖ ^ j * ϖ ^ i * (t * (ϖ ^ j)⁻¹) := by ac_rfl
    rw [e, Wfix _ hu]
    unfold RecurrencesAndSeparation.sq
    rw [hr, ← pow_mul, add_mul, pow_add, mul_comm (f.n - 1) i]
    ring
  have st : ∀ y, gv v y = 1 → ∀ j, auxiliaryTransform P (RecurrencesAndSeparation.sq v c ϖ ⇑φb y) j = α ^ j * auxiliaryTransform P (RecurrencesAndSeparation.sq v c ϖ ⇑φb y) 0 := fun y hy j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have := hrc y hy j
      have e : P * (X - Polynomial.C α) = P * X ^ 1 + P * Polynomial.C (-α) := by rw [Polynomial.C_neg]; ring
      rw [e, shf_add_polynomial, shf_mul_X_pow_eq_shf_add, shf_mul_C_eq_mul] at this
      rw [pow_succ, mul_assoc, mul_comm α, ← mul_assoc, ← ih]
      linear_combination this
  have at0 : ∀ y, co c 0 (act μ ⇑φb) y = auxiliaryTransform P (RecurrencesAndSeparation.sq v c ϖ ⇑φb y) 0 := fun y => by
    have := key y 1 0 (by simp)
    have d1 : (blockScalarDiagonal 1 (1 : (v.adicCompletion k)ˣ) : GL (Fin f.n) _) = 1 := by
      refine Units.ext ?_
      show Matrix.diagonal _ = 1
      rw [← Matrix.diagonal_one]; congr 1; funext i; split_ifs <;> simp
    simpa [d1] using this
  have ne0 : act μ ⇑φb ≠ 0 := fun e => hne (by
    rw [← at0, e]
    unfold co
    rw [fourierCoefficient_zero₂]; rfl)
  refine ⟨hα, act μ ⇑φb, clA k f _ {v} μ hCl μon ne0, fun y hy t j ht => ?_, y₀, hy₀, by rw [at0]; exact hne⟩
  rw [key y t j ht, st y hy j, at0]

end GeneralLinearForms.Proofs₂.RecurrenceExtension
