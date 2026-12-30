import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.InverseCoordinateModel
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

def MaxLowerCoeffDegree {Ω : Type} [Field Ω] (P : Polynomial (Polynomial Ω)) : ℕ :=
  (Finset.range P.natDegree).sup (fun j => (P.coeff j).natDegree)

def ReversedModelPolynomial {Ω : Type} [Field Ω] (P : Polynomial (Polynomial Ω)) : Polynomial (Polynomial Ω) :=
  X ^ P.natDegree + ∑ j ∈ Finset.range P.natDegree,
    C (reflect (MaxLowerCoeffDegree P * (P.natDegree - j)) (P.coeff j)) * X ^ j

theorem degree_reversed_lower_terms_lt {Ω : Type} [Field Ω] (P : Polynomial (Polynomial Ω)) :
    degree (∑ j ∈ Finset.range P.natDegree,
      C (reflect (MaxLowerCoeffDegree P * (P.natDegree - j)) (P.coeff j)) * X ^ j) < P.natDegree := by
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro j hj
  exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast Finset.mem_range.1 hj)

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem gaussModel_coordinate_ne_zero : M.t ≠ 0 := by
  intro h; apply M.ff.2.1; rw [h]; exact isAlgebraic_zero

theorem aeval_inv_reflect (N : ℕ) (p : Polynomial Ω) (hp : p.natDegree ≤ N) :
    aeval M.t⁻¹ (reflect N p) = aeval M.t p * M.t⁻¹ ^ N := by
  have : Invertible M.t := invertibleOfNonzero (gaussModel_coordinate_ne_zero M)
  have h := eval₂_reflect_mul_pow (algebraMap Ω F) M.t N p hp
  rw [invOf_eq_inv] at h
  rw [aeval_def, aeval_def, ← h, mul_assoc, ← mul_pow, mul_inv_cancel₀ (gaussModel_coordinate_ne_zero M), one_pow,
    mul_one]

theorem evalAtGenerators_monic (x : F) (P : Polynomial (Polynomial Ω)) (hP : P.Monic) :
    EvalAtGenerators M x P = x ^ P.natDegree +
      ∑ j ∈ Finset.range P.natDegree, aeval M.t (P.coeff j) * x ^ j := by
  conv_lhs => rw [hP.as_sum]
  simp [EvalAtGenerators, eval₂_finsetSum]

theorem isIntegralGenerator_inverseCoordinateModel (x : F) (P : Polynomial (Polynomial Ω)) (hX : IsIntegralGenerator M x P) :
    IsIntegralGenerator (InverseCoordinateModel M) (x * M.t⁻¹ ^ MaxLowerCoeffDegree P) (ReversedModelPolynomial P) := by
  have hdeg := degree_reversed_lower_terms_lt P
  refine ⟨monic_X_pow_add hdeg, ?_, ?_, ?_⟩
  · rw [ReversedModelPolynomial, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
    show P.natDegree = Module.finrank Ω⟮M.t⁻¹⟯ F
    rw [adjoin_inv_coordinate M]; exact hX.2.1
  · have h0 := hX.2.2.1
    rw [evalAtGenerators_monic M x P hX.1] at h0
    have hc : ∀ j ∈ Finset.range P.natDegree, (P.coeff j).natDegree ≤
        MaxLowerCoeffDegree P * (P.natDegree - j) := by
      intro j hj
      have h1 : (P.coeff j).natDegree ≤ MaxLowerCoeffDegree P := Finset.le_sup (f := fun j => (P.coeff j).natDegree) hj
      have h2 : 1 ≤ P.natDegree - j := by have := Finset.mem_range.1 hj; omega
      nlinarith
    show EvalAtGenerators (InverseCoordinateModel M) _ (ReversedModelPolynomial P) = 0
    have hexp : EvalAtGenerators (InverseCoordinateModel M) (x * M.t⁻¹ ^ MaxLowerCoeffDegree P) (ReversedModelPolynomial P) =
        (x ^ P.natDegree + ∑ j ∈ Finset.range P.natDegree, aeval M.t (P.coeff j) * x ^ j) *
          M.t⁻¹ ^ (MaxLowerCoeffDegree P * P.natDegree) := by
      simp only [EvalAtGenerators, ReversedModelPolynomial, eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul,
        eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [add_mul, Finset.sum_mul]
      congr 1
      · rw [mul_pow, ← pow_mul, mul_comm (MaxLowerCoeffDegree P)]
      · refine Finset.sum_congr rfl (fun j hj => ?_)
        have hj' := Finset.mem_range.1 hj
        show aeval M.t⁻¹ _ * _ = _
        rw [aeval_inv_reflect M _ _ (hc j hj), mul_pow, ← pow_mul,
          show MaxLowerCoeffDegree P * P.natDegree = MaxLowerCoeffDegree P * (P.natDegree - j) + MaxLowerCoeffDegree P * j by
            rw [← mul_add, Nat.sub_add_cancel hj'.le], pow_add]
        ring
    rw [hexp, h0, zero_mul]
  · apply eq_top_iff.2
    rw [← hX.2.2.2, IntermediateField.adjoin_le_iff]
    intro y hy
    show y ∈ IntermediateField.adjoin Ω {M.t⁻¹, x * M.t⁻¹ ^ MaxLowerCoeffDegree P}
    have ht : M.t⁻¹ ∈ IntermediateField.adjoin Ω {M.t⁻¹, x * M.t⁻¹ ^ MaxLowerCoeffDegree P} :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have hx' : x * M.t⁻¹ ^ MaxLowerCoeffDegree P ∈ IntermediateField.adjoin Ω {M.t⁻¹, x * M.t⁻¹ ^ MaxLowerCoeffDegree P} :=
      IntermediateField.subset_adjoin _ _ (by simp)
    rcases hy with h | h
    · rw [h]; simpa using inv_mem ht
    · rw [Set.mem_singleton_iff] at h
      rw [h]
      have : x = x * M.t⁻¹ ^ MaxLowerCoeffDegree P * (M.t⁻¹)⁻¹ ^ MaxLowerCoeffDegree P := by
        rw [inv_inv, mul_assoc, ← mul_pow, inv_mul_cancel₀ (gaussModel_coordinate_ne_zero M), one_pow, mul_one]
      have hmem := mul_mem hx' (pow_mem (inv_mem ht) (MaxLowerCoeffDegree P))
      rwa [← this] at hmem

end
end PadicSections.G.LocalCurveModels
