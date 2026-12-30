import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.QuotientRule

namespace AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
open AbsoluteGrothendieck.T0 MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ} (L : LeafModule₂ p CC m h R f)

theorem rowTheta_apply (ψ : Fin R → LeafSeriesFractionField m CC) (r : Fin R) :
    L.LeafThetaConnection ψ r = EulerDerivationFractionField L.w (ψ r) - ∑ l, ψ l * ik (L.T l r) := rfl

theorem rowTheta_add (ψ φ : Fin R → LeafSeriesFractionField m CC) : L.LeafThetaConnection (ψ + φ) = L.LeafThetaConnection ψ + L.LeafThetaConnection φ := by
  funext r
  simp only [LeafModule₂.LeafThetaConnection, Pi.add_apply, fractionEuler_add, add_mul, Finset.sum_add_distrib]
  ring

theorem rowTheta_smul (x : LeafSeriesFractionField m CC) (ψ : Fin R → LeafSeriesFractionField m CC) : L.LeafThetaConnection (x • ψ) = EulerDerivationFractionField L.w x • ψ + x • L.LeafThetaConnection ψ := by
  funext r
  simp only [LeafModule₂.LeafThetaConnection, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fractionEuler_mul, mul_sub, Finset.mul_sum, mul_assoc]
  ring

theorem rowTheta_zero : L.LeafThetaConnection 0 = 0 := by
  have := rowTheta_add L 0 0
  rw [add_zero] at this
  exact left_eq_add.mp this

theorem rowTheta_neg (ψ : Fin R → LeafSeriesFractionField m CC) : L.LeafThetaConnection (-ψ) = -L.LeafThetaConnection ψ := by
  have := rowTheta_add L ψ (-ψ)
  rw [add_neg_cancel, rowTheta_zero] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem rowTheta_sub (ψ φ : Fin R → LeafSeriesFractionField m CC) : L.LeafThetaConnection (ψ - φ) = L.LeafThetaConnection ψ - L.LeafThetaConnection φ := by
  rw [sub_eq_add_neg, rowTheta_add, rowTheta_neg, ← sub_eq_add_neg]

theorem rowTheta_sum {ι : Type} (s : Finset ι) (ψ : ι → Fin R → LeafSeriesFractionField m CC) :
    L.LeafThetaConnection (∑ j ∈ s, ψ j) = ∑ j ∈ s, L.LeafThetaConnection (ψ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rowTheta_zero L
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rowTheta_add, ih]

theorem Th_smulC (c : CC) (ψ : Fin R → LeafSeriesFractionField m CC) :
    L.LeafThetaConnection ((ik (C c) : LeafSeriesFractionField m CC) • ψ) = (ik (C c) : LeafSeriesFractionField m CC) • L.LeafThetaConnection ψ := by
  rw [rowTheta_smul, fractionEuler_toFraction, seriesEuler_C, map_zero, zero_smul, zero_add]

theorem nabla_row_add (ψ φ : Fin R → LeafSeriesFractionField m CC) : L.na (ψ + φ) = L.na ψ + L.na φ := by
  simp only [LeafModule₂.na, rowTheta_add, smul_add]

theorem nabla_row_zero : L.na 0 = 0 := by simp [LeafModule₂.na, rowTheta_zero]

theorem nabla_const_smul (c : CC) (ψ : Fin R → LeafSeriesFractionField m CC) :
    L.na ((ik (C c) : LeafSeriesFractionField m CC) • ψ) = (ik (C c) : LeafSeriesFractionField m CC) • L.na ψ := by
  simp only [LeafModule₂.na, Th_smulC, smul_comm (sK m CC)⁻¹]

theorem rowConnection_iterate_add (k : ℕ) (ψ φ : Fin R → LeafSeriesFractionField m CC) : L.na^[k] (ψ + φ) = L.na^[k] ψ + L.na^[k] φ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      nabla_row_add]

theorem rowConnection_iterate_const_smul (k : ℕ) (c : CC) (ψ : Fin R → LeafSeriesFractionField m CC) :
    L.na^[k] ((ik (C c) : LeafSeriesFractionField m CC) • ψ) = (ik (C c) : LeafSeriesFractionField m CC) • L.na^[k] ψ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, nabla_const_smul]

theorem connectionPolynomial_monomial (k : ℕ) (c : CC) (ψ : Fin R → LeafSeriesFractionField m CC) :
    L.pol (Polynomial.monomial k c) ψ = (ik (C c) : LeafSeriesFractionField m CC) • L.na^[k] ψ := by
  unfold LeafModule₂.pol
  rw [Polynomial.sum_monomial_index]
  simp

theorem connectionPolynomial_add (P Q : Polynomial CC) (ψ : Fin R → LeafSeriesFractionField m CC) :
    L.pol (P + Q) ψ = L.pol P ψ + L.pol Q ψ := by
  unfold LeafModule₂.pol
  exact Polynomial.sum_add_index P Q _ (fun _ => by simp) fun _ _ _ => by rw [map_add, map_add, add_smul]

theorem connectionPolynomial_C (c : CC) (ψ : Fin R → LeafSeriesFractionField m CC) : L.pol (Polynomial.C c) ψ = (ik (C c) : LeafSeriesFractionField m CC) • ψ := by
  rw [← Polynomial.monomial_zero_left, connectionPolynomial_monomial]
  rfl

theorem connectionPolynomial_X (ψ : Fin R → LeafSeriesFractionField m CC) : L.pol Polynomial.X ψ = L.na ψ := by
  rw [← Polynomial.monomial_one_one_eq_X, connectionPolynomial_monomial, map_one, map_one, one_smul]
  rfl

theorem connectionPolynomial_one (ψ : Fin R → LeafSeriesFractionField m CC) : L.pol 1 ψ = ψ := by
  rw [← Polynomial.C_1, connectionPolynomial_C, map_one, map_one, one_smul]

theorem pol_add_right (P : Polynomial CC) (ψ φ : Fin R → LeafSeriesFractionField m CC) :
    L.pol P (ψ + φ) = L.pol P ψ + L.pol P φ := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [connectionPolynomial_add, connectionPolynomial_add, connectionPolynomial_add, hP, hQ]; abel
  | monomial k c => rw [connectionPolynomial_monomial, connectionPolynomial_monomial, connectionPolynomial_monomial, rowConnection_iterate_add, smul_add]

theorem pol_smulC (P : Polynomial CC) (c : CC) (ψ : Fin R → LeafSeriesFractionField m CC) :
    L.pol P ((ik (C c) : LeafSeriesFractionField m CC) • ψ) = (ik (C c) : LeafSeriesFractionField m CC) • L.pol P ψ := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [connectionPolynomial_add, connectionPolynomial_add, hP, hQ, smul_add]
  | monomial k d => rw [connectionPolynomial_monomial, connectionPolynomial_monomial, rowConnection_iterate_const_smul, smul_comm]

theorem connectionPolynomial_mul (P Q : Polynomial CC) (ψ : Fin R → LeafSeriesFractionField m CC) : L.pol (P * Q) ψ = L.pol P (L.pol Q ψ) := by
  induction P using Polynomial.induction_on' with
  | add P P' hP hP' => rw [add_mul, connectionPolynomial_add, connectionPolynomial_add, hP, hP']
  | monomial a c =>
    induction Q using Polynomial.induction_on' with
    | add Q Q' hQ hQ' => rw [mul_add, connectionPolynomial_add, hQ, hQ', connectionPolynomial_add, pol_add_right]
    | monomial b d =>
      rw [Polynomial.monomial_mul_monomial, connectionPolynomial_monomial, connectionPolynomial_monomial, connectionPolynomial_monomial, rowConnection_iterate_const_smul,
        Function.iterate_add_apply, smul_smul, ← map_mul, ← map_mul]

theorem connectionPolynomial_mem_of_stable (S : Submodule (LeafSeriesFractionField m CC) (Fin R → LeafSeriesFractionField m CC)) (hS : ∀ ψ ∈ S, L.na ψ ∈ S)
    (P : Polynomial CC) {ψ : Fin R → LeafSeriesFractionField m CC} (hψ : ψ ∈ S) : L.pol P ψ ∈ S := by
  have hIt : ∀ k : ℕ, L.na^[k] ψ ∈ S := fun k => by
    induction k with
    | zero => exact hψ
    | succ k ih => rw [Function.iterate_succ_apply']; exact hS _ ih
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [connectionPolynomial_add]; exact S.add_mem hP hQ
  | monomial k c => rw [connectionPolynomial_monomial]; exact S.smul_mem _ (hIt k)

theorem nabla_mem_of_theta_stable (S : Submodule (LeafSeriesFractionField m CC) (Fin R → LeafSeriesFractionField m CC)) (hS : ∀ ψ ∈ S, L.LeafThetaConnection ψ ∈ S)
    {ψ : Fin R → LeafSeriesFractionField m CC} (hψ : ψ ∈ S) : L.na ψ ∈ S := S.smul_mem _ (hS ψ hψ)

end
end AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
