import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafCocycles
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.PartialDerivatives

namespace AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
open AbsoluteGrothendieck.T0 MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ}

theorem fractionCoord_eq_X_zero : sK m CC = ik (X 0) := rfl
theorem sK_ne : sK m CC ≠ 0 := toFraction_ne_zero fun h0 => by
  have := congrArg (pderiv (R := CC) (0 : Fin (m + 1))) h0
  rw [pderiv_X_self, map_zero] at this
  exact one_ne_zero this

theorem fractionEuler_pow_succ (w : Fin (m + 1) → ℤ) (x : LeafSeriesFractionField m CC) (n : ℕ) :
    EulerDerivationFractionField w (x ^ (n + 1)) = ((n + 1 : ℕ) : LeafSeriesFractionField m CC) * x ^ n * EulerDerivationFractionField w x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, fractionEuler_mul, ih]
    push_cast
    ring

theorem fractionEuler_sK_pow (w : Fin (m + 1) → ℤ) (hw : w 0 = 1) (n : ℕ) :
    EulerDerivationFractionField w (sK m CC ^ n) = (n : LeafSeriesFractionField m CC) * sK m CC ^ n := by
  cases n with
  | zero => simp [fractionEuler_one]
  | succ k => rw [fractionEuler_pow_succ, fractionEuler_sK w hw]; ring

theorem fractionEuler_C (w : Fin (m + 1) → ℤ) (c : CC) : EulerDerivationFractionField w (ik (C c) : LeafSeriesFractionField m CC) = 0 := by
  rw [fractionEuler_toFraction, seriesEuler_C, map_zero]

theorem fractionEuler_div (w : Fin (m + 1) → ℤ) (x y : LeafSeriesFractionField m CC) :
    EulerDerivationFractionField w (x / y) = (EulerDerivationFractionField w x * y - x * EulerDerivationFractionField w y) / y ^ 2 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [fractionEuler_zero]
  rw [div_eq_mul_inv, fractionEuler_mul, fractionEuler_inv]
  field_simp
  ring

theorem fractionEuler_comm_of_extends_twist (w : Fin (m + 1) → ℤ) (γ : CC →+* CC) (u : Fin (m + 1) → CC) (γK : LeafSeriesFractionField m CC →+* LeafSeriesFractionField m CC)
    (hγ : ∀ g, γK (ik g) = ik (tw γ u g)) (x : LeafSeriesFractionField m CC) : γK (EulerDerivationFractionField w x) = EulerDerivationFractionField w (γK x) := by
  obtain ⟨a, s, hs, hx⟩ := exists_ne_zero_mul_eq_of_fractionField x
  rw [← eq_div_iff (toFraction_ne_zero hs)] at hx
  subst hx
  simp only [map_div₀, fractionEuler_div, fractionEuler_toFraction, map_sub, map_mul, map_pow, hγ, twist_seriesEuler_comm]

variable (L : LeafModule₂ p CC m h R f)

theorem sK_smul_nabla_eq_theta (ψ : Fin R → LeafSeriesFractionField m CC) : sK m CC • L.na ψ = L.LeafThetaConnection ψ := by
  rw [LeafModule₂.na, smul_smul, mul_inv_cancel₀ sK_ne, one_smul]

theorem nabla_smul_leibniz (x : LeafSeriesFractionField m CC) (ψ : Fin R → LeafSeriesFractionField m CC) :
    L.na (x • ψ) = ((sK m CC)⁻¹ * EulerDerivationFractionField L.w x) • ψ + x • L.na ψ := by
  rw [LeafModule₂.na, LeafModule₂.na, rowTheta_smul, smul_add, smul_smul, smul_comm x]

theorem nabla_row_sub (ψ φ : Fin R → LeafSeriesFractionField m CC) : L.na (ψ - φ) = L.na ψ - L.na φ := by
  simp only [LeafModule₂.na, rowTheta_sub, smul_sub]

theorem rowTheta_expSeries_smul [CharZero CC] (y : Fin (m + 1) → CC) (ψ : Fin R → LeafSeriesFractionField m CC) :
    L.LeafThetaConnection ((ik (ex y) : LeafSeriesFractionField m CC) • ψ) = (ik (ex y) : LeafSeriesFractionField m CC) •
      (L.LeafThetaConnection ψ + (ik (∑ i, C ((L.w i : CC) * y i) * X i) : LeafSeriesFractionField m CC) • ψ) := by
  rw [rowTheta_smul, fractionEuler_toFraction, euler_exponential, map_mul, smul_add, smul_smul, add_comm, mul_comm]

theorem connectionPolynomial_zero (ψ : Fin R → LeafSeriesFractionField m CC) : L.pol 0 ψ = 0 := by simp [LeafModule₂.pol]

theorem pol_zero_right (P : Polynomial CC) : L.pol P 0 = 0 := by
  simpa using pol_smulC L P 0 0

theorem pol_neg_right (P : Polynomial CC) (ψ : Fin R → LeafSeriesFractionField m CC) : L.pol P (-ψ) = -L.pol P ψ := by
  simpa using pol_smulC L P (-1) ψ

theorem pol_sub_right (P : Polynomial CC) (ψ φ : Fin R → LeafSeriesFractionField m CC) :
    L.pol P (ψ - φ) = L.pol P ψ - L.pol P φ := by
  rw [sub_eq_add_neg, pol_add_right, pol_neg_right, sub_eq_add_neg]

theorem pol_C_mul (c : CC) (P : Polynomial CC) (ψ : Fin R → LeafSeriesFractionField m CC) :
    L.pol (Polynomial.C c * P) ψ = (ik (C c) : LeafSeriesFractionField m CC) • L.pol P ψ := by
  rw [connectionPolynomial_mul, connectionPolynomial_C]

theorem connectionPolynomial_neg (P : Polynomial CC) (ψ : Fin R → LeafSeriesFractionField m CC) : L.pol (-P) ψ = -L.pol P ψ := by
  simpa using pol_C_mul L (-1) P ψ

theorem connectionPolynomial_sub (P Q : Polynomial CC) (ψ : Fin R → LeafSeriesFractionField m CC) : L.pol (P - Q) ψ = L.pol P ψ - L.pol Q ψ := by
  rw [sub_eq_add_neg, connectionPolynomial_add, connectionPolynomial_neg, sub_eq_add_neg]

theorem connectionPolynomial_sum {ι : Type} (s : Finset ι) (P : ι → Polynomial CC) (ψ : Fin R → LeafSeriesFractionField m CC) :
    L.pol (∑ j ∈ s, P j) ψ = ∑ j ∈ s, L.pol (P j) ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using connectionPolynomial_zero L ψ
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, connectionPolynomial_add, ih]

theorem pol_sum_right {ι : Type} (s : Finset ι) (P : Polynomial CC) (ψ : ι → Fin R → LeafSeriesFractionField m CC) :
    L.pol P (∑ j ∈ s, ψ j) = ∑ j ∈ s, L.pol P (ψ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pol_zero_right L P
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pol_add_right, ih]

theorem pol_comm (P Q : Polynomial CC) (ψ : Fin R → LeafSeriesFractionField m CC) :
    L.pol P (L.pol Q ψ) = L.pol Q (L.pol P ψ) := by
  rw [← connectionPolynomial_mul, mul_comm, connectionPolynomial_mul]

theorem pol_X_sub_C (γ : CC) (ψ : Fin R → LeafSeriesFractionField m CC) :
    L.pol (Polynomial.X - Polynomial.C γ) ψ = L.na ψ - (ik (C γ) : LeafSeriesFractionField m CC) • ψ := by
  rw [connectionPolynomial_sub, connectionPolynomial_X, connectionPolynomial_C]

theorem connectionPolynomial_pow (P : Polynomial CC) (k : ℕ) (ψ : Fin R → LeafSeriesFractionField m CC) : L.pol (P ^ k) ψ = (L.pol P)^[k] ψ := by
  induction k with
  | zero => rw [pow_zero, connectionPolynomial_one]; rfl
  | succ k ih => rw [pow_succ', connectionPolynomial_mul, ih, Function.iterate_succ_apply']

end
end AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
