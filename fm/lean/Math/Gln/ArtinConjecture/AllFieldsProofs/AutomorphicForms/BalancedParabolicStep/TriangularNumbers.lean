import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.DegreeCountStatements
set_option autoImplicit false
noncomputable section

namespace ArtinAllFieldsLemmas.TriangularNumberIdentity

theorem tri_add (a b : ℕ) : (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
  obtain ⟨u, hu⟩ := Nat.even_mul_pred_self a
  obtain ⟨v, hv⟩ := Nat.even_mul_pred_self b
  have h : (a + b) * (a + b - 1) = a * (a - 1) + b * (b - 1) + 2 * (a * b) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [show 1 + a' + (1 + b') - 1 = 1 + a' + b' by omega, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    ring
  rw [h, hu, hv]
  omega

theorem triangular_degree_identity_nat (d a b : ℕ) (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    d * (a * (a - 1) / 2) + (d * a - 1) + (d * (b * (b - 1) / 2) + (d * b - 1)) + d * a * b + 1 =
      d * ((a + b) * (a + b - 1) / 2) + (d * (a + b) - 1) := by
  rw [tri_add a b, Nat.mul_add, Nat.mul_add, Nat.mul_add, mul_assoc d a b]
  have h1 : 0 < d * a := Nat.mul_pos hd ha
  have h2 : 0 < d * b := Nat.mul_pos hd hb
  omega

end ArtinAllFieldsLemmas.TriangularNumberIdentity

theorem ArtinAllFieldsProofs.P3_11.arJ_holds : ArtinAllFieldsProofs.P3_11.ArJ := by
  unfold ArtinAllFieldsProofs.P3_11.ArJ
  intro E _ hd a b ha hb
  unfold AutomorphicCohomology.cohomologyBottomDegree AutomorphicCohomology.lz
  exact ArtinAllFieldsLemmas.TriangularNumberIdentity.triangular_degree_identity_nat _ a b hd ha hb
