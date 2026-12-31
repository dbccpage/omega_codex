import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBounds.FlowSeries

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.X2
open Finset
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC]

section
variable (L : Subfield CC) (D : CC → CC) (hDL : ∀ a ∈ L, D a ∈ L)
  (hadd : ∀ a ∈ L, ∀ b ∈ L, D (a + b) = D a + D b)
  (hmul : ∀ a ∈ L, ∀ b ∈ L, D (a * b) = a * D b + b * D a)
  (t : CC) (hS : ∀ y ∈ L, Summable (fun n => ‖x2_ser D t y n‖))
include hDL hadd hS

theorem x2_phi_add (a : CC) (ha : a ∈ L) (b : CC) (hb : b ∈ L) :
    x2_phi D t (a + b) = x2_phi D t a + x2_phi D t b := by
  unfold x2_phi
  rw [← (hS a ha).of_norm.tsum_add (hS b hb).of_norm]
  congr 1; funext n
  unfold x2_ser
  rw [x2_iter_add L D hDL hadd n a ha b hb]; ring

omit hDL hS in
theorem x2_phi_zero : x2_phi D t 0 = 0 := by
  unfold x2_phi x2_ser
  simp [x2_iter_zero L D hadd]

include hmul
theorem x2_ser_mul (a : CC) (ha : a ∈ L) (b : CC) (hb : b ∈ L) (n : ℕ) :
    x2_ser D t (a * b) n = ∑ ij ∈ antidiagonal n, x2_ser D t a ij.1 * x2_ser D t b ij.2 := by
  unfold x2_ser
  rw [x2_iter_mul L D hDL hadd hmul n a ha b hb, mul_sum, sum_div]
  refine sum_congr rfl fun ij hij => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hij
  subst hij
  have h1 := Nat.add_choose_mul_factorial_mul_factorial ij.1 ij.2
  rw [← Nat.choose_symm_add] at h1
  have h2 : ((ij.1 + ij.2).factorial : CC) = ((ij.1 + ij.2).choose ij.1 : CC) * (ij.1.factorial : CC) *
      (ij.2.factorial : CC) := by exact_mod_cast h1.symm
  have e1 : (ij.1.factorial : CC) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have e2 : (ij.2.factorial : CC) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have e3 : ((ij.1 + ij.2).choose ij.1 : CC) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  rw [h2, nsmul_eq_mul, pow_add]
  field_simp

theorem x2_phi_mul (a : CC) (ha : a ∈ L) (b : CC) (hb : b ∈ L) :
    x2_phi D t (a * b) = x2_phi D t a * x2_phi D t b := by
  unfold x2_phi
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hS a ha) (hS b hb)]
  congr 1; funext n
  exact x2_ser_mul L D hDL hadd hmul t hS a ha b hb n

omit hDL hS in
theorem x2_phi_one : x2_phi D t 1 = 1 := by
  unfold x2_phi
  rw [tsum_eq_single 0]
  · simp [x2_ser]
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    unfold x2_ser
    rw [Function.iterate_succ_apply, x2_D_one L D hadd hmul, x2_iter_zero L D hadd]; simp

theorem x2_phi_pow (z : CC) (hz : z ∈ L) (i : ℕ) : x2_phi D t (z ^ i) = x2_phi D t z ^ i := by
  induction i with
  | zero => simpa using x2_phi_one L D hadd hmul t
  | succ i ih =>
    rw [pow_succ, x2_phi_mul L D hDL hadd hmul t hS _ (L.pow_mem hz i) _ hz, ih, pow_succ]

theorem x2_phi_poly (z : CC) (hz : z ∈ L) (c : ℕ → CC) (hc : ∀ i, c i ∈ L) (s : Finset ℕ) :
    x2_phi D t (∑ i ∈ s, c i * z ^ i) = ∑ i ∈ s, x2_phi D t (c i) * x2_phi D t z ^ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using x2_phi_zero L D hadd t
  | insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj, x2_phi_add L D hDL hadd t hS _ (L.mul_mem (hc j) (L.pow_mem hz j)) _
      (L.sum_mem fun i _ => L.mul_mem (hc i) (L.pow_mem hz i)), ih,
      x2_phi_mul L D hDL hadd hmul t hS _ (hc j) _ (L.pow_mem hz j), x2_phi_pow L D hDL hadd hmul t hS z hz]
end

theorem x2_phi_K {p : ℕ} (hp : p.Prime) (hpK : ‖(p : CC)‖ = (p : ℝ)⁻¹) (D : CC → CC) (t b : CC)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (hρ : ‖t‖ * Λ * p ≤ 1) (hb : ∀ n : ℕ, ‖D^[n] b‖ ≤ Λ ^ n * ‖b‖) :
    ‖x2_phi D t b‖ ≤ ‖b‖ := by
  unfold x2_phi
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg b) fun n => ?_
  have h := x2_ser_bd hp hpK D t b Λ ‖b‖ (fun n => by rw [mul_comm]; exact hb n) n
  have hp0 : (0 : ℝ) ≤ p := by exact_mod_cast hp.pos.le
  exact h.trans (mul_le_of_le_one_right (norm_nonneg b) (pow_le_one₀ (by positivity) hρ))

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.X2
