import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBounds.MinimalPolynomialBounds

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.X2
open Finset Polynomial AbsoluteGrothendieck.GaussFields.HyodoTheorem
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC]
  [IsAlgClosed CC]

theorem x2_phi_le {p : ℕ} [Fact p.Prime] (K L : Subfield CC) (D : CC → CC) (Λ : ℝ)
    (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (hKL : K ≤ L) (hKc : IsClosed (K : Set CC))
    (hdK : closure {s : CC | isAlgebraicOverSubfield K s} = Set.univ) (hLa : ∀ z ∈ L, isAlgebraicOverSubfield K z)
    (hDL : ∀ a ∈ L, D a ∈ L) (hadd : ∀ a ∈ L, ∀ b ∈ L, D (a + b) = D a + D b)
    (hmul : ∀ a ∈ L, ∀ b ∈ L, D (a * b) = a * D b + b * D a) (hΛ : 0 < Λ)
    (hK : ∀ a ∈ K, ∀ n : ℕ, ‖D^[n] a‖ ≤ Λ ^ n * ‖a‖)
    (hLb : ∀ z ∈ L, ∃ C : ℝ, ∀ n : ℕ, ‖D^[n] z‖ ≤ C * Λ ^ n)
    (t : CC) (hρ : ‖t‖ * Λ * p < 1) (z : CC) (hz : z ∈ L) : ‖x2_phi D t z‖ ≤ ‖z‖ := by
  have hpp : p.Prime := Fact.out
  have hS : ∀ y ∈ L, Summable (fun n => ‖x2_ser D t y n‖) := fun y hy => by
    obtain ⟨C, hC⟩ := hLb y hy
    exact summable_norm_flowSeries hpp hp D t y Λ C hΛ.le hρ hC
  obtain ⟨d, c, hcK, heq, hcb⟩ := x2_minpoly (p := p) K hp hKc hdK z (hLa z hz)
  have hcL : ∀ i, c i ∈ L := fun i => hKL (hcK i)
  have h0 := congrArg (x2_phi D t) heq
  rw [x2_phi_add L D hDL hadd t hS _ (L.pow_mem hz d) _
      (L.sum_mem fun i _ => L.mul_mem (hcL i) (L.pow_mem hz i)),
    x2_phi_pow L D hDL hadd hmul t hS z hz, x2_phi_poly L D hDL hadd hmul t hS z hz c hcL,
    x2_phi_zero L D hadd t] at h0
  refine x2_root_bd d (fun i => x2_phi D t (c i)) _ ‖z‖ (norm_nonneg z) h0 fun i hi => ?_
  exact (x2_phi_K hpp hp D t (c i) Λ hΛ.le hρ.le (hK _ (hcK i))).trans (hcb i hi)

theorem geom_sum_eq_natCast_of_eq_one (m : ℕ) (ζ : CC) (n : ℕ) (h : ζ ^ n * ζ⁻¹ = 1) :
    ∑ j ∈ range m, (ζ ^ n * ζ⁻¹) ^ j = (m : CC) := by
  simp [h]

theorem geom_sum_eq_zero_of_isPrimitiveRoot (m : ℕ) (ζ : CC) (hζ : IsPrimitiveRoot ζ m) (n : ℕ) (h : ζ ^ n * ζ⁻¹ ≠ 1) :
    ∑ j ∈ range m, (ζ ^ n * ζ⁻¹) ^ j = 0 := by
  rw [geom_sum_eq h, mul_pow, ← pow_mul, mul_comm n m, pow_mul, hζ.pow_eq_one, one_pow, inv_pow,
    hζ.pow_eq_one, inv_one, mul_one, sub_self, zero_div]

theorem x2_big (m : ℕ) (hm : 2 ≤ m) (ζ : CC) (hζ : IsPrimitiveRoot ζ m) (n : ℕ) (hn : n ≠ 1)
    (h : ζ ^ n * ζ⁻¹ = 1) : m + 1 ≤ n := by
  have hz0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h1 : ζ ^ n = ζ ^ 1 := by rw [pow_one]; exact (mul_inv_eq_one₀ hz0).mp h
  have h3 := Nat.div_add_mod n m
  have h5 : ζ ^ n = ζ ^ (n % m) := by
    conv_lhs => rw [← h3]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have h2 : n % m = 1 := hζ.pow_inj (Nat.mod_lt _ (by omega)) (by omega) (h5.symm.trans h1)
  rcases Nat.eq_zero_or_pos (n / m) with h4 | h4
  · rw [h4, h2] at h3; omega
  · have := Nat.le_mul_of_pos_right m h4
    omega

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.X2
