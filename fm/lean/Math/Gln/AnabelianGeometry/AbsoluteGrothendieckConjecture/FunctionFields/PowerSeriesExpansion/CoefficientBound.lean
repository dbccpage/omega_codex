import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PowerSeriesExpansion.AlgebraicPowerSeriesEquation

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open Polynomial
noncomputable section
variable {k : Type} [NormedField k] [IsUltrametricDist k]

def coeffBoundedSubring (K : Subfield k) (r : ℝ) (hr : 1 ≤ r) (N : ℕ) : Subring (PowerSeries k) where
  carrier := {φ | ∀ n < N, PowerSeries.coeff n φ ∈ K ∧ ‖PowerSeries.coeff n φ‖ ≤ r ^ n}
  zero_mem' n _ := by simpa using pow_nonneg (zero_le_one.trans hr) n
  one_mem' n _ := by
    rw [PowerSeries.coeff_one]
    split_ifs
    · exact ⟨one_mem _, by simpa using one_le_pow₀ hr⟩
    · simpa using pow_nonneg (zero_le_one.trans hr) n
  add_mem' ha hb n hn := by
    rw [map_add]
    exact ⟨add_mem (ha n hn).1 (hb n hn).1,
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha n hn).2 (hb n hn).2)⟩
  neg_mem' ha n hn := by
    rw [map_neg, norm_neg]
    exact ⟨neg_mem (ha n hn).1, (ha n hn).2⟩
  mul_mem' ha hb n hn := by
    rw [PowerSeries.coeff_mul]
    refine ⟨sum_mem fun x hx => ?_, IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (pow_nonneg (zero_le_one.trans hr) n) fun x hx => ?_⟩
    · have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      exact mul_mem (ha _ (by omega)).1 (hb _ (by omega)).1
    · have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      rw [norm_mul, ← h, pow_add]
      exact mul_le_mul (ha _ (by omega)).2 (hb _ (by omega)).2 (norm_nonneg _) (pow_nonneg (zero_le_one.trans hr) _)

theorem algebraic_powerSeries_coeff_mem_and_norm_le_pow (φ : PowerSeries k) (A : k[X]) (m : ℕ) (χ : PowerSeries k) (R : k[X][X])
    (h1 : φ = (A : PowerSeries k) + PowerSeries.X ^ m * χ) (h2 : χ = PowerSeries.X * evalAtPowerSeries χ R) :
    ∃ (Z : Finset k) (r : ℝ), 1 ≤ r ∧ ∀ K : Subfield k, (∀ z ∈ Z, z ∈ K) →
      ∀ n : ℕ, PowerSeries.coeff n φ ∈ K ∧ ‖PowerSeries.coeff n φ‖ ≤ r ^ (n + 1) := by
  classical
  let Z : Finset k := insert 1 ((insert A R.coeffs).biUnion coeffs)
  obtain ⟨c, hcZ, hc⟩ := Z.exists_max_image (fun z => ‖z‖) ⟨1, Finset.mem_insert_self _ _⟩
  have hr : 1 ≤ ‖c‖ := by simpa using hc 1 (Finset.mem_insert_self _ _)
  have hc0 : c ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨Z, ‖c‖, hr, fun K hK => ?_⟩
  have hq : ∀ q ∈ insert A R.coeffs, ∀ N, PowerSeries.C c⁻¹ * (q : PowerSeries k) ∈ coeffBoundedSubring K ‖c‖ hr N := by
    intro q hq N n _
    rw [PowerSeries.coeff_C_mul, Polynomial.coeff_coe]
    by_cases h0 : q.coeff n = 0
    · simp [h0]
    have hz : q.coeff n ∈ Z := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨q, hq, coeff_mem_coeffs h0⟩)
    refine ⟨mul_mem (inv_mem (hK c hcZ)) (hK _ hz), le_trans ?_ (one_le_pow₀ hr)⟩
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (by linarith), mul_one]
    exact hc _ hz
  have hsc : ∀ N, ∀ s ∈ coeffBoundedSubring K ‖c‖ hr N, ∀ n < N, PowerSeries.coeff n (PowerSeries.C c * s) ∈ K ∧
      ‖PowerSeries.coeff n (PowerSeries.C c * s)‖ ≤ ‖c‖ ^ (n + 1) := by
    intro N s hs n hn
    rw [PowerSeries.coeff_C_mul, norm_mul, pow_succ']
    exact ⟨mul_mem (hK c hcZ) (hs n hn).1, mul_le_mul_of_nonneg_left (hs n hn).2 (norm_nonneg _)⟩
  have hcc : (PowerSeries.C c : PowerSeries k) * PowerSeries.C c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
  have hχ : ∀ N, χ ∈ coeffBoundedSubring K ‖c‖ hr N := by
    intro N
    induction N with
    | zero => exact fun n hn => absurd hn (Nat.not_lt_zero n)
    | succ N ih =>
      have h3 : PowerSeries.C c⁻¹ * evalAtPowerSeries χ R ∈ coeffBoundedSubring K ‖c‖ hr N := by
        rw [coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
        refine sum_mem fun i hi => ?_
        rw [← mul_assoc]
        exact mul_mem (hq _ (Finset.mem_insert_of_mem (coeff_mem_coeffs (mem_support_iff.mp hi))) N)
          (pow_mem ih _)
      intro n hn
      rw [h2]
      cases n with
      | zero => simp
      | succ n =>
        have h4 := hsc N _ h3 n (by omega)
        rwa [← mul_assoc, hcc, one_mul, ← PowerSeries.coeff_succ_X_mul] at h4
  intro n
  have hX : PowerSeries.X ∈ coeffBoundedSubring K ‖c‖ hr (n + 1) := fun i _ => by
    rw [PowerSeries.coeff_X]
    split_ifs
    · exact ⟨one_mem _, by simpa using one_le_pow₀ hr⟩
    · simp
  have hi : PowerSeries.C c⁻¹ ∈ coeffBoundedSubring K ‖c‖ hr (n + 1) := fun i _ => by
    rw [PowerSeries.coeff_C]
    split_ifs
    · exact ⟨inv_mem (hK c hcZ), by
        rw [norm_inv]; exact (inv_le_one_of_one_le₀ hr).trans (one_le_pow₀ hr)⟩
    · simp
  have h5 := hsc (n + 1) _ (add_mem (hq A (Finset.mem_insert_self _ _) _)
    (mul_mem hi (mul_mem (pow_mem hX m) (hχ _)))) n (Nat.lt_succ_self n)
  rwa [← mul_add, ← mul_assoc, hcc, one_mul, ← h1] at h5
end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
