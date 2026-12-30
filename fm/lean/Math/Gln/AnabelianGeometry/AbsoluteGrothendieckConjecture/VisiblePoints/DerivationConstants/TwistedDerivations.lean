import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.DerivationKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.AlgebraicDensity

noncomputable section
namespace AbsoluteGrothendieck.W80.Ker
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

theorem bounded_twisted_derivation_eq_zero_of_generators {K K' : Type} [NormedField K] [NormedField K'] (s : Set K) (F : Subfield K)
    (hF : (F : Set K) = closure (Subfield.closure s : Set K)) (E ψ ψ' : K → K') (M : ℝ)
    (hadd : ∀ a ∈ F, ∀ b ∈ F, E (a + b) = E a + E b)
    (hmul : ∀ a ∈ F, ∀ b ∈ F, E (a * b) = ψ a * E b + ψ' b * E a)
    (hψ : ∀ a ∈ F, a ≠ 0 → ψ a ≠ 0) (hM : ∀ a ∈ F, ‖E a‖ ≤ M * ‖a‖) (h1 : E 1 = 0)
    (hs : ∀ a ∈ s, E a = 0) : ∀ a ∈ F, E a = 0 := by
  have hle : ∀ a ∈ Subfield.closure s, a ∈ F := fun a ha => by
    have : a ∈ (F : Set K) := by rw [hF]; exact subset_closure ha
    exact this
  have h0 : E 0 = 0 := by
    have := hadd 0 F.zero_mem 0 F.zero_mem
    rw [add_zero] at this
    linear_combination -this
  have hc : ∀ a ∈ Subfield.closure s, E a = 0 := by
    intro a ha
    induction ha using Subfield.closure_induction with
    | mem x hx => exact hs x hx
    | one => exact h1
    | add x y hx hy ix iy => rw [hadd x (hle x hx) y (hle y hy), ix, iy, add_zero]
    | neg x hx ix =>
      have := hadd x (hle x hx) (-x) (F.neg_mem (hle x hx))
      rw [add_neg_cancel, h0, ix, zero_add] at this
      exact this.symm
    | inv x hx ix =>
      by_cases hx0 : x = 0
      · rw [hx0, inv_zero, h0]
      have := hmul x (hle x hx) x⁻¹ (F.inv_mem (hle x hx))
      rw [mul_inv_cancel₀ hx0, h1, ix, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (hψ x (hle x hx) hx0)
    | mul x y hx hy ix iy => rw [hmul x (hle x hx) y (hle y hy), ix, iy]; ring
  intro a ha
  have ha' : a ∈ closure (Subfield.closure s : Set K) := by rw [← hF]; exact ha
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun e he => ?_)
  have hp : 0 < |M| + 1 := by positivity
  obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.1 ha' (e / (|M| + 1)) (by positivity)
  have h2 := hadd (a - b) (F.sub_mem ha (hle b hb)) b (hle b hb)
  rw [sub_add_cancel, hc b hb, add_zero] at h2
  have h3 := hM (a - b) (F.sub_mem ha (hle b hb))
  rw [dist_eq_norm, lt_div_iff₀ hp] at hd
  rw [h2]
  nlinarith [le_abs_self M, norm_nonneg (a - b)]

theorem norm_pow_sub_pow_sub_linear_le {R : Type} [NormedField R] [IsUltrametricDist R] {a b : R} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (n : ℕ) : ‖b ^ n - a ^ n - n * a ^ (n - 1) * (b - a)‖ ≤ ‖b - a‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : b ^ (n + 1) - a ^ (n + 1) - ((n + 1 : ℕ) : R) * a ^ (n + 1 - 1) * (b - a) =
        b * (b ^ n - a ^ n - n * a ^ (n - 1) * (b - a)) + n * a ^ (n - 1) * (b - a) ^ 2 := by
      rcases n with _ | n
      · simp
      · simp only [Nat.add_sub_cancel]; push_cast; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans ih
    · rw [norm_mul, norm_mul, norm_pow, norm_pow]
      refine mul_le_of_le_one_left (by positivity) (mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one R n)
        (by positivity) (pow_le_one₀ (norm_nonneg _) ha))

theorem root_eq_of_norm_sub_lt_norm_derivative {R : Type} [NormedField R] [IsUltrametricDist R] (c : ℕ → R) (s : Finset ℕ)
    (hc : ∀ n, ‖c n‖ ≤ 1) {a b : R} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h1 : ∑ n ∈ s, c n * a ^ n = 0)
    (h2 : ∑ n ∈ s, c n * b ^ n = 0) (h : ‖b - a‖ < ‖∑ n ∈ s, c n * n * a ^ (n - 1)‖) : b = a := by
  by_contra hne
  have hp : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have e : -((∑ n ∈ s, c n * n * a ^ (n - 1)) * (b - a)) =
      ∑ n ∈ s, c n * (b ^ n - a ^ n - n * a ^ (n - 1) * (b - a)) := by
    simp only [mul_sub (c _), Finset.sum_sub_distrib, h1, h2, Finset.sum_mul, mul_assoc]
    ring
  have h3 : ‖∑ n ∈ s, c n * (b ^ n - a ^ n - n * a ^ (n - 1) * (b - a))‖ ≤ ‖b - a‖ ^ 2 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun n _ => by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hc n)).trans (norm_pow_sub_pow_sub_linear_le ha hb n)
  rw [← e, norm_neg, norm_mul] at h3
  nlinarith

theorem isIntegral_and_minpoly_natDegree_le_of_mem_closure {CC : Type} [Field CC] (K : Subfield CC) (x : CC) (Q : Polynomial CC) (h0 : Q ≠ 0)
    (hK : ∀ n, Q.coeff n ∈ K) (hx : Q.eval x = 0) {f : CC} (hf : f ∈ Subfield.closure ((K : Set CC) ∪ {x})) :
    IsIntegral K f ∧ (minpoly K f).natDegree ≤ Q.natDegree := by
  have hl : Q ∈ Polynomial.lifts (algebraMap K CC) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨Q.coeff n, hK n⟩, rfl⟩
  obtain ⟨q, hq⟩ := hl
  replace hq : q.map (algebraMap K CC) = Q := hq
  have hq0 : q ≠ 0 := by rintro rfl; apply h0; rw [← hq, Polynomial.map_zero]
  have hqx : Polynomial.aeval x q = 0 := by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq, hx]
  have hi : IsIntegral K x := isAlgebraic_iff_isIntegral.1 ⟨q, hq0, hqx⟩
  have hf' : f ∈ IntermediateField.adjoin K {x} := by
    have : Subfield.closure ((K : Set CC) ∪ {x}) ≤ (IntermediateField.adjoin K {x}).toSubfield := by
      refine Subfield.closure_le.2 ?_
      rintro a (ha | rfl)
      · exact (IntermediateField.adjoin K {x}).algebraMap_mem ⟨a, ha⟩
      · exact IntermediateField.mem_adjoin_simple_self _ _
    exact this hf
  have := IntermediateField.adjoin.finiteDimensional hi
  refine ⟨(IntermediateField.coe_isIntegral_iff
      (x := (⟨f, hf'⟩ : IntermediateField.adjoin K {x}))).2 (IsIntegral.of_finite _ _), ?_⟩
  have h1 := minpoly.natDegree_le (A := K) (⟨f, hf'⟩ : IntermediateField.adjoin K {x})
  rw [IntermediateField.adjoin.finrank hi, IntermediateField.minpoly_eq] at h1
  have h2 := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K x hq0 hqx)
  rw [← hq, Polynomial.natDegree_map]
  exact h1.trans h2

end AbsoluteGrothendieck.W80.Ker
end
