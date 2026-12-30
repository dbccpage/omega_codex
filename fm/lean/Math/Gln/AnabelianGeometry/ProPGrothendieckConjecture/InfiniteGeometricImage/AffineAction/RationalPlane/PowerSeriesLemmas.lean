import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalLineStatements

noncomputable section
namespace ProPGrothendieck.SO.A
open PowerSeries
section
variable {K : Type} [Field K]
theorem tr_fac {f : K⟦X⟧} (h : f ≠ 0) : ∃ (m : ℕ) (u : K⟦X⟧), constantCoeff u ≠ 0 ∧ f = X ^ m * u :=
  ⟨_, _, fun e => h (constantCoeff_divXPowOrder_eq_zero_iff.1 e), X_pow_order_mul_divXPowOrder.symm⟩
theorem X_mul_derivative_eq (l : ℕ) (v : K⟦X⟧) : X * PowerSeries.derivative (R := K) (X ^ l * v) = X ^ l * ((l : K⟦X⟧) * v + X * PowerSeries.derivative (R := K) v) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', mul_assoc, Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, mul_add, ih]
    push_cast
    ring
theorem of_wronskian_eq_zero [CharZero K] {g h : K⟦X⟧} (g0 : g ≠ 0) (e : PowerSeries.derivative (R := K) h * g = h * PowerSeries.derivative (R := K) g) : ∃ c : K, h = c • g := by
  obtain ⟨m, g1, hg1, rfl⟩ := tr_fac g0
  by_contra hc
  push Not at hc
  obtain ⟨l, u1, hu1, hu⟩ := tr_fac (sub_ne_zero.2 (hc (coeff m h / constantCoeff g1)))
  have lm : l ≠ m := by
    rintro rfl
    have := congrArg (coeff l) hu
    simp only [map_sub, coeff_smul, coeff_X_pow_mul', le_refl, if_true, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, smul_eq_mul, div_mul_cancel₀ _ hg1, sub_self] at this
    exact hu1 this.symm
  have e' : X * PowerSeries.derivative (R := K) (X ^ l * u1) * (X ^ m * g1) = X ^ l * u1 * (X * PowerSeries.derivative (R := K) (X ^ m * g1)) := by
    rw [← hu, map_sub, Derivation.map_smul]
    simp only [smul_eq_C_mul]
    linear_combination X * e
  rw [X_mul_derivative_eq, X_mul_derivative_eq] at e'
  have e2 : X ^ (l + m) * (((l : K⟦X⟧) * u1 + X * PowerSeries.derivative (R := K) u1) * g1 - u1 * ((m : K⟦X⟧) * g1 + X * PowerSeries.derivative (R := K) g1)) = 0 := by
    linear_combination e'
  have e3 := congrArg constantCoeff ((mul_eq_zero.1 e2).resolve_left (pow_ne_zero _ X_ne_zero))
  simp only [map_sub, map_mul, map_add, map_natCast, constantCoeff_X, zero_mul, add_zero, map_zero] at e3
  have e4 : ((l : K) - m) * (constantCoeff u1 * constantCoeff g1) = 0 := by linear_combination e3
  exact (mul_ne_zero (sub_ne_zero.2 (Nat.cast_injective.ne lm)) (mul_ne_zero hu1 hg1)) e4
theorem derivative_finite_sum_eq (a : ℕ → K⟦X⟧) (N : ℕ) : PowerSeries.derivative (R := K) (∑ i ∈ Finset.range (N + 1), a i * X ^ i) =
    ∑ i ∈ Finset.range (N + 1), PowerSeries.derivative (R := K) (a i) * X ^ i + ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : K⟦X⟧) * a (i + 1) * X ^ i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, map_add, ih, Finset.sum_range_succ (fun i => PowerSeries.derivative (R := K) (a i) * X ^ i) (N + 1),
      Finset.sum_range_succ (fun i => ((i + 1 : ℕ) : K⟦X⟧) * a (i + 1) * X ^ i) N, Derivation.leibniz, Derivation.leibniz_pow, derivative_X]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_one]
    ring
theorem tr_alg [CharZero K] (A : Subalgebra K K⟦X⟧) (hD : ∀ g ∈ A, PowerSeries.derivative (R := K) g ∈ A) (hX : ∀ g ∈ A, X * g ∈ A → g = 0) : Transcendental A (X : K⟦X⟧) := by
  have key : ∀ (n : ℕ) (a : ℕ → K⟦X⟧), (∀ i, a i ∈ A) → ∑ i ∈ Finset.range (n + 1), a i * X ^ i = 0 → ∀ i ≤ n, a i = 0 := by
    intro n
    induction n with
    | zero =>
      intro a _ h i hi
      simpa [Nat.le_zero.1 hi] using h
    | succ n ih =>
      intro a ha h
      have g0 : a (n + 1) = 0 := by
        by_contra g0
        have h' := congrArg (PowerSeries.derivative (R := K)) h
        rw [derivative_finite_sum_eq, map_zero, Finset.sum_range_succ] at h'
        rw [Finset.sum_range_succ] at h
        have hb := ih (fun i => a (n + 1) * PowerSeries.derivative (R := K) (a i) + ((i + 1 : ℕ) : K⟦X⟧) * (a (n + 1) * a (i + 1)) - PowerSeries.derivative (R := K) (a (n + 1)) * a i)
          (fun i => A.sub_mem (A.add_mem (A.mul_mem (ha _) (hD _ (ha _))) (A.mul_mem (natCast_mem _ _) (A.mul_mem (ha _) (ha _)))) (A.mul_mem (hD _ (ha _)) (ha _))) (by
            have : ∑ i ∈ Finset.range (n + 1), (a (n + 1) * PowerSeries.derivative (R := K) (a i) + ((i + 1 : ℕ) : K⟦X⟧) * (a (n + 1) * a (i + 1)) - PowerSeries.derivative (R := K) (a (n + 1)) * a i) * X ^ i =
                a (n + 1) * (∑ i ∈ Finset.range (n + 1), PowerSeries.derivative (R := K) (a i) * X ^ i + ∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) : K⟦X⟧) * a (i + 1) * X ^ i) - PowerSeries.derivative (R := K) (a (n + 1)) * ∑ i ∈ Finset.range (n + 1), a i * X ^ i := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ => by ring
            rw [this]
            linear_combination a (n + 1) * h' - PowerSeries.derivative (R := K) (a (n + 1)) * h) n le_rfl
        obtain ⟨c, hc⟩ := of_wronskian_eq_zero (h := a n + ((n + 1 : ℕ) : K⟦X⟧) * (X * a (n + 1))) g0 (by
          rw [map_add, Derivation.leibniz, Derivation.map_natCast, Derivation.leibniz, derivative_X]
          simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
          linear_combination hb)
        have := hX (((n + 1 : ℕ) : K) • a (n + 1)) (A.smul_mem (ha _) _) (by
          have e : X * (((n + 1 : ℕ) : K) • a (n + 1)) = c • a (n + 1) - a n := by
            rw [← hc, smul_eq_C_mul, map_natCast]
            ring
          rw [e]
          exact A.sub_mem (A.smul_mem (ha _) _) (ha _))
        exact g0 ((smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 n.succ_ne_zero))
      intro i hi
      rcases Nat.lt_or_ge n i with l | l
      · rwa [le_antisymm hi l]
      · exact ih a ha (by simpa [Finset.sum_range_succ _ (n + 1), g0] using h) i l
  rintro ⟨P, P0, hP⟩
  rw [Polynomial.aeval_eq_sum_range] at hP
  refine P0 (Polynomial.ext fun i => ?_)
  rcases Nat.lt_or_ge P.natDegree i with l | l
  · simpa using Polynomial.coeff_eq_zero_of_natDegree_lt l
  · exact Subtype.ext (key P.natDegree (fun i => (P.coeff i : K⟦X⟧)) (fun i => (P.coeff i).2) (by simpa [Subalgebra.smul_def] using hP) i l)
end
end ProPGrothendieck.SO.A
