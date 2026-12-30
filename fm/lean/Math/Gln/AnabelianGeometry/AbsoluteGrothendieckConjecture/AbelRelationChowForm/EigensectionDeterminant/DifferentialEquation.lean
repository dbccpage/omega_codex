import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.EigensectionDeterminant.Statement

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
open PowerSeries
noncomputable section

theorem regularSingularOde_coeff_key {K : Type} [Field K] (aa y : PowerSeries K) (R : ℕ) (c : K)
    (hs : solvesRegularSingularOde aa R c y) (n : ℕ) (hn : ∀ j < n, coeff j y = 0) :
    ((n : K) + constantCoeff aa - R) * coeff n y = 0 := by
  have e := congrArg (coeff n) hs
  have hm : coeff n (aa * y) = constantCoeff aa * coeff n y := by
    rw [coeff_mul, Finset.sum_eq_single (0, n)]
    · rw [coeff_zero_eq_constantCoeff_apply]
    · rintro ⟨a, b⟩ hq hne
      obtain hq' : a + b = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have h2 : b < n := by
        by_contra hb
        apply hne
        simp only [Prod.mk.injEq]
        constructor <;> omega
      rw [hn b h2, mul_zero]
    · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add n)) h
  rw [map_add, hm, add_mul, map_add, coeff_C_mul, mul_assoc, coeff_C_mul] at e
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, coeff_zero_X_mul] at e
    push_cast
    linear_combination e
  | succ m =>
    rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative, hn m (by omega)] at e
    push_cast
    linear_combination e

theorem ode_solution_order : odeSolutionOrder := by
  intro K _ _ aa y R c hs
  have huniq : ∀ k : ℕ, (k : K) + constantCoeff aa = R → coeff k y = 0 → y = 0 := by
    intro k hk hy
    have h : ∀ n, ∀ j < n, coeff j y = 0 := by
      intro n
      induction n with
      | zero => intro j hj; omega
      | succ n ih =>
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | h1
        · exact ih j h1
        · subst h1
          by_cases hjk : j = k
          · rw [hjk]; exact hy
          · have h2 := regularSingularOde_coeff_key aa y R c hs j ih
            have h3 : (j : K) + constantCoeff aa - R ≠ 0 := by
              intro h0
              apply hjk
              exact_mod_cast (show (j : K) = k by linear_combination h0 - hk)
            exact (mul_eq_zero.1 h2).resolve_left h3
    ext n
    rw [map_zero]
    exact h (n + 1) n (Nat.lt_succ_self n)
  refine ⟨fun hy => ?_, huniq⟩
  classical
  have hex : ∃ n, coeff n y ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (PowerSeries.ext fun n => by rw [h n, map_zero])
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun n hn => ?_⟩
  · have h2 := regularSingularOde_coeff_key aa y R c hs (Nat.find hex) fun j hj => by
      have := Nat.find_min hex hj
      push Not at this
      exact this
    have h3 := (mul_eq_zero.1 h2).resolve_right (Nat.find_spec hex)
    linear_combination h3
  · have := Nat.find_min hex hn
    push Not at this
    exact this

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
