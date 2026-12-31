import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.CurveStatements

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1 Filter Topology

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E]

theorem ac_inc_coeff (y : WittVectorUnitBall p E) (n : ℕ) :
    (inc p E y).coeff n = ((y.coeff n : ultrametricClosedUnitBallSubring E) : E) := by
  simp [inc, WittVector.map_coeff]

theorem ac_mu_eq (T : Tilt p K E) (j : ℕ) :
    T.mu j = WittVector.teichmuller p (T.eps j : E) - 1 := by
  rw [Tilt.mu, inc, map_sub, map_one, WittVector.map_teichmuller]
  rfl

theorem ac_mu_coeff_le (T : Tilt p K E) (j n : ℕ) : ‖(T.mu j).coeff n‖ ≤ 1 := by
  rw [Tilt.mu, ac_inc_coeff]
  exact (((WittVector.teichmuller p (T.eps j) - 1 : WittVectorUnitBall p E)).coeff n).2

theorem ac_mu_coeff0 (T : Tilt p K E) (j : ℕ) : (T.mu j).coeff 0 = (T.eps j : E) - 1 := by
  rw [ac_mu_eq]
  have h : (WittVector.constantCoeff (p := p) (R := E))
      (WittVector.teichmuller p (T.eps j : E) - 1) = (T.eps j : E) - 1 := by
    rw [map_sub, map_one]
    simp [WittVector.constantCoeff, WittVector.teichmuller_coeff_zero]
  exact h

theorem ac_eps_pow (T : Tilt p K E) (j k : ℕ) : T.eps (j + k) ^ (p ^ k) = T.eps j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_mul, ← Nat.add_assoc, T.eps_pow (j + k), ih]

theorem ac_eps_ne_one (T : Tilt p K E) [CharP E p] (j : ℕ) : (T.eps j : E) ≠ 1 := by
  have h1 : (T.eps 1 : E) ≠ 1 := by
    intro h
    apply T.eps_one
    rw [h, map_one]
  intro hj
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    apply h1
    have e : (T.eps 1 : E) ^ p = (T.eps 0 : E) := by rw [← T.eps_pow 0]; push_cast; rfl
    rw [hj] at e
    exact frobenius_inj E p (by rw [frobenius_def, frobenius_def, e, one_pow])
  · apply h1
    have e := ac_eps_pow T 1 (j - 1)
    rw [show 1 + (j - 1) = j by omega] at e
    rw [← e]
    push_cast
    rw [hj, one_pow]

theorem ac_eps_norm (T : Tilt p K E) [CharP E p] (j : ℕ) :
    ‖(T.eps j : E) - 1‖ ^ (p ^ j) = ‖(T.eps 0 : E) - 1‖ := by
  rw [← norm_pow, sub_pow_char_pow, one_pow]
  congr 2
  have e := ac_eps_pow T 0 j
  rw [Nat.zero_add] at e
  rw [← e]
  push_cast
  rfl

theorem ac_mu_tendsto (T : Tilt p K E) [CharP E p] :
    Tendsto (fun j : ℕ => ‖(T.mu j).coeff 0‖) atTop (𝓝 1) := by
  set a : ℝ := ‖(T.eps 0 : E) - 1‖ with ha
  have ha0 : 0 < a := norm_pos_iff.2 (sub_ne_zero.2 (ac_eps_ne_one T 0))
  have he : ∀ j : ℕ, ‖(T.mu j).coeff 0‖ = a ^ (((p ^ j : ℕ) : ℝ))⁻¹ := by
    intro j
    rw [ac_mu_coeff0, ha, ← ac_eps_norm T j]
    exact (Real.pow_rpow_inv_natCast (norm_nonneg _) (pow_ne_zero _ hp.out.ne_zero)).symm
  simp_rw [he]
  have h1 : Tendsto (fun j : ℕ => (((p ^ j : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    by
      have h0 : Tendsto (fun j : ℕ => (p : ℝ) ^ j) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.out.one_lt)
      have h3 := tendsto_inv_atTop_zero.comp h0
      simp only [Nat.cast_pow]
      exact h3
  have h2 := ((Real.continuousAt_const_rpow ha0.ne').tendsto).comp h1
  rw [Real.rpow_zero] at h2
  exact h2

theorem ac_mu_frob (T : Tilt p K E) [CharP E p] (j : ℕ) :
    WittVector.frobenius (T.mu (j + 1)) = T.mu j := by
  rw [ac_mu_eq, ac_mu_eq, WittVector.frobenius_eq_map_frobenius, map_sub, map_one,
    WittVector.map_teichmuller, frobenius_def]
  congr 2
  rw [← T.eps_pow j]
  push_cast
  rfl

end

end AbsoluteGrothendieck.TiltCurvesLeaf
