import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.ArtinHasse.FormalExponential

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open PowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]

variable (p) in
def b5_L (y : K) (m : ℕ) : PowerSeries K :=
  (rescale y (lg p fun _ : ℕ => (1 : K))).subst (X ^ m : PowerSeries K)

theorem constantCoeff_logSeries_one : constantCoeff (lg p fun _ : ℕ => (1 : K)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, lg, coeff_mk]
  simp

theorem b5_L_coeff (y : K) {m : ℕ} (hm : m ≠ 0) (N : ℕ) :
    coeff N (b5_L p y m) = if m ∣ N then (if N / m = p ^ Nat.log p (N / m) then
      y ^ (N / m) / (p : K) ^ Nat.log p (N / m) else 0) else 0 := by
  rw [b5_L, coeff_subst_X_pow hm]
  split_ifs with h1 h2
  · rw [Algebra.algebraMap_self, RingHom.id_apply, coeff_rescale, lg, coeff_mk, if_pos h2]
    ring
  · rw [Algebra.algebraMap_self, RingHom.id_apply, coeff_rescale, lg, coeff_mk, if_neg h2,
      mul_zero]
  · rfl

theorem b5_L_const (y : K) {m : ℕ} (hm : m ≠ 0) : constantCoeff (b5_L p y m) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, b5_L_coeff y hm]
  simp

theorem b5_L_low (y : K) {m : ℕ} (hm : m ≠ 0) (k : ℕ) (hk : k < m) : coeff k (b5_L p y m) = 0 := by
  rw [b5_L_coeff y hm]
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0; simp
  · rw [if_neg]
    exact fun hd => absurd (Nat.le_of_dvd hpos hd) (by omega)

theorem b5_L_lead (y : K) {m : ℕ} (hm : m ≠ 0) : coeff m (b5_L p y m) = y := by
  rw [b5_L_coeff y hm, if_pos dvd_rfl, Nat.div_self (Nat.pos_of_ne_zero hm)]
  simp

section Int

variable [IsUltrametricDist K]

theorem hasIntegralCoeffs_of_mul_eq_one {f g : PowerSeries K} (hf : HasIntegralCoeffs₄ f) (h1 : constantCoeff f = 1)
    (hfg : f * g = 1) : HasIntegralCoeffs₄ g := by
  intro N
  set u : PowerSeries K := 1 - f with hu
  have hu0 : X ∣ u := by
    rw [X_dvd_iff, hu, map_sub, map_one, h1, sub_self]
  have hui : HasIntegralCoeffs₄ u := hasIntegralCoeffs₄_sub intP_one₂ hf
  have hs : HasIntegralCoeffs₄ (∑ k ∈ Finset.range (N + 1), u ^ k) := by
    induction N + 1 with
    | zero => simpa using (hasIntegralCoeffs₄_C (K := K) (c := 0) (by simp))
    | succ n ih => rw [Finset.sum_range_succ]; exact hasIntegralCoeffs₄_add ih (hasIntegralCoeffs₄_pow hui _)
  have hg : g - ∑ k ∈ Finset.range (N + 1), u ^ k = g * u ^ (N + 1) := by
    have e : f * ∑ k ∈ Finset.range (N + 1), u ^ k = 1 - u ^ (N + 1) := by
      have := mul_neg_geom_sum u (N + 1)
      rw [hu] at this ⊢
      rw [show (1 : PowerSeries K) - (1 - f) = f by ring] at this
      exact this
    calc g - ∑ k ∈ Finset.range (N + 1), u ^ k
        = g - (f * g) * ∑ k ∈ Finset.range (N + 1), u ^ k := by rw [hfg, one_mul]
      _ = g * (1 - f * ∑ k ∈ Finset.range (N + 1), u ^ k) := by ring
      _ = g * u ^ (N + 1) := by rw [e]; ring
  obtain ⟨q, hq⟩ := pow_dvd_pow_of_dvd hu0 (N + 1)
  have hc : coeff N g = coeff N (∑ k ∈ Finset.range (N + 1), u ^ k) := by
    have := congrArg (coeff N) hg
    rw [map_sub, hq, ← mul_assoc, mul_comm g, mul_assoc, coeff_X_pow_mul', if_neg (by omega),
      sub_eq_zero] at this
    exact this
  rw [hc]
  exact hs N

end Int

end

end AbsoluteGrothendieck.TiltCurvesLeaf
