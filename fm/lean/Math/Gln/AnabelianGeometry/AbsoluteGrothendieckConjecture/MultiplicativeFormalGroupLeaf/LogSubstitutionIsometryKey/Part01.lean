import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LogSubstitutionIsometryKey.Perturbation

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

def scaledMonomialSubstSum (a : MvPowerSeries (Fin 1) K) (π : K) (q : ℕ) (f : Fin q → MvPowerSeries (Fin 1) K) :
    MvPowerSeries (Fin 1) K :=
  ∑ i : Fin q, monomial (Finsupp.single 0 (i : ℕ)) (π⁻¹ ^ (i : ℕ)) *
    subst (fun _ : Fin 1 => a) (f i)

theorem mod_unique {q m i : ℕ} (hi : i < q) (him : i ≤ m) (hd : q ∣ m - i) : i = m % q := by
  have h := (Nat.modEq_iff_dvd' him).2 hd
  rw [Nat.ModEq, Nat.mod_eq_of_lt hi] at h
  exact h

theorem constantCoeff_monomial_single_eq_zero {q : ℕ} (hq : 1 ≤ q) (c : K) :
    constantCoeff (monomial (Finsupp.single (0 : Fin 1) q) c) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial, if_neg]
  intro h
  have := congrArg (fun t : Fin 1 →₀ ℕ => t 0) h
  simp at this
  omega

theorem coeff_subst_mono {q : ℕ} (hq : 1 ≤ q) (c : K) (g : MvPowerSeries (Fin 1) K) (k : ℕ) :
    coeff (Finsupp.single (0 : Fin 1) k)
        (subst (fun _ : Fin 1 => monomial (Finsupp.single (0 : Fin 1) q) c) g) =
      if q ∣ k then c ^ (k / q) * coeff (Finsupp.single (0 : Fin 1) (k / q)) g else 0 := by
  rw [coeff_subst_fin_one_eq_finsum (constantCoeff_monomial_single_eq_zero hq c)]
  simp_rw [monomial_pow, coeff_monomial, Finsupp.smul_single, smul_eq_mul]
  have key : ∀ d : Fin 1 →₀ ℕ,
      (Finsupp.single (0 : Fin 1) k = Finsupp.single 0 (d 0 * q)) ↔ k = d 0 * q :=
    fun d => (Finsupp.single_injective 0).eq_iff
  simp_rw [key]
  split_ifs with hdvd
  · obtain ⟨j, rfl⟩ := hdvd
    have hj : q * j / q = j := Nat.mul_div_cancel_left j (by omega)
    rw [hj, finsum_eq_single _ (Finsupp.single 0 j)]
    · simp [mul_comm]
    · intro d hd
      have hne : ¬ (q * j = d 0 * q) := by
        intro h
        apply hd
        rw [finsupp_fin_one_eq_single₅ d]
        congr 1
        have : d 0 * q = j * q := by rw [← h]; ring
        exact Nat.eq_of_mul_eq_mul_right (by omega) this
      simp [hne]
  · apply finsum_eq_zero_of_forall_eq_zero
    intro d
    have hne : ¬ (k = d 0 * q) := fun h => hdvd ⟨d 0, by rw [h]; ring⟩
    simp [hne]

theorem ph0_coeff {q : ℕ} (hq : 1 ≤ q) (c π : K) (f : Fin q → MvPowerSeries (Fin 1) K)
    (m : ℕ) :
    coeff (Finsupp.single 0 m) (scaledMonomialSubstSum (monomial (Finsupp.single 0 q) c) π q f) =
      π⁻¹ ^ (m % q) * (c ^ (m / q) *
        coeff (Finsupp.single 0 (m / q)) (f ⟨m % q, Nat.mod_lt _ (by omega)⟩)) := by
  unfold scaledMonomialSubstSum
  rw [map_sum]
  simp_rw [coeff_monomial_mul, Finsupp.single_le_iff, Finsupp.single_eq_same,
    ← Finsupp.single_tsub]
  rw [Finset.sum_eq_single ⟨m % q, Nat.mod_lt _ (by omega)⟩]
  · have hsub : m - m % q = q * (m / q) := by
      have := Nat.mod_add_div m q
      omega
    simp only
    rw [if_pos (Nat.mod_le m q), coeff_subst_mono hq, hsub,
      if_pos (Dvd.intro _ rfl), Nat.mul_div_cancel_left _ (by omega)]
  · intro i _ hi
    split_ifs with him
    · rw [coeff_subst_mono hq, if_neg, mul_zero]
      intro hd
      apply hi
      ext
      exact mod_unique i.2 him hd
    · rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem ph0_norm {q : ℕ} (hq : 1 ≤ q) {c π : K} {r : ℝ} (hr : 0 < r) (hπ : ‖π‖ = r)
    (hc : ‖c‖ * r ^ q = 1) (f : Fin q → MvPowerSeries (Fin 1) K) (m : ℕ) :
    ‖coeff (Finsupp.single 0 m) (scaledMonomialSubstSum (monomial (Finsupp.single 0 q) c) π q f)‖ * r ^ m =
      ‖coeff (Finsupp.single 0 (m / q)) (f ⟨m % q, Nat.mod_lt _ (by omega)⟩)‖ := by
  rw [ph0_coeff hq, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, hπ]
  have hm : r ^ m = r ^ (m % q) * (r ^ q) ^ (m / q) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [hm]
  have h1 : ‖c‖ ^ (m / q) * (r ^ q) ^ (m / q) = 1 := by rw [← mul_pow, hc, one_pow]
  have h2 : r⁻¹ ^ (m % q) * r ^ (m % q) = 1 := by rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
  calc r⁻¹ ^ (m % q) * (‖c‖ ^ (m / q) *
        ‖coeff (Finsupp.single 0 (m / q)) (f ⟨m % q, Nat.mod_lt _ (by omega)⟩)‖) *
        (r ^ (m % q) * (r ^ q) ^ (m / q))
      = (r⁻¹ ^ (m % q) * r ^ (m % q)) * (‖c‖ ^ (m / q) * (r ^ q) ^ (m / q)) *
        ‖coeff (Finsupp.single 0 (m / q)) (f ⟨m % q, Nat.mod_lt _ (by omega)⟩)‖ := by ring
    _ = _ := by rw [h1, h2, one_mul, one_mul]

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key
