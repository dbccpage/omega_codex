import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.Statement

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.W
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem P_pos (r : ℝ) : 0 < P p r :=
  Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _

theorem P_add (a b : ℝ) : P p (a + b) = P p a * P p b := by
  unfold P; rw [neg_add, Real.rpow_add (by exact_mod_cast (Fact.out : p.Prime).pos)]

theorem P_zero : P p 0 = 1 := by simp [P]

theorem P_anti {a b : ℝ} (h : a ≤ b) : P p b ≤ P p a :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by linarith)

theorem weightedBound_nonneg {ρ c : ℝ} {g : ℂ_[p][X]} (h : IsWeightedBounded p ρ c g) : 0 ≤ c :=
  le_trans (mul_nonneg (norm_nonneg _) (P_pos p _).le) (h 0)

theorem weightedBound_mono {ρ c c' : ℝ} {g : ℂ_[p][X]} (h : IsWeightedBounded p ρ c g) (hc : c ≤ c') : IsWeightedBounded p ρ c' g :=
  fun k => (h k).trans hc

theorem weightedBound_C_mul {ρ c : ℝ} {g : ℂ_[p][X]} (h : IsWeightedBounded p ρ c g) (a : ℂ_[p]) :
    IsWeightedBounded p ρ (‖a‖ * c) (C a * g) := by
  intro k
  rw [coeff_C_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h k) (norm_nonneg _)

theorem weightedBound_neg {ρ c : ℝ} {g : ℂ_[p][X]} (h : IsWeightedBounded p ρ c g) : IsWeightedBounded p ρ c (-g) := by
  intro k; rw [coeff_neg, norm_neg]; exact h k

theorem weightedBound_sum {ρ c : ℝ} {ι : Type*} (s : Finset ι) (g : ι → ℂ_[p][X]) (hc : 0 ≤ c)
    (h : ∀ i ∈ s, IsWeightedBounded p ρ c (g i)) : IsWeightedBounded p ρ c (∑ i ∈ s, g i) := by
  intro k
  rw [finsetSum_coeff, ← le_div_iff₀ (P_pos p _)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hc (P_pos p _).le) ?_
  intro i hi
  rw [le_div_iff₀ (P_pos p _)]
  exact h i hi k

theorem weightedBound_X_pow (ρ : ℝ) (k : ℕ) : IsWeightedBounded p ρ (P p (k * ρ)) ((X : ℂ_[p][X]) ^ k) := by
  intro j
  rw [coeff_X_pow]
  split_ifs with h
  · subst h; simp
  · simp [(P_pos p _).le]

theorem weightedBoundMulXSubC_holds : WeightedBoundMulXSubC p := by
  intro ρ c r g hr hg k
  have hc := weightedBound_nonneg p hg
  rcases k with _ | k
  · simp only [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub, norm_neg, norm_mul,
      Nat.cast_zero, zero_mul, P_zero, mul_one]
    have h0 := hg 0
    simp only [Nat.cast_zero, zero_mul, P_zero, mul_one] at h0
    rw [mul_comm c]
    exact mul_le_mul hr h0 (norm_nonneg _) (P_pos p _).le
  · simp only [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
    have e1 : ((k + 1 : ℕ) : ℝ) * ρ = k * ρ + ρ := by push_cast; ring
    rw [e1, P_add, ← le_div_iff₀ (mul_pos (P_pos p _) (P_pos p _)), sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [le_div_iff₀ (mul_pos (P_pos p _) (P_pos p _)), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hg k) (P_pos p _).le
    · rw [le_div_iff₀ (mul_pos (P_pos p _) (P_pos p _)), norm_neg, norm_mul]
      have h1 := hg (k + 1)
      rw [e1, P_add] at h1
      calc ‖r‖ * ‖g.coeff (k + 1)‖ * (P p (k * ρ) * P p ρ)
          = ‖r‖ * (‖g.coeff (k + 1)‖ * (P p (k * ρ) * P p ρ)) := by ring
        _ ≤ P p ρ * c := mul_le_mul hr h1 (mul_nonneg (norm_nonneg _) (mul_pos (P_pos p _) (P_pos p _)).le) (P_pos p _).le
        _ = c * P p ρ := by ring

theorem weightedBoundProd_holds : WeightedBoundProd p := by
  intro ρ n
  induction n with
  | zero =>
    intro r _ k
    simp only [Finset.univ_eq_empty, Finset.prod_empty, CharP.cast_eq_zero, zero_mul, P_zero]
    rw [coeff_one]
    split_ifs with h
    · subst h; simp [P_zero]
    · simp
  | succ n ih =>
    intro r hr
    rw [Fin.prod_univ_succ]
    have := weightedBoundMulXSubC_holds p ρ _ (r 0) _ (hr 0) (ih (fun i => r i.succ) (fun i => hr _))
    refine weightedBound_mono p this (le_of_eq ?_)
    rw [← P_add]; congr 1; push_cast; ring

theorem weightedBoundDivByMonic_holds : WeightedBoundDivByMonic p := by
  intro ρ om hm hom k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  set q := om.natDegree with hq
  by_cases hk : k < q
  · have : (X : ℂ_[p][X]) ^ k %ₘ om = X ^ k := by
      rw [modByMonic_eq_self_iff hm, degree_X_pow, degree_eq_natDegree hm.ne_zero]
      exact_mod_cast hk
    rw [this]; exact weightedBound_X_pow p ρ k
  · push Not at hk
    have hsplit : (X : ℂ_[p][X]) ^ k =
        X ^ (k - q) * om - ∑ j ∈ Finset.range q, C (om.coeff j) * X ^ (k - q + j) := by
      have has : om = X ^ q + ∑ j ∈ Finset.range q, C (om.coeff j) * X ^ j := hm.as_sum
      have : ∀ j ∈ Finset.range q, (X : ℂ_[p][X]) ^ (k - q) * (C (om.coeff j) * X ^ j) =
          C (om.coeff j) * X ^ (k - q + j) := by
        intro j _; rw [pow_add]; ring
      calc (X : ℂ_[p][X]) ^ k = X ^ (k - q) * (X ^ q + ∑ j ∈ Finset.range q, C (om.coeff j) * X ^ j)
            - ∑ j ∈ Finset.range q, C (om.coeff j) * X ^ (k - q + j) := by
            rw [mul_add, Finset.mul_sum, ← pow_add, Nat.sub_add_cancel hk, Finset.sum_congr rfl this]
            ring
        _ = _ := by rw [← has]
    have hmod : (X : ℂ_[p][X]) ^ k %ₘ om =
        -∑ j ∈ Finset.range q, C (om.coeff j) * (X ^ (k - q + j) %ₘ om) := by
      rw [hsplit, sub_modByMonic, mul_modByMonic, modByMonic_self hm, mul_zero, zero_modByMonic,
        zero_sub]
      congr 1
      rw [← modByMonicHom_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [modByMonicHom_apply, C_mul', smul_modByMonic, C_mul']
    rw [hmod]
    refine weightedBound_neg p (weightedBound_sum p _ _ (P_pos p _).le fun j hj => ?_)
    have hj' : j < q := Finset.mem_range.mp hj
    have hlt : k - q + j < k := by omega
    have h1 := weightedBound_C_mul p (ih _ hlt) (om.coeff j)
    refine weightedBound_mono p h1 ?_
    have e1 : ((k - q + j : ℕ) : ℝ) * ρ = (k - q : ℕ) * ρ + j * ρ := by push_cast; ring
    have e2 : (k : ℝ) * ρ = (k - q : ℕ) * ρ + q * ρ := by
      rw [Nat.cast_sub hk]; ring
    rw [e1, e2, P_add, P_add]
    have h2 := hom j
    calc ‖om.coeff j‖ * (P p ((k - q : ℕ) * ρ) * P p (j * ρ))
        = (‖om.coeff j‖ * P p (j * ρ)) * P p ((k - q : ℕ) * ρ) := by ring
      _ ≤ P p (q * ρ) * P p ((k - q : ℕ) * ρ) :=
          mul_le_mul_of_nonneg_right h2 (P_pos p _).le
      _ = _ := by ring

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.W
