import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthOrderBound.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.RootsOfUnityNorms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.RootsOfUnityNorms.ValuationCounting

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.O
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ScaledProcyclicMoments.W
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem o2_mul {ρ c M : ℝ} {r : ℂ_[p]} {g : ℂ_[p][X]} (hr : ‖r‖ ≤ M) (hM : P p ρ ≤ M)
    (hg : IsWeightedBounded p ρ c g) : IsWeightedBounded p ρ (c * M) ((X - C r) * g) := by
  have hc := weightedBound_nonneg p hg
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hr
  intro k
  rcases k with _ | k
  · simp only [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub, norm_neg, norm_mul,
      Nat.cast_zero, zero_mul, P_zero, mul_one]
    have h0 := hg 0
    simp only [Nat.cast_zero, zero_mul, P_zero, mul_one] at h0
    rw [mul_comm c]
    exact mul_le_mul hr h0 (norm_nonneg _) hM0
  · simp only [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
    have e1 : ((k + 1 : ℕ) : ℝ) * ρ = k * ρ + ρ := by push_cast; ring
    rw [e1, P_add]
    have hPp := P_pos p (k * ρ)
    have hPr := P_pos p ρ
    have h1 := hg (k + 1)
    rw [e1, P_add] at h1
    have hmax : ‖g.coeff k - r * g.coeff (k + 1)‖ ≤ max ‖g.coeff k‖ ‖r * g.coeff (k + 1)‖ := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      rw [norm_neg]
    calc ‖g.coeff k - r * g.coeff (k + 1)‖ * (P p (k * ρ) * P p ρ)
        ≤ max ‖g.coeff k‖ ‖r * g.coeff (k + 1)‖ * (P p (k * ρ) * P p ρ) :=
          mul_le_mul_of_nonneg_right hmax (by positivity)
      _ = max (‖g.coeff k‖ * (P p (k * ρ) * P p ρ)) (‖r * g.coeff (k + 1)‖ * (P p (k * ρ) * P p ρ)) :=
          max_mul_of_nonneg _ _ (by positivity)
      _ ≤ c * M := by
          apply max_le
          · calc ‖g.coeff k‖ * (P p (k * ρ) * P p ρ) = (‖g.coeff k‖ * P p (k * ρ)) * P p ρ := by ring
              _ ≤ c * M := mul_le_mul (hg k) hM hPr.le hc
          · rw [norm_mul]
            calc ‖r‖ * ‖g.coeff (k + 1)‖ * (P p (k * ρ) * P p ρ)
                = ‖r‖ * (‖g.coeff (k + 1)‖ * (P p (k * ρ) * P p ρ)) := by ring
              _ ≤ M * c := mul_le_mul hr h1 (by positivity) hM0
              _ = c * M := by ring

theorem o2_prod {ρ : ℝ} {ι : Type*} (s : Finset ι) (r : ι → ℂ_[p]) (M : ι → ℝ)
    (h : ∀ i ∈ s, ‖r i‖ ≤ M i ∧ P p ρ ≤ M i) :
    IsWeightedBounded p ρ (∏ i ∈ s, M i) (∏ i ∈ s, (X - C (r i))) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
    intro _ k
    simp only [Finset.prod_empty]
    rw [coeff_one]
    split_ifs with hk
    · subst hk; simp [P_zero]
    · simp
  | @insert a s ha ih =>
    intro h
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h2 := h a (Finset.mem_insert_self a s)
    have h3 := o2_mul p h2.1 h2.2 h1
    rw [mul_comm (M a)]
    exact h3

theorem o2_Pprod (s : Finset ℕ) (f : ℕ → ℝ) : ∏ i ∈ s, P p (f i) = P p (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [P_zero]
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, P_add]

theorem o2_mod {ρ c : ℝ} {om g : ℂ_[p][X]} (hm : om.Monic)
    (hom : IsWeightedBounded p ρ (P p (om.natDegree * ρ)) om) (hg : IsWeightedBounded p ρ c g) : IsWeightedBounded p ρ c (g %ₘ om) := by
  have hc := weightedBound_nonneg p hg
  have hsum : g %ₘ om = ∑ i ∈ Finset.range (g.natDegree + 1), C (g.coeff i) * (X ^ i %ₘ om) := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow g]
    rw [← modByMonicHom_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [modByMonicHom_apply, C_mul', smul_modByMonic, C_mul']
  rw [hsum]
  refine weightedBound_sum p _ _ hc fun i _ => ?_
  exact weightedBound_mono p (weightedBound_C_mul p (weightedBoundDivByMonic_holds p ρ om hm hom i) (g.coeff i)) (hg i)

theorem o2_coeff {ρ S : ℝ} (hρ : 0 ≤ ρ) {h : ℂ_[p][X]} (hh : IsWeightedBounded p ρ (P p S) h)
    (hdeg : h.degree < p) (i : ℕ) : ‖h.coeff i‖ ≤ P p (S - ((p : ℝ) - 1) * ρ) := by
  by_cases hi : i < p
  · have h1 := hh i
    have hip : (i : ℝ) ≤ (p : ℝ) - 1 := by
      have h2 : ((i : ℝ) + 1) ≤ p := by exact_mod_cast hi
      linarith
    have e : P p S = P p (S - i * ρ) * P p (i * ρ) := by rw [← P_add]; congr 1; ring
    rw [e] at h1
    calc ‖h.coeff i‖ ≤ P p (S - i * ρ) := le_of_mul_le_mul_right h1 (P_pos p _)
      _ ≤ P p (S - ((p : ℝ) - 1) * ρ) := by
          apply P_anti
          have := mul_le_mul_of_nonneg_right hip hρ
          linarith
  · rw [coeff_eq_zero_of_degree_lt, norm_zero]
    · exact (P_pos p _).le
    · refine lt_of_lt_of_le hdeg ?_
      exact_mod_cast (not_lt.mp hi)

theorem o2_root {e : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ e)) {u : ℕ} (h0 : 0 < u)
    (hu : u < p ^ e) : ‖ζ ^ u - 1‖ = P p (rho p (e - padicValNat p u)) := by
  rw [AbsoluteGrothendieck.ScaledProcyclicMoments.RootsOfUnityNorms.rho_main e ζ hζ u h0 hu]
  unfold P rho
  rw [neg_div]

theorem one_add_X_pow_sub_one_eq_prod_nthRoots {ξ : ℂ_[p]} (hξ : IsPrimitiveRoot ξ p) :
    ((1 + X) ^ p - 1 : ℂ_[p][X]) = ∏ η ∈ nthRootsFinset p (1 : ℂ_[p]), (X - C (η - 1)) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have h := congrArg (fun f : ℂ_[p][X] => f.comp (X + 1)) (X_pow_sub_one_eq_prod hp0 hξ)
  simp only [sub_comp, pow_comp, X_comp, one_comp, prod_comp, C_comp] at h
  rw [add_comm (1 : ℂ_[p][X]) X, h]
  refine Finset.prod_congr rfl fun η _ => ?_
  rw [C_sub, C_1]; ring

theorem one_add_X_pow_sub_one_weighted_bound {ξ : ℂ_[p]} (hξ : IsPrimitiveRoot ξ p) {ρ : ℝ} (hρ : ρ ≤ rho p 1) :
    ((1 + X) ^ p - 1 : ℂ_[p][X]).Monic ∧ ((1 + X) ^ p - 1 : ℂ_[p][X]).natDegree = p ∧
    IsWeightedBounded p ρ (P p (p * ρ)) ((1 + X) ^ p - 1 : ℂ_[p][X]) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp0' : (0 : ℝ) < p := by exact_mod_cast hp0
  rw [one_add_X_pow_sub_one_eq_prod_nthRoots p hξ]
  refine ⟨monic_prod_of_monic _ _ fun η _ => monic_X_sub_C _, ?_, ?_⟩
  · rw [natDegree_prod_of_monic _ _ fun η _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact hξ.card_nthRootsFinset
  · have h := o2_prod p (ρ := ρ) (nthRootsFinset p (1 : ℂ_[p])) (fun η => η - 1)
      (fun _ => P p ρ) ?_
    · refine weightedBound_mono p h (le_of_eq ?_)
      rw [Finset.prod_const, hξ.card_nthRootsFinset]
      unfold P
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0'.le]
      congr 1; ring
    · intro η hη
      refine ⟨?_, le_rfl⟩
      rw [Polynomial.mem_nthRootsFinset hp0 (1 : ℂ_[p])] at hη
      obtain ⟨i, hi, rfl⟩ := hξ.eq_pow_of_pow_eq_one hη
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; simp [(P_pos p _).le]
      · have hξ1 : IsPrimitiveRoot ξ (p ^ 1) := by rwa [pow_one]
        show ‖ξ ^ i - 1‖ ≤ P p ρ
        rw [o2_root p hξ1 h0 (by rwa [pow_one])]
        have hv : padicValNat p i = 0 :=
          padicValNat.eq_zero_of_not_dvd (fun hd => absurd (Nat.le_of_dvd h0 hd) (by omega))
        rw [hv]
        exact P_anti p hρ

theorem o2_bound {e : ℕ} {ζ : ℂ_[p]} (he : 2 ≤ e) (hζ : IsPrimitiveRoot ζ (p ^ e)) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ rho p 1) (k : ℕ) (m : ℕ → ℝ)
    (hm : ∀ a < k, ‖ζ ^ a - 1‖ ≤ P p (m a) ∧ m a ≤ ρ) (i : ℕ) :
    ‖((CyclotomicNewtonPolynomial p ζ k) %ₘ ((1 + X) ^ p - 1)).coeff i‖ ≤
      P p (∑ a ∈ Finset.range k, m a - ((p : ℝ) - 1) * ρ) := by
  have hξ : IsPrimitiveRoot (ζ ^ (p ^ (e - 1))) p :=
    hζ.pow (pow_pos (Fact.out : p.Prime).pos _) (by rw [← pow_succ]; congr 1; omega)
  obtain ⟨hmon, hdeg, hom⟩ := one_add_X_pow_sub_one_weighted_bound p hξ hρ1
  have hN : IsWeightedBounded p ρ (P p (∑ a ∈ Finset.range k, m a)) (CyclotomicNewtonPolynomial p ζ k) := by
    rw [← o2_Pprod p (Finset.range k) m]
    unfold CyclotomicNewtonPolynomial
    exact o2_prod p _ _ _ fun a ha =>
      ⟨(hm a (Finset.mem_range.mp ha)).1, P_anti p (hm a (Finset.mem_range.mp ha)).2⟩
  have hom' : IsWeightedBounded p ρ (P p (((1 + X) ^ p - 1 : ℂ_[p][X]).natDegree * ρ)) ((1 + X) ^ p - 1) := by
    rw [hdeg]; exact hom
  have hr := o2_mod p hmon hom' hN
  refine o2_coeff p hρ0 hr ?_ i
  have := degree_modByMonic_lt (CyclotomicNewtonPolynomial p ζ k) hmon
  rwa [degree_eq_natDegree hmon.ne_zero, hdeg] at this

theorem o2_Icc (f : ℕ → ℝ) (n : ℕ) :
    ∑ b ∈ Finset.Icc 1 n, f b = ∑ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.O
