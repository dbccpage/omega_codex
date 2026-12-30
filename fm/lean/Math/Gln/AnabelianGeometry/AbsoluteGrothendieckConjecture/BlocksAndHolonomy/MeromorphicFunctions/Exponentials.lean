import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.MeromorphicFunctions.LaurentSeries

set_option autoImplicit false

namespace AbsoluteGrothendieck.HolonomyTower.Rg
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h : ℕ}

variable {β : Fin 2 → (Fin h → ℤ_[p]) → CC} {r : Fin 2 → ℝ}

theorem expConvergenceRadius_pos₄ : 0 < expConvergenceRadius p :=
  Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _

theorem expConvergenceRadius_le_one₄ : expConvergenceRadius p ≤ 1 := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact Real.rpow_le_one_of_one_le_of_nonpos h1.le
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith))

variable [IsUltrametricDist CC] [CharZero CC]

theorem sum_filter_ex_mul_eq_zero (hL : extendsPadicNorm CC p) (hr : ∀ i, 0 < r i) {ι : Type} (s : Finset ι)
    (y : ι → Fin 2 → CC) (g : ι → PS 1 CC) (hg : ∀ a ∈ s, IsRestricted r (g a))
    (hy : ∀ a ∈ s, ∀ b ∈ s, y a 1 ≠ y b 1 → expConvergenceRadius p < r 1 * ‖y a 1 - y b 1‖)
    (h0 : ∑ a ∈ s, ex (y a) * g a = 0) (P : ι → Prop) [DecidablePred P]
    (hP : ∀ a ∈ s, ∀ b ∈ s, P a → y a 1 = y b 1 → P b) :
    ∑ a ∈ s.filter P, ex (y a) * g a = 0 := by
  classical
  have e : s.filter P = s.filter fun a => y a 1 ∈ (s.filter P).image fun a => y a 1 := by
    refine Finset.filter_congr fun a ha => ⟨fun hp => ?_, fun hp => ?_⟩
    · exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨ha, hp⟩)
    · obtain ⟨b, hb, e⟩ := Finset.mem_image.1 hp
      exact hP b (Finset.mem_filter.1 hb).1 a ha (Finset.mem_filter.1 hb).2 e
  rw [e, ← Finset.sum_fiberwise_eq_sum_filter]
  exact Finset.sum_eq_zero fun c _ => sum_filter_expSeries_mul_eq_zero hL hr s y g hg 1 hy h0 c

theorem exists_near_lattice_of_ex_meromorphic {io : ℂ_[p] →+* CC} (hl : Lin io β r) {f g : PS 1 CC} (hf : f ∈ HolomorphicFunctions β r) (hg : g ∈ HolomorphicFunctions β r)
    (g0 : g ≠ 0) (d : CC) (e : ex ![0, d] * f = g) : ∃ a, r 1 * ‖d + β 1 a‖ ≤ expConvergenceRadius p := by
  classical
  by_contra hc
  push Not at hc
  have pos : ∀ i, 0 < r i := fun i => (hl.2.2 i).1
  obtain ⟨Ξ, S⟩ := Set_exists hl.1 hl.2.1 pos
  obtain ⟨F, hF, rF⟩ := Cmp_exists S hf
  obtain ⟨G, hG, rG⟩ := Cmp_exists S hg
  have sub := thickLeaf_beta_sub (Set_add S) 1
  have sep : ∀ a ∈ Fintype.piFinset Ξ, ∀ b ∈ Fintype.piFinset Ξ, β 1 (a 1) ≠ β 1 (b 1) →
      expConvergenceRadius p < r 1 * ‖β 1 (a 1) - β 1 (b 1)‖ := fun a ha b hb ne =>
    Set_sep S hl.2.2 1 (Fintype.mem_piFinset.1 ha 1) (Fintype.mem_piFinset.1 hb 1) fun e => ne (by rw [e])
  have far : ∀ a b : Fin h → ℤ_[p], expConvergenceRadius p < r 1 * ‖d + β 1 a - β 1 b‖ := fun a b => by
    rw [add_sub_assoc, ← sub]; exact hc _
  have key := sum_filter_ex_mul_eq_zero (extendsPadicNorm_of_thickLeaf S) pos ((Fintype.piFinset Ξ).disjSum (Fintype.piFinset Ξ))
    (Sum.elim (fun a => ![0, d] + fun i => β i (a i)) fun a i => β i (a i))
    (Sum.elim (fun a => -F a) G) ?_ ?_ ?_ (fun a => a.isRight = true) ?_
  · apply g0
    rw [Finset.sum_filter, Finset.sum_disjSum] at key
    rw [hG]; simpa using key
  · rintro (a | a) ha
    · exact isRestricted.neg r (rF a (by simpa using ha))
    · exact rG a (by simpa using ha)
  · rintro (a | a) ha (b | b) hb ne
    · simp only [Sum.elim_inl, Pi.add_apply, add_sub_add_left_eq_sub] at ne ⊢
      exact sep a (by simpa using ha) b (by simpa using hb) fun e => ne (by rw [e])
    · exact far (a 1) (b 1)
    · rw [norm_sub_rev]; exact far (b 1) (a 1)
    · exact sep a (by simpa using ha) b (by simpa using hb) ne
  · rw [Finset.sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr, expSeries_add, mul_neg, Finset.sum_neg_distrib, mul_assoc,
      ← Finset.mul_sum]
    rw [← hF, ← hG, e, neg_add_cancel]
  · rintro (a | a) _ (b | b) _ hP e
    · exact hP
    · rfl
    · have h1 := far (b 1) (a 1)
      have h2 : d + β 1 (b 1) - β 1 (a 1) = 0 := sub_eq_zero.2 e.symm
      rw [h2, norm_zero, mul_zero] at h1
      exact absurd expConvergenceRadius_pos₄ h1.not_gt
    · rfl

theorem laurent_solution_eq_exp_mul_monomial {b : ℕ} (hb : 1 ≤ b) (z : LaurentSeries CC) (z0 : laurentEmbedding z ≠ (0 : LeafSeriesFractionField 1 CC)) (c : CC) (j : ℤ)
    (e : EulerDerivationFractionField ![1, -(b : ℤ)] (laurentEmbedding z) = (ik (C c) * ik (X 1) + (j : LeafSeriesFractionField 1 CC)) * laurentEmbedding z) :
    ∃ (α : CC) (n N : ℕ), α ≠ 0 ∧ -(b : ℤ) * n = j - b * N ∧
      laurentEmbedding z * ik (ex ![0, c / b] * X 1 ^ N) = ik (C α * X 1 ^ n) := by
  obtain ⟨N, W, hW, eW⟩ := exists_laurentEmbedding_mul_X_pow_eq z
  have b0 : (b : CC) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have eE : WeightedEulerOperator ![1, -(b : ℤ)] (ex ![0, c / b] : PS 1 CC) = -(C c * X 1) * ex ![0, c / b] := by
    rw [euler_exponential, Fin.sum_univ_two]
    simp [mul_div_cancel₀ _ b0]
  have eX : ∀ n : ℕ, WeightedEulerOperator ![1, -(b : ℤ)] (X 1 ^ n : PS 1 CC) = -((b : PS 1 CC) * (n : PS 1 CC)) * X 1 ^ n := fun n => by
    induction n with
    | zero => simp [seriesEuler_one]
    | succ n ih => rw [pow_succ, seriesEuler_mul, ih, seriesEuler_X]; simp; ring
  have e1 : laurentEmbedding z * ik (ex ![0, c / b] * X 1 ^ N) = (ik (ex ![0, c / b] * W) : LeafSeriesFractionField 1 CC) := by
    rw [map_mul, map_mul, ← eW]; ring
  have W0 : ex ![0, c / b] * W ≠ 0 := fun h0 => by
    rw [h0, map_zero] at e1
    exact mul_ne_zero z0 (toFraction_ne_zero (mul_ne_zero (expSeries_ne_zero₂ _) (pow_ne_zero _ (mvPowerSeries_X_ne_zero₂ 1)))) e1
  obtain ⟨α, n, a0, hn, eα⟩ := exists_eq_monomial_of_eigenvector hb (W := ex ![0, c / b] * W)
    (by rw [res_mul₂, res_ex₂, hW]; rfl) W0 (j - b * N) (toFraction_injective₂ (by
      rw [← fractionEuler_toFraction, map_mul (ik : PS 1 CC →+* LeafSeriesFractionField 1 CC) (C _), ← e1, fractionEuler_mul, e, fractionEuler_toFraction, seriesEuler_mul, eE, eX,
        map_intCast, map_intCast]
      simp only [map_add, map_mul, map_neg, map_natCast]
      push_cast; ring))
  exact ⟨α, n, N, a0, hn, by rw [e1, eα]⟩

end
end AbsoluteGrothendieck.HolonomyTower.Rg
