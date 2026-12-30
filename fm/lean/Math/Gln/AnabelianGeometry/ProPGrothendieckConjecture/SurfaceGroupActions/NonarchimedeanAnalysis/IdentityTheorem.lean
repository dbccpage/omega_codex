import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Lines
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.ResidueClassEvaluation

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
section
variable {C : Type} [NormedField C]

private lemma id_nn (l : Multiset C) (t : C) : 0 ≤ (l.map fun z => ‖t - z‖).prod :=
  Multiset.prod_nonneg fun x m => by
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 m
    exact norm_nonneg _

private lemma id_bd {W : Set C} (h : IsClosedDiscsLessOpenDiscs W) (l : Multiset C) : ∃ K > 0, ∀ t ∈ W, (l.map fun z => ‖t - z‖).prod ≤ K := by
  obtain ⟨M, hM⟩ := exists_norm_le_of_isClosedDiscsLessOpenDiscs h
  induction l using Multiset.induction_on with
  | empty => exact ⟨1, one_pos, fun t _ => by simp⟩
  | cons z l ih =>
    obtain ⟨K, K0, hK⟩ := ih
    refine ⟨(|M| + ‖z‖ + 1) * K, by positivity, fun t m => ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine mul_le_mul ?_ (hK t m) (id_nn l t) (by positivity)
    have := norm_sub_le t z
    have := hM t m
    have := le_abs_self M
    linarith

omit [NormedField C] in
private lemma id_set (W S : Set C) (z : C) (Z : Finset C) :
    W ∩ (S \ (insert z Z : Finset C)) = W ∩ ((S \ {z}) \ Z) := by
  ext t; simp; tauto

private lemma id_main (hw : ∃ w : C, 0 < ‖w‖ ∧ ‖w‖ < 1) {W : Set C} (h : IsClosedDiscsLessOpenDiscs W) (cl : IsClosed W)
    (mx : ∀ S, Dense S → ∀ a b, IsBoundedApproximableOn a (W ∩ S) → IsBoundedApproximableOn b (W ∩ S) → IsBoundedApproximableOn (a * b) (W ∩ S) ∧ ∀ δ > 0, (∀ t ∈ W ∩ S, δ ≤ ‖b t‖) → IsBoundedApproximableOn b⁻¹ (W ∩ S))
    (dv : ∀ S a, Dense S → IsBoundedApproximableOn a (W ∩ S) → ∀ z ∈ W, ∃ c, IsBoundedApproximableOn (fun t => (a t - c) / (t - z)) (W ∩ (S \ {z})))
    (a : C → C) (l : Multiset C) : ∀ (S : Set C) (b : C → C) (δ : ℝ), Dense S → IsBoundedApproximableOn a (W ∩ S) → IsBoundedApproximableOn b (W ∩ S) → 0 < δ →
      (∀ t ∈ W ∩ S, δ * (l.map fun z => ‖t - z‖).prod ≤ ‖b t‖) →
      ∃ Z : Finset C, (∀ t ∈ W ∩ (S \ Z), b t ≠ 0) ∧ ∃ r, HasNoPoleOn r (W ∩ (S \ Z)) ∧ IsBoundedApproximableOn (fun t => a t / b t - ev r t) (W ∩ (S \ Z)) := by
  induction l using Multiset.induction_on with
  | empty =>
    intro S b δ d ha hb δ0 lb
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one] at lb
    refine ⟨∅, ?_⟩
    simp only [Finset.coe_empty, Set.sdiff_empty]
    refine ⟨fun t m o => ?_, 0, hasNoPoleOn_zero _, ?_⟩
    · have := lb t m
      rw [o, norm_zero] at this
      linarith
    · exact isBoundedApproximableOn_congr (mx S d a _ ha ((mx S d a b ha hb).2 δ δ0 lb)).1 fun t _ => by simp [ev_zero, div_eq_mul_inv]
  | cons z l ih =>
    intro S b δ d ha hb δ0 lb
    simp only [Multiset.map_cons, Multiset.prod_cons] at lb
    have far : ∀ ρ : ℝ, ∀ t ∈ W ∩ S, ρ ≤ ‖t - z‖ → δ * ρ * (l.map fun z => ‖t - z‖).prod ≤ ‖b t‖ := fun ρ t m e => by
      refine le_trans ?_ (lb t m)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e (id_nn l t)) δ0.le
    by_cases zW : z ∈ W
    swap
    · obtain ⟨ρ, ρ0, hρ⟩ := Metric.isOpen_iff.1 cl.isOpen_compl z zW
      refine ih S b (δ * ρ) d ha hb (by positivity) fun t m => far ρ t m ?_
      by_contra o
      exact hρ (mem_ball_iff_norm.2 (not_le.1 o)) m.1
    have d1 : Dense (S \ {z}) := dense_diff hw d (Set.finite_singleton z)
    have sub : W ∩ (S \ {z}) ⊆ W ∩ S := fun t m => ⟨m.1, m.2.1⟩
    obtain ⟨c, hc⟩ := dv S b d hb z zW
    by_cases c0 : c = 0
    · subst c0
      simp only [sub_zero] at hc
      obtain ⟨Z, nz, r, nr, hr⟩ := ih (S \ {z}) _ δ d1 (isBoundedApproximableOn_mono ha sub) hc δ0 fun t m => by
        have tz : 0 < ‖t - z‖ := norm_pos_iff.2 (sub_ne_zero.2 m.2.2)
        rw [norm_div, le_div_iff₀ tz]
        have := lb t (sub m)
        linarith
      obtain ⟨e, he⟩ := dv _ _ (dense_diff hw d1 Z.finite_toSet) hr z zW
      refine ⟨insert z Z, ?_⟩
      rw [id_set]
      have q : ∀ t ∈ W ∩ ((S \ {z}) \ Z), (X - Polynomial.C z : C[X]).eval t ≠ 0 := fun t m => by
        simpa using sub_ne_zero.2 m.2.1.2
      refine ⟨fun t m o => nz t m (by simp [o]), (r + RatFunc.C e) * (algebraMap C[X] (RatFunc C) 1 / algebraMap C[X] (RatFunc C) (X - Polynomial.C z)),
        hasNoPoleOn_mul (hasNoPoleOn_add nr (hasNoPoleOn_C e _)) fun t m => (ratFunc_eval_div_polynomial (q t m)).1, isBoundedApproximableOn_congr (isBoundedApproximableOn_mono he fun t m => ⟨m.1, m.2, m.2.1.2⟩) fun t m => ?_⟩
      have tz : t - z ≠ 0 := sub_ne_zero.2 m.2.1.2
      have b0 : b t ≠ 0 := fun o => nz t m (by simp [o])
      rw [ev_mul (hasNoPoleOn_add nr (hasNoPoleOn_C e _) t m) (ratFunc_eval_div_polynomial (q t m)).1, (ratFunc_eval_div_polynomial (q t m)).2, ev_add (nr t m) (hasNoPoleOn_C e _ t m), ev_C]
      simp only [eval_one, eval_sub, eval_X, eval_C]
      field_simp
      ring
    · obtain ⟨M, hM⟩ := hc.1
      obtain ⟨K, K0, hK⟩ := id_bd h l
      have cp : 0 < ‖c‖ := norm_pos_iff.2 c0
      set ρ := ‖c‖ / 2 / (|M| + 1) with hρ
      have ρ0 : 0 < ρ := by positivity
      obtain ⟨Z, hZ⟩ := ih (S \ {z}) b (min (δ * ρ) (‖c‖ / 2 / K)) d1 (isBoundedApproximableOn_mono ha sub) (isBoundedApproximableOn_mono hb sub) (by positivity) fun t m => by
        rcases le_total ρ ‖t - z‖ with o | o
        · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (id_nn l t)).trans (far ρ t (sub m) o)
        · have tz : 0 < ‖t - z‖ := norm_pos_iff.2 (sub_ne_zero.2 m.2.2)
          have h1 : ‖(b t - c) / (t - z)‖ ≤ M := hM t m
          rw [norm_div, div_le_iff₀ tz] at h1
          have h2 : M * ‖t - z‖ ≤ (|M| + 1) * ρ := mul_le_mul (by linarith [le_abs_self M]) o tz.le (by positivity)
          have h3 : (|M| + 1) * ρ = ‖c‖ / 2 := by rw [hρ]; field_simp
          have h4 : ‖c‖ - ‖b t‖ ≤ ‖b t - c‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
          have h5 : min (δ * ρ) (‖c‖ / 2 / K) * (l.map fun z => ‖t - z‖).prod ≤ ‖c‖ / 2 / K * K :=
            mul_le_mul (min_le_right _ _) (hK t m.1) (id_nn l t) (by positivity)
          rw [div_mul_cancel₀ _ K0.ne'] at h5
          linarith
      exact ⟨insert z Z, by rw [id_set]; exact hZ⟩
end

theorem id_holds : DiscDomainNormalFormMaximumPrinciple → PolynomialLowerBound → AnalyticDifferenceQuotient → ApproximablePairStatement := by
  intro mx lb dv p _ C _ _ _ _ _ hp S W a b d h ha hb nz
  obtain ⟨P, P0, hP⟩ := lb p C hp S W b d h hb nz
  obtain ⟨Z, hZ, r, nr, hr⟩ := id_main (ac_small p hp) h (isClopen_of_isClosedDiscsLessOpenDiscs h).1
    (fun S d a b ha hb => (((mx p C hp W h).2.2.2 S d).2 a b ha hb).2) (fun S a d ha => dv p C hp S W a d h ha) a P.roots S b ‖P.leadingCoeff‖ d ha hb
    (norm_pos_iff.2 (leadingCoeff_ne_zero.2 P0)) fun t m => by
      refine le_of_eq_of_le ?_ (hP t m)
      rw [(IsAlgClosed.splits P).eval_eq_prod_roots t, norm_mul]
      congr 1
      induction P.roots using Multiset.induction_on with
      | empty => simp
      | cons z l ih => simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]
  refine ⟨Z, hZ, fun ε e => ?_⟩
  obtain ⟨s, ns, hs⟩ := hr.2 ε e
  refine ⟨r + s, hasNoPoleOn_add nr ns, fun t m => ?_⟩
  rw [ev_add (nr t m) (ns t m), ← sub_sub]
  exact hs t m
end ProPGrothendieck.SurfaceActionLimitTower.A
