import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
theorem exists_idempotent_near_approx_idempotent {A : Type*} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] (o : ‖(1 : A)‖ ≤ 1) {x : A} {δ : ℝ} (hx : ‖x‖ ≤ 1) (h : ‖x ^ 2 - x‖ ≤ δ) (d : δ < 1) :
    ∃ ε : A, ε ^ 2 = ε ∧ ‖ε - x‖ ≤ δ := by
  have d0 : 0 ≤ δ := (norm_nonneg _).trans h
  have ad : ∀ {a b : A} {r : ℝ}, ‖a‖ ≤ r → ‖b‖ ≤ r → ‖a + b‖ ≤ r := fun u v => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le u v)
  have mu : ∀ {a b : A} {r s : ℝ}, ‖a‖ ≤ r → ‖b‖ ≤ s → ‖a * b‖ ≤ r * s := fun u v =>
    (norm_mul_le _ _).trans (mul_le_mul u v (norm_nonneg _) ((norm_nonneg _).trans u))
  let u : ℕ → A := fun n => (fun y => 3 * y ^ 2 - 2 * y ^ 3)^[n] x
  have us : ∀ n, u (n + 1) = 3 * u n ^ 2 - 2 * u n ^ 3 := fun n => Function.iterate_succ_apply' _ _ _
  have st : ∀ n r, ‖u n‖ ≤ 1 → ‖u n ^ 2 - u n‖ ≤ r → ‖u (n + 1) - u n‖ ≤ r := fun n r a b => by
    have := mu b (ad o (ad (norm_neg (u n) ▸ a) (norm_neg (u n) ▸ a)))
    rw [mul_one] at this
    convert this using 2
    rw [us]; ring
  have pw : ∀ n, δ * δ ^ n ≤ δ := fun n => mul_le_of_le_one_right d0 (pow_le_one₀ d0 d.le)
  have k : ∀ n, ‖u n‖ ≤ 1 ∧ ‖u n ^ 2 - u n‖ ≤ δ * δ ^ n ∧ ‖u n - x‖ ≤ δ := by
    intro n
    induction n with
    | zero => exact ⟨hx, by simpa [u] using h, by simpa [u] using d0⟩
    | succ n ih =>
      obtain ⟨a, b, c⟩ := ih
      have s := (st n _ a b).trans (pw n)
      refine ⟨by simpa using ad (s.trans d.le) a, ?_, by simpa using ad s c⟩
      have := mu (mu (mu b (b.trans (pw n))) (ad (ad a a) (norm_neg (1 + (1 + 1) : A) ▸ ad o (ad o o)))) (ad o (ad a a))
      convert this using 1
      · congr 1; rw [us]; ring
      · ring
  obtain ⟨ε, l⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := u) δ δ d fun n => by
    rw [dist_comm, dist_eq_norm]; exact st n _ (k n).1 (k n).2.1)
  refine ⟨ε, sub_eq_zero.1 (norm_le_zero_iff.1 ?_), le_of_tendsto' (l.sub_const x).norm fun n => (k n).2.2⟩
  exact le_of_tendsto_of_tendsto' ((l.pow 2).sub l).norm (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one d0 d).const_mul δ) fun n => (k n).2.1
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X} {t : X.Ω}
theorem scale_ne_zero_of_transcendental {z r : Qb p} {T : X.Ω} (ht : Transcendental (Qb p) t) (e : t = X.c z + X.c r * T) : r ≠ 0 := by
  rintro rfl
  exact ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨z, by simpa using e.symm⟩)
theorem mem_and_eval_affine_parameter {z r : Qb p} {T : X.Ω} (e : t = X.c z + X.c r * T) {W : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] W) (m : T ∈ W) : t ∈ W ∧ X.ev W t = z + r * X.ev W T := by
  have k := mul_mem (c_mem_valuationSubring v r) m
  exact ⟨e ▸ add_mem (c_mem_valuationSubring v z) k, by rw [e, place_ev_add v (c_mem_valuationSubring v z) k, placeValue_const v, place_ev_c_mul v r m]⟩
theorem fixer_insert_eq_of_affine_parameter {z r : Qb p} {T : X.Ω} (r0 : r ≠ 0) (e : t = X.c z + X.c r * T) : X.PointwiseFixingSubgroup (insert t X.ConstantField₃) = X.PointwiseFixingSubgroup (insert T X.ConstantField₃) := by
  ext s
  simp only [mem_Fx_insert_Cs_iff]
  refine and_congr_left fun h => ?_
  rw [e, map_add, map_mul, h, h, add_right_inj, mul_right_inj' ((map_ne_zero _).2 r0)]
variable {B : Set (Qb p)} {J : Subgroup X.Au} {V : X.ValuationRings} {ρ : Qb p} {b : X.Ω} (h : IsChartInSheetDisc t B J c V ρ b)
include h
theorem exists_affine_parameter_in_ball : ∃ z r : Qb p, r ≠ 0 ∧ ‖z - X.ev V t‖ ≤ ‖ρ‖ ∧ ‖r‖ ≤ ‖ρ‖ ∧ t = X.c z + X.c r * c.τ 0 := by
  obtain ⟨z, r, a, b, e⟩ := h.2.2.2
  exact ⟨z, r, scale_ne_zero_of_transcendental h.2.2.1.1 e, a, b, e⟩
theorem chartPlaces_subset_placesOver_closedBall : c.Y ⊆ X.PP t (Metric.closedBall (X.ev V t) ‖ρ‖) := fun W m => by
  obtain ⟨z, r, a, b, e⟩ := h.2.2.2
  obtain ⟨k, l⟩ := mem_and_eval_affine_parameter e m.1 m.2.1
  refine ⟨m.1, k, ?_⟩
  rw [mem_closedBall_iff_norm, l, add_sub_right_comm]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) m.2.2.2.1).trans b
theorem chartPlaces_subset_placesOver_compl : c.Y ⊆ X.PP t Bᶜ := fun _ m => ⟨m.1, (chartPlaces_subset_placesOver_closedBall h m).2.1, (h.1.2.2.2.1 _ (chartPlaces_subset_placesOver_closedBall h m).2.2).1⟩
theorem fx_insert_eq_fx_insert_tau : X.PointwiseFixingSubgroup (insert t X.ConstantField₃) = X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃) := by
  obtain ⟨z, r, r0, -, -, e⟩ := exists_affine_parameter_in_ball h
  exact fixer_insert_eq_of_affine_parameter r0 e
theorem J_le_fx_insert_Cs : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) := fun _ m => mem_Fx_insert_Cs_iff.2 ⟨mem_Fx_iff_forall_apply_eq.1 (h.2.1 m) _ rfl, fun a => mem_Fx_iff_forall_apply_eq.1 (h.2.2.1.2.2.1 m) _ ⟨a, rfl⟩⟩
theorem le_fixing_insert_chart_coordinate : J ≤ X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃) := fx_insert_eq_fx_insert_tau h ▸ J_le_fx_insert_Cs h
theorem J_le_G : J ≤ c.G := fun _ m => mem_chartGroup_iff_fixes_coord.2 (mem_Fx_insert_Cs_iff.1 (le_fixing_insert_chart_coordinate h m)).1
theorem mem_of_smul_chartPlace_eq {W : X.ValuationRings} (m : W ∈ c.Y) {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃)) (e : s • W = W) : s ∈ J :=
  (h.2.2.1.2.2.2.2.2.2 W (chartPlaces_subset_placesOver_compl h m) s (fx_insert_eq_fx_insert_tau h ▸ hs) e).1
theorem mem_Om_of_fixed_by_J {f : X.Ω} (k : ∀ s ∈ J, s f = f) : f ∈ c.UnramifiedElements := fun _ m s hs e => k s (mem_of_smul_chartPlace_eq h (Y0_subset_Y m) hs e)
theorem mem_Sp_iff_norm_ev_sub_one_lt {W : X.ValuationRings} (m : W ∈ c.Y) : W ∈ SheetPlacesOverDisc X t V ρ b ↔ ‖X.ev W b - 1‖ < 1 := and_iff_right (chartPlaces_subset_placesOver_closedBall h m)
theorem eval_near_zero_or_one {W : X.ValuationRings} (m : W ∈ c.Y) : b ∈ W ∧ (‖X.ev W b‖ < 1 ∨ ‖X.ev W b - 1‖ < 1) :=
  (h.1.2.2.2.1 _ (chartPlaces_subset_placesOver_closedBall h m).2.2).2.2 W ⟨m.1, (chartPlaces_subset_placesOver_closedBall h m).2.1, rfl⟩
theorem separatingElement_bounded_one : c.Bd b 1 := fun W m => ⟨(eval_near_zero_or_one h m).1, (eval_near_zero_or_one h m).2.elim le_of_lt fun k => by
  simpa using (IsUltrametricDist.norm_add_le_max _ (1 : Qb p)).trans (max_le k.le norm_one.le)⟩
theorem idempotent_approx_mem_Rb : b ∈ c.Rb := ⟨mem_Om_of_fixed_by_J h h.1.2.2.1, 1, separatingElement_bounded_one h⟩
theorem exists_norm_eval_sq_sub_le_lt_one (gm : MaximumPrinciple₂) (hp : p ≠ 2) : ∃ δ < (1 : ℝ), ∀ W ∈ c.Y, ‖X.ev W b ^ 2 - X.ev W b‖ ≤ δ := by
  have e : ∀ W ∈ c.Y, X.ev W (b * (b - 1)) = X.ev W b * (X.ev W b - 1) := fun W m => by
    rw [place_ev_mul m.1 (eval_near_zero_or_one h m).1 (sub_mem (eval_near_zero_or_one h m).1 (one_mem _)), place_ev_sub m.1 (eval_near_zero_or_one h m).1 (one_mem _), placeValue_one m.1]
  have b1 := chart_Bd_sub (separatingElement_bounded_one h) chart_Bd_one
  obtain ⟨U, m, k⟩ := ((gm p X hp c).1 (b * (b - 1)) 1).2.2 (by simpa using chart_Bd_mul (separatingElement_bounded_one h) b1)
  have m := Y0_subset_Y m
  refine ⟨‖X.ev U (b * (b - 1))‖, ?_, fun W n => by rw [sq, ← mul_sub_one, ← e W n]; exact (k W n).2⟩
  have := (b1 U m).2
  rw [place_ev_sub m.1 (eval_near_zero_or_one h m).1 (one_mem _), placeValue_one m.1] at this
  rw [e U m, norm_mul]
  exact (eval_near_zero_or_one h m).2.elim (fun l => mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) l this)
    (mul_lt_one_of_nonneg_of_lt_one_right (separatingElement_bounded_one h U m).2 (norm_nonneg _))
end
theorem exists_chartRingElementCondition : W0 → ForAllCharts₂ fun _ _ X c => ∀ (M : CompletedChartRing c) t B J V ρ b, IsChartInSheetDisc t B J c V ρ b → ∃ ε, ChartRingElementCondition t B J c M V ρ b ε := by
  intro w p _ X hp c M t B J V ρ b h
  obtain ⟨δ, d, k⟩ := exists_norm_eval_sq_sub_le_lt_one h w.2.2.2.2.2.2.2.2.1 hp
  have nc : ∀ a : Qb p, ‖(a : ℂ_[p])‖ = ‖a‖ := fun a => PadicComplex.norm_extends p a
  have e := M.ej b (idempotent_approx_mem_Rb h)
  obtain ⟨ε, i, n⟩ := exists_idempotent_near_approx_idempotent (x := M.j b) ((M.nm _ _).2 fun W => by simp) ((M.nm _ _).2 fun W => by rw [e, nc]; exact (separatingElement_bounded_one h W W.2).2)
    ((M.nm _ _).2 fun W => by
      rw [map_sub, map_pow, e, PadicComplex.coe_eq, ← map_pow, ← map_sub, ← PadicComplex.coe_eq, nc]; exact k W W.2) d
  refine ⟨ε, h, fun W => ?_⟩
  have n := ((M.nm _ _).1 n W).trans_lt d
  rw [map_sub, e] at n
  have i : M.e W ε * (M.e W ε - 1) = 0 := by rw [mul_sub_one, ← map_mul, ← sq, i, sub_self]
  rw [mem_Sp_iff_norm_ev_sub_one_lt h W.2]
  rcases mul_eq_zero.1 i with i | i
  · refine ⟨fun l => absurd ?_ (lt_irrefl (1 : ℝ)), fun _ => i⟩
    rw [i, zero_sub, norm_neg, nc] at n
    have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt n (norm_neg (X.ev W b - 1) ▸ l))
    rwa [neg_sub, add_sub_cancel, norm_one] at this
  · rw [sub_eq_zero] at i
    refine ⟨fun _ => i, fun l => absurd ?_ l⟩
    rwa [i, norm_sub_rev, PadicComplex.coe_eq, ← map_one (algebraMap (Qb p) ℂ_[p]), ← map_sub, ← PadicComplex.coe_eq, nc] at n
end ProPGrothendieck.PadicSimpsonCocycles
