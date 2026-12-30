import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Flags.Construction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Flags.NearlyFlatDivisors

noncomputable section
namespace FormsAsCovers.Summit.Height
open Grand FormsAsCovers.Tests.Flat FormsAsCovers.Tube Filter Topology Real FormsAsCovers.Infinity FormsAsCovers.Infinity.Deep FormsAsCovers.Infinity.Patch FormsAsCovers.Summit.Exact.Timed
open FormsAsCovers.Near.Copy (slot)
open scoped Matrix
variable {n k : ℕ} {P : Type} {K : Complexify n k} {t l : Fin k → Fin n → ℤ} {c : P → Chain n} {W : P → ℝ} {Z : Set P} {γ : P → Matrix (Fin k) (Fin k) ℂ} {h : Matrix (Fin k) (Fin k) ℂ}
  {u : Thom.Slot k → P → ℝ} {pt : P → Point k} {Y X Y' X' : Fin k → P → ℝ} {ε L : ℝ}

variable (K t l c W Z γ h u pt ε L) in
structure IsRim : Prop where
  pos {q} : q ∈ Z → 0 < W q
  sharp {q} : q ∈ Z → (c q).z = 0 → ∃ g A B E, Sits (c q) ε g A B E ∧ W q ≤ E ∧ Starts (c q) g (u (.inl false) q) ∧ u (.inl true) q = -u (.inl false) q - E ∧
    (∃ i, A (t i) = 0) ∧ (∃ i, B (l i) = 0) ∧ ∀ j, A (t j) + B (l j) < W q → ∃ i ≠ j, A (t i) + B (l i) ≤ A (t j) + B (l j)
  blurred {q} : q ∈ Z → 0 < (c q).z → ∃ b, InPatch (c q) ε b ∧ Represents K b.toBallForms (pt q) ∧ max (W q) (c q).z ≤ (c q).z * -log (rho b) ∧
    ((c q).z < W q → ‖yAt (pt q)‖ ≤ rho b * exp (-(2 * (W q / (c q).z)))) ∧
    |u (.inl false) q - (c q).z * log √b.q.trace| ≤ L * (c q).z ∧ |u (.inl true) q - (c q).z * log √b.q'.trace| ≤ L * (c q).z
  slots {q} : q ∈ Z → 0 < (c q).z → γ q = h * .of (pt q).1 ∧ ∀ s, u s q = (c q).z * slot s (Polar.move h 1 (pt q))
  small (a) : ∃ C, ∀ q, |u (.inr a) q| ≤ C * (c q).z

set_option maxHeartbeats 1000000 in
theorem IsRim.exists_hasLocalFlagEstimates_edge [NeZero k] (rim : IsRim K t l c W Z γ h u pt ε L) (pair : IsPair K t l) (fine : ∀ ⦃g : Label n⦄, dist g std ≤ ε → n * dist g std ≤ 8⁻¹)
    (unit : ∀ q ∈ Z, IsUnit (γ q))
    (times : ∀ i, ∀ᶠ C in atTop, ∀ {q g A B E}, Sits (c q) ε g A B E → AreTimes (c q) ε E g (t i) (l i) (A (t i)) (B (l i)) C (Y i q) (X i q) (Y' i q) (X' i q)) :
    ∃ C, HasLocalFlagEstimates (fun q => (c q).z) W Z γ u (fun q => (pt q).2.2) (fun q => h *ᵥ (pt q).2.1) Y X Y' X' lag C := by
  obtain ⟨M, least⟩ := pair.exists_least
  obtain ⟨C, pC, times⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 times)).exists
  obtain ⟨R, r₀, r₁, r₂, r₃⟩ := ((eventually_ge_atTop C).and ((eventually_ge_atTop (C + L)).and ((eventually_ge_atTop (2 * M)).and (eventually_ge_atTop (2 * L))))).exists
  have slots {q} (m : q ∈ Z) (z : 0 < (c q).z) s : u s q = (c q).z * slot s (Matrix.of.symm (γ q), h *ᵥ (pt q).2.1, (pt q).2.2) := by simp [rim.slots m z, Polar.move]
  have periods {q b} (m : q ∈ Z) (patch : InPatch (c q) ε b) (rep : Represents K b.toBallForms (pt q)) : letI p := (γ q)⁻¹ *ᵥ h *ᵥ (pt q).2.1
      yAt (pt q) = (pt q).2.2 ⬝ᵥ p ∧ ∀ i, √(b.quad (int (t i))) = ‖(pt q).2.2 i‖ ∧ √(dualQuad b (int (l i))) = ‖p i‖ := by
    obtain ⟨p, e, rest⟩ := pair.periods rep (fine (dist_labelOf patch))
    rwa [← e, Matrix.mulVec_mulVec p, ← (rim.slots m patch.1.z_pos).1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (unit q m)), Matrix.one_mulVec]
  have weaken {x w E z : ℝ} (le : w ≤ E) (near : |x| * E ≤ C * z ^ 2) : |x| * w ≤ R * z ^ 2 := by grw [le, near, r₀]
  refine ⟨R, rim.pos, fun {q} m z i => ?_, fun {q} m z => ?_, fun m z => ⟨unit _ m, slots m z⟩, fun {q} m z i => ?_, fun {q} m z i => ?_, fun {q} m z deep => ?_, rim.small⟩
  · obtain ⟨g, A, B, E, sits, le, start, eη, -⟩ := rim.sharp m z
    have pE := (rim.pos m).trans_le le
    have zero {x : ℝ} (near : |x| * E ≤ C * (c q).z ^ 2) : x = 0 := abs_nonpos_iff.1 (nonpos_of_mul_nonpos_left (by simpa [z] using near) pE)
    have := ((times i sits).finite z start).2
    exact ⟨zero (times i sits).left, fun lt => zero ((times i sits).right (by clear * - this lt le eη pE; grind))⟩
  · obtain ⟨g, A, B, E, sits, le, start, eη, ⟨a, ea⟩, ⟨b, eb⟩, twice⟩ := rim.sharp m z
    have pE := (rim.pos m).trans_le le
    have all i : 0 ≤ A (t i) ∧ 0 ≤ B (l i) ∧ _ := ⟨(sharp_eq sits z).1 ▸ (sits_sharp sits z).1.age_nonneg _, (sharp_eq sits z).2 ▸ (sits_sharp sits z).1.mirror.age_nonneg _, (times i sits).finite z start⟩
    refine ⟨⟨⟨a, by linarith [all a]⟩, Set.forall_mem_range.2 fun i => by linarith [all i]⟩, ⟨⟨b, ?_⟩, Set.forall_mem_range.2 fun i => ?_⟩, fun j lt => ?_⟩
    · have := all b; clear * - this eb eη pE; grind
    · have := all i; clear * - this eη pE; grind
    have x := all j
    obtain ⟨i, ne, two⟩ := twice j (by clear * - x lt eη pE le; grind)
    exact ⟨i, ne, by have y := all i; clear * - x y lt eη pE le two; grind⟩
  all_goals obtain ⟨b, patch, rep, le, edge, left, right⟩ := rim.blurred m z; obtain ⟨y, eq⟩ := periods m patch rep
  · exact ⟨norm_pos_iff.1 ((eq i).1 ▸ sqrt_pos.2 (quad_pos patch.1 (pair.ne_zero i).1)), weaken (max_le_iff.1 le).1 (times i (.blurred patch)).left,
      weaken le ((eq i).1 ▸ (times i (.blurred patch)).entry patch)⟩
  all_goals have p := sqrt_pos.2 (trace_pos patch.1); have p' := pos_of_mul_pos_right (rho_pos patch.1) p.le
  · obtain ⟨pos, near, far⟩ := (times i (.blurred patch)).exit patch
    rw [← norm_pos_iff, ← (eq i).2]
    replace le := (max_le_iff.1 le).1
    refine ⟨by positivity, (le_total _ _).imp (fun lt => ⟨weaken le ((times i (.blurred patch)).right lt), weaken le (near lt)⟩) fun lt => ?_⟩
    replace far := far lt
    rw [log_div (by positivity) p'.ne'] at lt
    apply max_le <;> linarith [abs_le.1 right, mul_le_mul_of_nonneg_right r₁ z.le, rim.pos m, mul_nonneg pC z.le]
  have pos i : 0 < √(b.quad (int (t i))) ∧ 0 < √(dualQuad b (int (l i))) := ⟨sqrt_pos.2 (quad_pos patch.1 (pair.ne_zero i).1), sqrt_pos.2 ((times i (.blurred patch)).exit patch).1⟩
  have compare {a a' : ℝ} (pa : 0 < a) (pa' : 0 < a') (le : log √b.q.trace + log √b.q'.trace ≤ R + (log a + log a')) : rho b ≤ exp R * (a * a') := by
    simpa only [exp_add, exp_log, p, p', pa, pa', rho] using exp_le_exp.2 le
  grw [← y, edge deep, sub_eq_add_neg, exp_add, mul_right_comm (exp R), mul_min_of_nonneg _ _ (exp_nonneg R)]
  refine mul_le_mul_of_nonneg_right (le_min ?_ ?_) (exp_nonneg _)
  · obtain ⟨⟨i, x⟩, j, y⟩ := least patch.1 rep (fine (dist_labelOf patch))
    rw [log_div (pos i).1.ne' p.ne'] at x; rw [log_div (pos j).2.ne' p'.ne'] at y
    refine (compare (pos i).1 (pos j).2 (by linarith)).trans ?_
    rw [(eq i).1, (eq j).2]; gcongr; exacts [sqrt_nonneg _, norm_le_len .., norm_le_len ..]
  simp only [eq, norm_pos_iff] at pos
  rw [slots m z, slot_left] at left; rw [slots m z, slot] at right
  refine compare (len_pos fun e => (pos 0).1 ?_) (len_pos fun e => (pos 0).2 (by simp [e])) (le_of_mul_le_mul_left ?_ z)
  · simpa [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (unit q m))] using congr(($e ᵥ* γ q) 0)
  · simp only [Equiv.apply_symm_apply] at left right; linarith [abs_le.1 left, abs_le.1 right, mul_le_mul_of_nonneg_right r₃ z.le]

end FormsAsCovers.Summit.Height
