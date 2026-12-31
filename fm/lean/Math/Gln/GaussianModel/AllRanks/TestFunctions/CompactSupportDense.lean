import Gln.GaussianModel.AllRanks.TestFunctions.Cutoff

noncomputable section

namespace Grand.Test

open MeasureTheory Filter Topology 𝔸

variable {ι : Type} [Fintype ι] {ψ : (ι → 𝔸) → ℝ} {ε : ℝ}

theorem exists_below (c : Continuous ψ) (s : HasCompactSupport ψ) (p : ∀ x, 0 ≤ ψ x) (e : 0 < ε) :
    ∃ φ : Test ι ℝ, ∀ x, 0 ≤ φ x ∧ φ x ≤ ψ x ∧ ψ x ≤ φ x + ε := by
  obtain ⟨M, b⟩ : ∃ M : ℕ, ∀ x, ψ x ≤ M * (ε / 2) + ε := by
    obtain ⟨B, b⟩ := c.bddAbove_range_of_hasCompactSupport s
    obtain ⟨M, l⟩ := exists_nat_ge (B / (ε / 2))
    exact ⟨M, fun x => by linarith [b ⟨x, rfl⟩, (div_le_iff₀ (half_pos e)).1 l]⟩
  induction M generalizing ψ with
  | zero => exact ⟨0, by simpa [p] using b⟩
  | succ M h =>
    obtain ⟨P, one, le, k, sub⟩ := exists_plateau (K := {x | ε ≤ ψ x}) (U := {x | ε / 2 < ψ x})
      (s.of_isClosed_subset (isClosed_le continuous_const c) fun x m => subset_tsupport _ (e.trans_le m).ne') (isOpen_lt continuous_const c) fun _ => (half_lt_self e).trans_le
    refine (h (ψ := fun x => ψ x - ε / 2 * P x) (by fun_prop) (s.sub k.mul_left) (fun x => ?_) fun x => ?_).elim fun φ a => ⟨φ + (ε / 2) • P, fun x => ?_⟩ <;>
      have := mul_nonneg e.le (le x).1
    · obtain z | n := eq_or_ne (P x) 0
      · simp [z, p]
      · nlinarith [(le x).2, show ε / 2 < ψ x from sub (subset_tsupport _ n)]
    · obtain l | l := le_total ε (ψ x)
      · have := b x
        rw [one x l]; push_cast at this; linarith
      · linarith [show 0 ≤ M * ε by positivity]
    · simp only [add_apply, smul_apply, smul_eq_mul]
      and_intros <;> linarith [(a x).1, (a x).2.1, (a x).2.2]

theorem exists_integral_le (i : Integrable ψ) (p : ∀ x, 0 ≤ ψ x) (e : 0 < ε) :
    ∃ φ : Test ι ℝ, ((∀ x, 0 ≤ φ x) ∧ HasCompactSupport φ) ∧ ∫ x, |ψ x - φ x| ≤ ε := by
  obtain ⟨g, s, l, c, j⟩ := i.exists_hasCompactSupport_integral_sub_le (half_pos e)
  obtain ⟨δ, d, m⟩ := exists_pos_mul_lt (half_pos e) (volume.real (tsupport g))
  obtain ⟨φ, h⟩ := exists_below c.abs s.abs (fun _ => abs_nonneg _) d
  have z (x : ι → 𝔸) (n : x ∉ tsupport g) : φ x = 0 := le_antisymm (by simpa [image_eq_zero_of_notMem_tsupport n] using (h x).2.1) (h x).1
  have a : Integrable fun x => ‖ψ x - g x‖ := (i.sub j).norm
  have b : Integrable ((tsupport g).indicator fun _ => δ) := (integrableOn_const s.measure_ne_top).integrable_indicator s.measurableSet
  refine ⟨φ, ⟨fun x => (h x).1, .intro s z⟩, (integral_mono (i.sub φ.integrable).abs (a.add b) fun x => ?_).trans ?_⟩
  · by_cases n : x ∈ tsupport g
    · have := abs_abs_sub_abs_le_abs_sub (ψ x) (g x)
      rw [abs_of_nonneg (p x), abs_le] at this
      simp only [Pi.add_apply, Pi.sub_apply, Set.indicator_of_mem n, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [this.1, this.2, (h x).2.1, (h x).2.2]
    · simp [n, z, image_eq_zero_of_notMem_tsupport n]
  · rw [integral_add' a b, integral_indicator_const _ s.measurableSet, smul_eq_mul]; linarith

variable (ι) in
theorem exists_countable_dense : ∃ D : Set (Test ι ℝ), D.Countable ∧ (∀ φ ∈ D, (∀ x, 0 ≤ φ x) ∧ HasCompactSupport φ) ∧
    ∀ ψ : (ι → 𝔸) → ℝ, Integrable ψ → (∀ x, 0 ≤ ψ x) → ∀ ε > 0, ∃ φ ∈ D, ∫ x, |ψ x - φ x| ≤ ε := by
  let S := {φ : Test ι ℝ // (∀ x, 0 ≤ φ x) ∧ HasCompactSupport φ}
  let f (φ : S) := φ.1.integrable.toL1
  let _ : TopologicalSpace S := .induced f inferInstance
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology S := TopologicalSpace.secondCountableTopology_induced _ _ f
  obtain ⟨D, c, d⟩ := TopologicalSpace.exists_countable_dense S
  refine ⟨Subtype.val '' D, c.image _, Set.forall_mem_image.2 fun φ _ => φ.2, fun ψ i p ε e => ?_⟩
  have k (φ : S) : ‖i.toL1 - f φ‖ = ∫ x, |ψ x - φ.1 x| := L1.norm_of_fun_eq_integral_norm (i.sub φ.1.integrable)
  obtain ⟨φ, a, b⟩ := exists_integral_le i p (half_pos e)
  obtain ⟨φ, m, l⟩ := d.exists_mem_open (U := {φ | ‖i.toL1 - f φ‖ < ε}) (isOpen_lt (continuous_const.sub continuous_induced_dom).norm continuous_const)
    ⟨⟨φ, a⟩, (k _).trans_lt (b.trans_lt (half_lt_self e))⟩
  exact ⟨φ.1, ⟨φ, m, rfl⟩, (k φ).ge.trans (le_of_lt l)⟩

end Grand.Test
