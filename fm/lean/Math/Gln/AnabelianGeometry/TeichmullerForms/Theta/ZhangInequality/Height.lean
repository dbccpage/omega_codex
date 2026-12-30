import Gln.AnabelianGeometry.TeichmullerForms.Theta.Height.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Zhang
open Filter MeasureTheory Real Transfer

def HeightLE (S : Set Qbar) (C : ℝ) : Prop :=
  ∃ c : Place → ℝ, Integrable c ∧ ∫ w, c w ≤ C ∧ ∀ᵐ w : Place, ∀ a ∈ S, w.abs a ≤ exp (c w)

variable {S T : Set Qbar} {C H : ℝ} {ι : Type} [Fintype ι] {E : Qbar}

theorem HeightLE.subset (h : HeightLE S C) (hT : T ⊆ S) : HeightLE T C :=
  h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.mono fun _ h a ha => h a (hT ha)⟩

theorem HeightLE.of_prod [Nonempty ι] (h : HeightLE S C) (hE : E ≠ 0)
    (hT : ∀ a ∈ T, ∃ e : ι → Qbar, ∏ i, e i = E ∧ ∀ i, a * e i ∈ S) : HeightLE T C := by
  obtain ⟨c, hc, hC, h⟩ := h
  have hi := (integrable_log_abs E).div_const (Fintype.card ι)
  refine ⟨_, hc.sub hi, by simpa [integral_sub hc hi, integral_div, integral_log_abs], h.mono fun w h a ha => ?_⟩
  obtain ⟨e, he, hS⟩ := hT a ha
  refine le_of_pow_le_pow_left₀ (Fintype.card_ne_zero (α := ι)) (exp_nonneg _) ?_
  rw [← exp_nat_mul, Pi.sub_apply, mul_sub, mul_div_cancel₀ _ (by simp), exp_sub, exp_log (w.abs.pos hE),
    le_div_iff₀ (w.abs.pos hE), exp_nat_mul]
  have : ∏ i, w.abs (a * e i) ≤ ∏ _i : ι, exp (c w) := by gcongr with i; exact h _ (hS i)
  simpa [Finset.prod_mul_distrib, ← he] using this

theorem HeightLE.div (h : HeightLE S C) (hE : E ≠ 0) : HeightLE ((· / E) '' S) C :=
  h.of_prod (ι := Unit) hE (Set.forall_mem_image.2 fun a ha => ⟨fun _ => E, by simpa [hE]⟩)

theorem HeightLE.insert (h : HeightLE S C) (h1 : 1 ∈ S) (hE : height E ≤ H) : HeightLE (insert E S) (C + H) := by
  obtain ⟨c, hc, hC, h⟩ := h
  have hi := integrable_posLog_abs E
  refine ⟨_, hc.add hi, (integral_add hc hi).trans_le (add_le_add hC hE), h.mono fun w h => Set.forall_mem_insert.2
    ⟨(le_exp_log _).trans (exp_le_exp.2 (le_add_of_nonneg_of_le (by simpa using h 1 h1) (le_max_right _ _))),
      fun a ha => (h a ha).trans (exp_le_exp.2 (le_add_of_nonneg_right posLog_nonneg))⟩⟩

theorem HeightLE.union_range (h : HeightLE S C) (h1 : 1 ∈ S) {a : ι → Qbar} {H : ι → ℝ}
    (ha : ∀ i, height (a i) ≤ H i) : HeightLE (S ∪ Set.range a) (C + ∑ i, H i) := by
  rw [← Set.image_univ, ← Finset.coe_univ]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simpa
  | cons i s hi ih => simpa [Set.image_insert_eq, add_assoc, add_comm (H i)] using ih.insert (.inl h1) (ha i)

theorem mul_measure_le_integral (hE : E ≠ 0) {c : Place → ℝ} (hc : Integrable c)
    (h : ∀ᵐ w : Place, w.abs E ≤ exp (c w)) {s : Set Embedding} (hH : 0 ≤ H)
    (hs : ∀ᵐ σ : Embedding, σ ∈ s → ‖σ E‖ ≤ exp (c σ.place - H)) : H * volume.real s ≤ ∫ w, c w := by
  have hi := (hc.sub (integrable_log_abs E)).abs
  calc _ ≤ H * volume.real {σ : Embedding | H ≤ |c σ.place - log (σ.place.abs E)|} :=
        mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (hs.mono fun σ h hσ =>
          (le_sub_comm.1 ((log_le_iff_le_exp (σ.place.abs.pos hE)).2 (h hσ))).trans (le_abs_self _)))) hH
    _ ≤ _ := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => abs_nonneg _) (Embedding.integrable_place hi) H
    _ ≤ _ := Embedding.integral_place_le hi fun _ => abs_nonneg _
    _ = ∫ w, c w - log (w.abs E) := integral_congr_ae <| h.mono fun w h =>
        abs_of_nonneg (sub_nonneg.2 ((log_le_iff_le_exp (w.abs.pos hE)).2 h))
    _ = _ := by rw [integral_sub hc (integrable_log_abs E), integral_log_abs, sub_zero]

end MainClauses.AnabelianReciprocity.Forms.Theta.Zhang
