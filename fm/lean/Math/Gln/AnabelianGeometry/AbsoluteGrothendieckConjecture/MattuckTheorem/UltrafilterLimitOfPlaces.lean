import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.ValuesAndClasses

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Filter Topology
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
noncomputable section
variable {C : Type} [NontriviallyNormedField C] [IsAlgClosed C] [CharZero C] {X : Cv C}

def lm_O (𝓤 : Ultrafilter ℕ) (W : ℕ → Place C X.F) : ValuationSubring X.F where
  carrier := {f | ∃ R : ℝ, ∀ᶠ n : ℕ in (𝓤 : Filter ℕ), ∃ c : C, Val (W n) f c ∧ ‖c‖ ≤ R}
  zero_mem' := ⟨0, Eventually.of_forall fun n => ⟨0, place_val_zero _, by simp⟩⟩
  one_mem' := ⟨1, Eventually.of_forall fun n => ⟨1, place_val_one _, by simp⟩⟩
  add_mem' := fun ⟨R, h⟩ ⟨S, k⟩ => ⟨R + S, (h.and k).mono fun n ⟨⟨c, h1, h2⟩, ⟨d, k1, k2⟩⟩ =>
    ⟨c + d, place_val_add₂ h1 k1, (norm_add_le c d).trans (add_le_add h2 k2)⟩⟩
  mul_mem' := fun ⟨R, h⟩ ⟨S, k⟩ => ⟨R * S, (h.and k).mono fun n ⟨⟨c, h1, h2⟩, ⟨d, k1, k2⟩⟩ =>
    ⟨c * d, place_val_mul₃ h1 k1, by
      rw [norm_mul]; exact mul_le_mul h2 k2 (norm_nonneg _) ((norm_nonneg _).trans h2)⟩⟩
  neg_mem' := fun ⟨R, h⟩ => ⟨R, h.mono fun n ⟨c, h1, h2⟩ => ⟨-c, place_val_neg h1, by rwa [norm_neg]⟩⟩
  mem_or_inv_mem' := fun f => by
    rcases 𝓤.em (fun n : ℕ => ∃ c : C, Val (W n) f c ∧ ‖c‖ ≤ 1) with h | h
    · exact Or.inl ⟨1, h⟩
    · refine Or.inr ⟨1, h.mono fun n hn => ?_⟩
      by_cases hf : f ∈ (W n).1
      · have h1 : 1 < ‖vl (W n) f‖ := not_le.1 fun h2 => hn ⟨_, val_vl_of_mem hf, h2⟩
        refine ⟨_, place_val_inv₂ (val_vl_of_mem hf) (norm_pos_iff.1 (one_pos.trans h1)), ?_⟩
        rw [norm_inv]; exact inv_le_one_of_one_le₀ h1.le
      · exact ⟨0, place_val_inv_zero_of_not_mem hf, by simp⟩

theorem lm_mem {𝓤 : Ultrafilter ℕ} {W : ℕ → Place C X.F} {f : X.F} : f ∈ lm_O 𝓤 W ↔
    ∃ R : ℝ, ∀ᶠ n : ℕ in (𝓤 : Filter ℕ), ∃ c : C, Val (W n) f c ∧ ‖c‖ ≤ R := Iff.rfl

variable [IsUltrametricDist C] [CompleteSpace C] (X) in
theorem limitSetNonemptyStable_holds : LimitProperties X := by
  intro 𝓤 W s α hs h1 h2
  have hc : ∀ c : C, algebraMap C X.F c ∈ lm_O 𝓤 W := fun c =>
    ⟨‖c‖, Eventually.of_forall fun n => ⟨c, place_val_algebraMap _ c, le_rfl⟩⟩
  have hne : lm_O 𝓤 W ≠ ⊤ := fun h => by
    have h3 : (s - algebraMap C X.F α)⁻¹ ∈ lm_O 𝓤 W := by rw [h]; trivial
    obtain ⟨R, h4⟩ := lm_mem.1 h3
    have h5 : Tendsto (fun n : ℕ => ‖vl (W n) s - α‖ * R) 𝓤 (𝓝 (0 * R)) :=
      (tendsto_iff_norm_sub_tendsto_zero.1 h2).mul_const R
    rw [zero_mul] at h5
    obtain ⟨n, ⟨k1, c, k2, k3⟩, k4⟩ := ((h1.and h4).and (h5.eventually (gt_mem_nhds one_pos))).exists
    have k5 := place_val_mul₃ (place_val_sub (val_vl_of_mem k1) (place_val_algebraMap _ α)) k2
    rw [mul_inv_cancel₀ (sub_ne_zero.2 hs)] at k5
    have k6 := congrArg norm (place_val_unique₃ k5 (place_val_one _))
    rw [norm_mul, norm_one] at k6
    have := mul_le_mul_of_nonneg_left k3 (norm_nonneg (vl (W n) s - α))
    linarith
  refine ⟨⟨lm_O 𝓤 W, hc, hne⟩, fun f hf => ?_⟩
  obtain ⟨R, h3⟩ := lm_mem.1 hf
  have h4 : ∀ᶠ n : ℕ in (𝓤 : Filter ℕ), f ∈ (W n).1 := h3.mono fun n ⟨_, h, _⟩ => mem_place_of_val₈ h
  refine ⟨h4, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  set d : C := vl (⟨lm_O 𝓤 W, hc, hne⟩ : Place C X.F) f with hd
  have h5 : (lm_O 𝓤 W).valuation (f - algebraMap C X.F d) < 1 := val_vl_of_mem (W := ⟨lm_O 𝓤 W, hc, hne⟩) hf
  by_contra h6
  rw [← Ultrafilter.eventually_not] at h6
  have h7 : ∀ᶠ n : ℕ in (𝓤 : Filter ℕ), Val (W n) (f - algebraMap C X.F d) (vl (W n) f - d) ∧ ε ≤ ‖vl (W n) f - d‖ :=
    (h4.and h6).mono fun n hn => ⟨place_val_sub (val_vl_of_mem hn.1) (place_val_algebraMap _ d), by rw [← dist_eq_norm]; exact not_lt.1 hn.2⟩
  have h8 : (f - algebraMap C X.F d)⁻¹ ∈ lm_O 𝓤 W := ⟨ε⁻¹, h7.mono fun n hn =>
    ⟨_, place_val_inv₂ hn.1 (norm_pos_iff.1 (hε.trans_le hn.2)), by rw [norm_inv]; exact inv_anti₀ hε hn.2⟩⟩
  obtain ⟨n, k1, k2⟩ := h7.exists
  have h9 := (ne_zero_and_ord_eq_zero_of_val_ne_zero k1 (norm_pos_iff.1 (hε.trans_le k2))).1
  have h10 := ((lm_O 𝓤 W).valuation_le_one_iff _).2 h8
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h9))] at h10
  exact absurd h5 (not_lt.2 h10)

end
end AbsoluteGrothendieck.CurvePlaceCharts
