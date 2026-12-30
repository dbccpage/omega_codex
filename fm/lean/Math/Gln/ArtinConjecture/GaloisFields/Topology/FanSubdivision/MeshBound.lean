import Gln.ArtinConjecture.GaloisFields.Topology.FanSubdivision.Diameters

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinGaloisProofs.FanDerivedSubdivision
open Classical ArtinGalois.TFan ArtinGaloisProofs.FanCommonRefinement

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ω : Set E} {𝒜 : Set (Finset E)}

theorem mesh [FiniteDimensional ℝ E] (hΩ : OpenCone Ω) (hA : SetFan Ω 𝒜) (n : E → ℕ) :
    ∀ s, ∀ ρ ∈ K 𝒜 n s, ∀ j ≤ s, (∀ v ∈ cr 𝒜 ρ, j ≤ n v) →
      ∀ u ∈ ρ, ∀ w ∈ ρ, ‖u - w‖ ≤ cc E ^ j * dF (cr 𝒜 ρ) := by
  intro s
  induction s with
  | zero =>
    intro ρ hρ j hj _ u hu w hw
    have e : cr 𝒜 ρ = ρ := carrier_eq_of_pos hΩ hA hρ (avg_pos (hA.ne ρ hρ))
    rw [e, Nat.le_zero.1 hj, pow_zero, one_mul]
    exact norm_sub_le_diameter hu hw
  | succ s ih =>
    obtain ⟨F, P⟩ := stage hΩ hA n s
    have frz : ∀ σ ∈ K 𝒜 n s, ¬ Up 𝒜 n s σ → ∀ j, (∀ v ∈ cr 𝒜 σ, j ≤ n v) → j ≤ s := by
      intro σ hσ hU j hj
      obtain ⟨v, hv⟩ := hA.ne _ (P σ hσ).1
      by_contra hlt
      exact hU ⟨v, hv, by have := hj v hv; omega⟩
    rintro _ ⟨hne, σ, l, h, rfl⟩ j hj hjv
    rcases l with _ | ⟨τ, l⟩
    · rw [S_nil] at hne hjv ⊢
      rcases h.base with rfl | ⟨hσ, hU⟩
      · exact absurd hne (by simp)
      · exact ih σ hσ j (frz σ hσ hU j hjv) hjv
    · have hcr := cr_S_eq_cr_top hΩ hA n s h hne
      rw [hcr] at hjv ⊢
      change ∀ v ∈ cr 𝒜 τ, j ≤ n v at hjv
      change ∀ u ∈ S avg σ (τ :: l), ∀ w ∈ S avg σ (τ :: l), ‖u - w‖ ≤ cc E ^ j * dF (cr 𝒜 τ)
      obtain ⟨hσt, hlt⟩ := h.sub_top
      change σ ⊆ τ at hσt
      change ∀ d ∈ τ :: l, d ⊆ τ at hlt
      have hdK : ∀ d ∈ τ :: l, d ∈ K 𝒜 n s := fun d hd => (h.mem d hd).1
      have δd : ∀ d ∈ τ :: l, ∀ u ∈ d, ∀ w ∈ d, ‖u - w‖ ≤ cc E ^ (j - 1) * dF (cr 𝒜 τ) := by
        intro d hd u hu w hw
        have hsub := Spec.mono hΩ hA F P (hdK d hd) (hdK τ List.mem_cons_self) (hlt d hd)
        calc ‖u - w‖ ≤ cc E ^ (j - 1) * dF (cr 𝒜 d) :=
              ih d (hdK d hd) (j - 1) (by omega)
                (fun v hv => by have := hjv v (hsub hv); omega) u hu w hw
          _ ≤ cc E ^ (j - 1) * dF (cr 𝒜 τ) :=
              mul_le_mul_of_nonneg_left (diameter_mono hsub) (pow_nonneg cc_nonneg _)
      have cardd : ∀ d ∈ τ :: l, d.card ≤ Module.finrank ℝ E :=
        fun d hd => card_le_rank (F.li d (hdK d hd))
      have step : cc E * (cc E ^ (j - 1) * dF (cr 𝒜 τ)) ≤ cc E ^ j * dF (cr 𝒜 τ) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (cc_step j) (diameter_nonneg _)
      have A1 : ∀ d ∈ τ :: l, ∀ q ∈ d, ‖avg d - q‖ ≤ cc E ^ j * dF (cr 𝒜 τ) := fun d hd q hq =>
        (shrink (F.ne d (hdK d hd)) (cardd d hd) (δd d hd) hq).trans step
      have A2 : ∀ d ∈ τ :: l, ∀ d' ∈ τ :: l, d' ⊆ d →
          ‖avg d - avg d'‖ ≤ cc E ^ j * dF (cr 𝒜 τ) := fun d hd d' hd' hs =>
        (shrink2 (F.ne d (hdK d hd)) (F.ne d' (hdK d' hd')) hs (cardd d hd) (δd d hd)).trans step
      have B : ∀ p ∈ σ, ∀ q ∈ σ, ‖p - q‖ ≤ cc E ^ j * dF (cr 𝒜 τ) := by
        intro p hp q hq
        rcases h.base with rfl | ⟨hσ, hU⟩
        · simp at hp
        · have hsub := Spec.mono hΩ hA F P hσ (hdK τ List.mem_cons_self) hσt
          have hj' : ∀ v ∈ cr 𝒜 σ, j ≤ n v := fun v hv => hjv v (hsub hv)
          calc ‖p - q‖ ≤ cc E ^ j * dF (cr 𝒜 σ) := ih σ hσ j (frz σ hσ hU j hj') hj' p hp q hq
            _ ≤ _ := mul_le_mul_of_nonneg_left (diameter_mono hsub) (pow_nonneg cc_nonneg _)
      intro u hu w hw
      rcases mem_S hu with hu | ⟨d, hd, rfl⟩ <;> rcases mem_S hw with hw | ⟨d', hd', rfl⟩
      · exact B u hu w hw
      · rw [norm_sub_rev]
        exact A1 d' hd' u (h.sub d' hd' hu)
      · exact A1 d hd w (h.sub d hd hw)
      · rcases eq_or_rel_or_rel_of_pairwise h.chain d hd d' hd' with rfl | hlt' | hlt'
        · simp [mul_nonneg (pow_nonneg cc_nonneg _) (diameter_nonneg _)]
        · exact A2 d hd d' hd' hlt'.subset
        · rw [norm_sub_rev]
          exact A2 d' hd' d hd hlt'.subset

end ArtinGaloisProofs.FanDerivedSubdivision
