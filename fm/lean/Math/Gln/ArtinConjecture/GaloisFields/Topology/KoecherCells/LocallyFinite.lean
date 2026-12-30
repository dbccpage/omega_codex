import Gln.ArtinConjecture.GaloisFields.Topology.KoecherCells.LowerBound

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinGaloisProofs.HullLocallyFinite
open Classical Pointwise ArtinGalois.TFan ArtinGalois.TFanR Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem main (hA : KoecherMinimumAttained) {Ω S : Set E} (h : KoecherHypotheses Ω S) (x : E) (hx : x ∈ Ω) : ∃ N ∈ 𝓝 x,
    {F | F ∈ argminCells Ω S ∧ ∃ t : ℝ, 0 < t ∧ (t • (convexHull ℝ (↑F : Set E)) ∩ N).Nonempty}.Finite := by
  obtain ⟨-, ⟨ξ₀, hξ₀⟩, -, -, hxU⟩ := ArtinGalois.TFanR.dualOpen_holds E Ω h.cone
  obtain ⟨δ, hδ, U, hU, -, hUb⟩ := hxU x hx
  have h0 : (0 : E) ∉ Ω := h.cone.2.2.2.1
  have hne : ∀ v ∈ Ω, v ≠ 0 := fun v hv hv0 => h0 (hv0 ▸ hv)
  have hℓ₀ : ∀ v ∈ closure Ω, v ≠ 0 → 0 < (innerSL ℝ ξ₀) v := by
    intro v hv hv0; rw [innerSL_apply_apply]; exact hξ₀ v hv hv0
  obtain ⟨-, s₁, hs₁S, hs₁min⟩ := hA E Ω S h (innerSL ℝ ξ₀) hℓ₀
  have hm₀ : 0 < inner ℝ ξ₀ s₁ := hξ₀ s₁ (subset_closure (h.sub hs₁S)) (hne _ (h.sub hs₁S))
  have hmin : ∀ u ∈ S, inner ℝ ξ₀ s₁ ≤ inner ℝ ξ₀ u := fun u hu => by
    simpa [innerSL_apply_apply] using hs₁min u hu
  have hξ₀ne : ξ₀ ≠ 0 := by rintro rfl; simp at hm₀
  set m₀ := inner ℝ ξ₀ s₁
  set B := ‖ξ₀‖ * (‖x‖ + 1) with hBdef
  have hB : 0 < B := mul_pos (norm_pos_iff.mpr hξ₀ne) (by positivity)
  refine ⟨U ∩ Metric.ball x 1, inter_mem hU (Metric.ball_mem_nhds x one_pos), ?_⟩
  set C := {F | F ∈ argminCells Ω S ∧ ∃ t : ℝ, 0 < t ∧
    (t • (convexHull ℝ (↑F : Set E)) ∩ (U ∩ Metric.ball x 1)).Nonempty} with hCdef
  have key : ∃ R : ℝ, ∀ F ∈ C, ∀ s ∈ F, ‖s‖ ≤ R := by
    by_contra hcon
    simp only [not_exists, not_forall, not_le] at hcon
    choose Fn hFn sn hsn hlt using fun n : ℕ => hcon ((n : ℝ) + 1)
    choose an han1 han2 han3 using fun n => (cell_vec h.sub h0 (hFn n).1).2
    have hsnS : ∀ n, sn n ∈ S := fun n => (cell_vec h.sub h0 (hFn n).1).1 (Finset.mem_coe.mpr (hsn n))
    have hsnpos : ∀ n, 0 < ‖sn n‖ := fun n => by
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      linarith [hlt n]
    have hsn0 : ∀ n, sn n ≠ 0 := fun n => norm_pos_iff.mp (hsnpos n)
    set un := fun n => ‖sn n‖⁻¹ • sn n with hundef
    have hunΩ : ∀ n, un n ∈ Ω := fun n =>
      h.cone.2.2.2.2.1 _ (h.sub (hsnS n)) _ (inv_pos.mpr (hsnpos n))
    have hun1 : ∀ n, ‖un n‖ = 1 := fun n => norm_smul_inv_norm (hsn0 n)
    have hmem : ∀ n, (an n, un n) ∈ Metric.closedBall (0 : E) 1 ×ˢ Metric.closedBall (0 : E) 1 :=
      fun n => ⟨by simp [han1 n], by simp [hun1 n]⟩
    obtain ⟨⟨aa, uu⟩, -, φ, hφ, hlim⟩ :=
      ((isCompact_closedBall (0 : E) 1).prod (isCompact_closedBall (0 : E) 1)).tendsto_subseq hmem
    have ha : Tendsto (fun n => an (φ n)) atTop (𝓝 aa) := (continuous_fst.tendsto _).comp hlim
    have hu : Tendsto (fun n => un (φ n)) atTop (𝓝 uu) := (continuous_snd.tendsto _).comp hlim
    have huu1 : ‖uu‖ = 1 := by
      have h1 := hu.norm
      have h2 : (fun n => ‖un (φ n)‖) = fun _ => (1 : ℝ) := funext fun n => hun1 _
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    have huuΩ : uu ∈ closure Ω := mem_closure_of_tendsto hu (Eventually.of_forall fun n => hunΩ _)
    have huu0 : uu ≠ 0 := by intro h'; rw [h', norm_zero] at huu1; exact zero_ne_one huu1
    have haapos : ∀ v ∈ Ω, 0 ≤ inner ℝ aa v := fun v hv =>
      ge_of_tendsto (ha.inner (𝕜 := ℝ) tendsto_const_nhds)
        (Eventually.of_forall fun n => (han2 (φ n) v (subset_closure hv) (hne v hv)).le)
    have hau0 : inner ℝ aa uu = 0 := by
      have hT := ha.inner (𝕜 := ℝ) hu
      apply le_antisymm
      · have hg := ((tendsto_one_div_add_atTop_nhds_zero_nat).const_mul ‖s₁‖).comp hφ.tendsto_atTop
        rw [mul_zero] at hg
        refine le_of_tendsto_of_tendsto' hT hg fun n => ?_
        simp only [Function.comp]
        have hb1 : inner ℝ (an (φ n)) (un (φ n)) = ‖sn (φ n)‖⁻¹ * inner ℝ (an (φ n)) (sn (φ n)) := by
          simp only [hundef, real_inner_smul_right]
        have hb2 : inner ℝ (an (φ n)) (sn (φ n)) ≤ ‖s₁‖ := by
          calc inner ℝ (an (φ n)) (sn (φ n)) ≤ inner ℝ (an (φ n)) s₁ := han3 _ _ (hsn _) _ hs₁S
            _ ≤ ‖an (φ n)‖ * ‖s₁‖ := real_inner_le_norm _ _
            _ = ‖s₁‖ := by rw [han1, one_mul]
        have hb3 : ‖sn (φ n)‖⁻¹ ≤ 1 / ((φ n : ℝ) + 1) := by
          rw [one_div]; exact inv_anti₀ (by positivity) (hlt _).le
        have hb4 : 0 ≤ inner ℝ (an (φ n)) (sn (φ n)) :=
          (han2 _ _ (subset_closure (h.sub (hsnS _))) (hsn0 _)).le
        rw [hb1]
        calc ‖sn (φ n)‖⁻¹ * inner ℝ (an (φ n)) (sn (φ n)) ≤ ‖sn (φ n)‖⁻¹ * ‖s₁‖ :=
              mul_le_mul_of_nonneg_left hb2 (inv_nonneg.mpr (norm_nonneg _))
          _ ≤ 1 / ((φ n : ℝ) + 1) * ‖s₁‖ := mul_le_mul_of_nonneg_right hb3 (norm_nonneg _)
          _ = ‖s₁‖ * (1 / ((φ n : ℝ) + 1)) := by ring
      · exact ge_of_tendsto hT (Eventually.of_forall fun n =>
          (han2 _ _ (subset_closure (hunΩ _)) (hne _ (hunΩ _))).le)
    set c := δ * m₀ / B with hcdef
    have hc : 0 < c := by positivity
    obtain ⟨s, hsS, hslt⟩ := h.bd (innerSL ℝ aa)
      (fun v hv => by rw [innerSL_apply_apply]; exact haapos v hv)
      ⟨uu, huuΩ, huu0, by rw [innerSL_apply_apply]; exact hau0⟩ c hc
    rw [innerSL_apply_apply] at hslt
    obtain ⟨n, hn⟩ := ((ha.inner (𝕜 := ℝ) (tendsto_const_nhds (x := s))).eventually (gt_mem_nhds hslt)).exists
    obtain ⟨-, t, ht, z, hz⟩ := hFn (φ n)
    have hlow := lower hδ hUb hm₀ hmin (cell_vec h.sub h0 (hFn (φ n)).1).1 ht hz.1 hz.2
      (han1 _) (han2 _) (han3 _) (hsn (φ n))
    have hle := han3 (φ n) _ (hsn (φ n)) s hsS
    have : c ≤ inner ℝ (an (φ n)) (sn (φ n)) := by
      rw [hcdef, div_le_iff₀ hB]; exact hlow
    linarith
  obtain ⟨R, hR⟩ := key
  have hfin : (S ∩ Metric.closedBall 0 R).Finite := h.lf _ (isCompact_closedBall 0 R)
  refine (hfin.finite_subsets.preimage Finset.coe_injective.injOn).subset ?_
  intro F hF
  simp only [Set.mem_preimage]
  intro s hs
  exact ⟨(cell_vec h.sub h0 hF.1).1 hs, mem_closedBall_zero_iff.mpr (hR F hF s hs)⟩

end ArtinGaloisProofs.HullLocallyFinite

theorem ArtinGalois.TFanR.koecherLocallyFinite_holds : ArtinGalois.TFanR.KoecherLocallyFinite := by
  unfold ArtinGalois.TFanR.KoecherLocallyFinite
  intro hA E _ _ _ Ω S h x hx
  exact ArtinGaloisProofs.HullLocallyFinite.main hA h x hx
