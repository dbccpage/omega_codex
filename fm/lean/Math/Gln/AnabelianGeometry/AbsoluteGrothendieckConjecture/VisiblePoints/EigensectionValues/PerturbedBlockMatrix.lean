import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigenvaluePerturbation.NearIdentityMatrix

namespace AbsoluteGrothendieck.W80.Span
open AbsoluteGrothendieck.W72.Core Matrix Filter Topology
noncomputable section
variable {K : Type} [NontriviallyNormedField K] {R : ℕ}

theorem block_column_near_span_perturbed {ι : Type} [Fintype ι] [DecidableEq ι] (Y : Matrix (Fin R) ι K) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (Φ G H : Matrix ι ι K), (∀ i j, ‖(Φ - 1) i j‖ ≤ κ) → G * H = 1 → ∀ S0 S1 : Finset ι,
      (∀ i j, (Φ * G) i j ≠ 0 → (i ∈ S0 ↔ j ∈ S1)) → ∀ i ∈ S0,
      ∃ v ∈ Submodule.span K {v : Fin R → K | ∃ j ∈ S1, v = fun r => (Y * G) r j}, ∀ r, ‖v r - Y r i‖ ≤ ε := by
  set A : ℝ := ∑ r', ∑ k, ‖Y r' k‖ with hA
  have hA0 : 0 ≤ A := by positivity
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := by positivity
  have ht : Tendsto (fun κ : ℝ => n * κ) (𝓝 0) (𝓝 (n * 0)) := (continuous_const.mul continuous_id).tendsto 0
  have ht2 : Tendsto (fun κ : ℝ => A * (2 * (n * κ))) (𝓝 0) (𝓝 (A * (2 * (n * 0)))) :=
    (ht.const_mul 2).const_mul A
  simp only [mul_zero] at ht ht2
  obtain ⟨κ, ⟨h1, h2⟩, h0⟩ := ((((ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
    (ht2.eventually (ge_mem_nhds hε))).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
    self_mem_nhdsWithin).exists
  have h0' : 0 < κ := h0
  refine ⟨κ, h0', fun Φ G H hΦ hG S0 S1 hS i hi => ?_⟩
  obtain ⟨u, hu⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp (mulVec_injective_of_near_one Φ h0'.le hΦ h1)) (Pi.single i 1)
  have hc : (Φ * G) *ᵥ (H *ᵥ u) = Pi.single i 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hG, Matrix.mul_one, hu]
  set c : ι → K := fun j => if j ∈ S1 then (H *ᵥ u) j else 0 with hcd
  have hc' : Φ *ᵥ (G *ᵥ c) = Pi.single i 1 := by
    rw [Matrix.mulVec_mulVec]
    funext k
    by_cases hk : k ∈ S0
    · rw [← hc]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ S1
      · simp only [hcd, if_pos hj]
      · have : (Φ * G) k j = 0 := by
          by_contra h
          exact hj ((hS k j h).mp hk)
        show (Φ * G) k j * _ = (Φ * G) k j * _
        rw [this, zero_mul, zero_mul]
    · rw [Pi.single_eq_of_ne fun e : k = i => hk (e ▸ hi)]
      refine Finset.sum_eq_zero fun j _ => ?_
      show (Φ * G) k j * c j = 0
      by_cases hj : j ∈ S1
      · have : (Φ * G) k j = 0 := by
          by_contra h
          exact hk ((hS k j h).mpr hj)
        rw [this, zero_mul]
      · simp only [hcd, if_neg hj, mul_zero]
  have hb := norm_sub_le_of_mulVec_eq_of_near_one Φ h0'.le hΦ h1 _ _ (by rw [Pi.norm_single, norm_one]) hc'
  refine ⟨∑ j, c j • fun r => (Y * G) r j, Submodule.sum_mem _ fun j _ => ?_, fun r => ?_⟩
  · by_cases hj : j ∈ S1
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · simp only [hcd, if_neg hj, zero_smul, Submodule.zero_mem]
  · have e : (∑ j, c j • fun r => (Y * G) r j) r - Y r i = (Y *ᵥ (G *ᵥ c - Pi.single i 1)) r := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Pi.sub_apply, Finset.sum_apply]
      congr 1
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [e]
    exact (norm_mulVec_le_sum_norm_entries_mul Y _ r).trans ((mul_le_mul_of_nonneg_left hb hA0).trans h2)

end
end AbsoluteGrothendieck.W80.Span
