import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.EigenvectorExpansion.HolomorphicLimits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ApproximateIndicators.UnionsOfDiscs

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigenvectorExpansion
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.DiscClassDeformation.ComponentNorms AbsoluteGrothendieck.DiscClassDeformation.ApproximateIndicators AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm Polynomial Filter Topology
open scoped MvPowerSeries.WithPiTopology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {μ : ℝ}

open Classical in
theorem exists_polynomial_approx_disc_indicator (hμ : 0 < μ) {Γ : Finset CC} (hF : Far Γ μ) : ∃ e : CC → ℕ → CC[X], ∀ γ ∈ Γ, ∀ N : ℕ, ∀ γ' ∈ Γ,
    discGaussNorm γ' μ (e γ N - if γ' = γ then 1 else 0) ≤ 1 / ((N : ℝ) + 1) := by
  have : ∀ γ ∈ Γ, ∀ N : ℕ, ∃ e : CC[X], ∀ γ' ∈ Γ,
      discGaussNorm γ' μ (e - if γ' = γ then 1 else 0) ≤ 1 / ((N : ℝ) + 1) := fun γ hγ N => by
    obtain ⟨e, h1, h2⟩ := exists_polynomial_approx_indicator hμ {γ} (Γ.erase γ) (1 / ((N : ℝ) + 1)) (fun a ha b hb => by
      rw [Finset.mem_singleton.mp ha]
      exact hF γ hγ b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm) Nat.one_div_pos_of_nat
    refine ⟨e, fun γ' h' => ?_⟩
    split_ifs with hh
    · rw [hh]; exact (polyBoundOnDiscs_singleton_iff hμ _ _ _).mp h1
    · rw [sub_zero]; exact (polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ _ _ _).mp h2 γ' (Finset.mem_erase.mpr ⟨hh, h'⟩)
  choose! e he using this
  exact ⟨e, he⟩

theorem discGaussNorm_sum_le (hμ : 0 < μ) (c : CC) {ι : Type} (s : Finset ι) (F : ι → CC[X]) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ x ∈ s, discGaussNorm c μ (F x) ≤ B) : discGaussNorm c μ (∑ x ∈ s, F x) ≤ B :=
  Finset.sum_induction F (fun f => discGaussNorm c μ f ≤ B)
    (fun _ _ h1 h2 => (discGaussNorm_add hμ _ _ _).trans (max_le h1 h2)) (by rw [discGaussNorm_zero₂ hμ]; exact hB) hF

variable [CharZero CC] [CompleteSpace CC] {m h k : ℕ} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC}
  {r : Fin (m + 1) → ℝ}

theorem exists_disc_components_tendsto_sum_eq (G : Rg β r) (hμ : 0 < μ) {Γ : Finset CC} (hF : Far Γ μ) {K : ℝ} (hK : 0 < K)
    (V : CC[X] →ₗ[CC] (Fin k → PS m CC))
    (hV : ∀ (P : CC[X]) (B : ℝ), 0 ≤ B → (∀ γ ∈ Γ, discGaussNorm γ μ P ≤ B) → ∀ i, HLe β r (V P i) (K * B)) :
    ∃ (e : CC → ℕ → CC[X]) (u : CC → ℕ → Fin k → PS m CC), (∀ γ ∈ Γ, ∀ j,
      Tendsto (fun N => V ((X - C γ) ^ j * e γ N)) atTop (𝓝 (u γ j)) ∧ ∀ i, HLe β r (u γ j i) (K * μ ^ j)) ∧
      V 1 = ∑ γ ∈ Γ, u γ 0 := by
  classical
  obtain ⟨e, he⟩ := exists_polynomial_approx_disc_indicator hμ hF
  have ht : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h0 : ∀ N : ℕ, 0 ≤ 1 / ((N : ℝ) + 1) := fun N => Nat.one_div_pos_of_nat.le
  have key : ∀ γ ∈ Γ, ∀ j, ∀ i, ∃ g, HLe β r g (K * μ ^ j) ∧
      Tendsto (fun N => V ((X - C γ) ^ j * e γ N) i) atTop (𝓝 g) := fun γ hγ j i => by
    set Q : CC[X] := (X - C γ) ^ j with hQ
    set B : ℝ := ∑ γ' ∈ Γ, discGaussNorm γ' μ Q
    have hB : ∀ γ' ∈ Γ, discGaussNorm γ' μ Q ≤ B := fun γ' h' =>
      Finset.single_le_sum (f := fun γ' => discGaussNorm γ' μ Q) (fun _ _ => discGaussNorm_nonneg₃ hμ _ _) h'
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => discGaussNorm_nonneg₃ hμ _ _
    have htB : Tendsto (fun N : ℕ => B * (1 / ((N : ℝ) + 1))) atTop (𝓝 0) := by simpa using ht.const_mul B
    refine exists_holomorphic_limit G _ (fun N => K * (B * (1 / ((N : ℝ) + 1)))) (fun N => mul_nonneg hK.le (mul_nonneg hB0 (h0 N)))
      (fun N => ?_) (by simpa using htB.const_mul K) (by positivity) ?_
    · rw [← Pi.sub_apply, ← map_sub, ← mul_sub]
      refine hV _ _ (mul_nonneg hB0 (h0 N)) (fun γ' h' => ?_) i
      rw [discGaussNorm_mul₂ hμ]
      refine mul_le_mul (hB γ' h') ?_ (discGaussNorm_nonneg₃ hμ _ _) hB0
      rw [← sub_sub_sub_cancel_right _ _ (if γ' = γ then 1 else 0)]
      refine (discGaussNorm_sub hμ _ _ _).trans (max_le ((he γ hγ _ γ' h').trans ?_) (he γ hγ _ γ' h'))
      exact Nat.one_div_le_one_div (Nat.le_succ N)
    · filter_upwards [htB.eventually (ge_mem_nhds (pow_pos hμ j))] with N hN
      refine hV _ _ (pow_pos hμ j).le (fun γ' h' => ?_) i
      rw [← sub_add_cancel (e γ N) (if γ' = γ then 1 else 0), mul_add]
      refine (discGaussNorm_add hμ _ _ _).trans (max_le ?_ ?_)
      · rw [discGaussNorm_mul₂ hμ]
        exact (mul_le_mul (hB γ' h') (he γ hγ _ γ' h') (discGaussNorm_nonneg₃ hμ _ _) hB0).trans hN
      · split_ifs with hh
        · rw [mul_one, hh, hQ, discGaussNorm_pow hμ, discGaussNorm_X_sub_self hμ]
        · rw [mul_zero, discGaussNorm_zero₂ hμ]; exact (pow_pos hμ j).le
  choose! u hu hut using key
  refine ⟨e, u, fun γ hγ j => ⟨tendsto_pi_nhds.mpr (hut γ hγ j), hu γ hγ j⟩, funext fun i => ?_⟩
  have h1 := tendsto_finsetSum Γ fun γ hγ => hut γ hγ 0 i
  have h2 := tendsto_zero_of_holomorphic_bound G (fun N => V (∑ γ ∈ Γ, e γ N - 1) i) (fun N => K * (1 / ((N : ℝ) + 1)))
    (fun N => mul_nonneg hK.le (h0 N)) (fun N => hV _ _ (h0 N) (fun γ' h' => by
      have : ∑ γ ∈ Γ, e γ N - 1 = ∑ γ ∈ Γ, (e γ N - if γ' = γ then 1 else 0) := by
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos h']
      rw [this]
      exact discGaussNorm_sum_le hμ _ _ _ (h0 N) fun γ hγ => he γ hγ N γ' h') i) (by simpa using ht.const_mul K)
  have h3 := h1.sub h2
  simp only [pow_zero, one_mul, map_sub, map_sum, Pi.sub_apply, Finset.sum_apply, sub_sub_cancel, sub_zero] at h3
  rw [Finset.sum_apply]
  exact tendsto_nhds_unique tendsto_const_nhds h3

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.EigenvectorExpansion
