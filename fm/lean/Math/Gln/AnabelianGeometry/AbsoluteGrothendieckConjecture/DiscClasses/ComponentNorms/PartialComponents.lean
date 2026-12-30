import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ComponentNorms.PolesAndLimits

namespace AbsoluteGrothendieck.DiscClassDeformation.ComponentNorms
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries Filter Topology
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CharZero CC] {m h : ℕ} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}

open Classical in
def partialComponent (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])) (c : Fin h → ℤ_[p])
    (u : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC) : PS m CC :=
  ∑ a ∈ (Fintype.piFinset Ξ).filter (fun a => a 0 = c), expTransverseVariables (fun j => β j (a j)) * u a

theorem partialComponent_congr {c : Fin h → ℤ_[p]} {u v : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC}
    (e : ∀ a ∈ Fintype.piFinset Ξ, u a = v a) : partialComponent β Ξ c u = partialComponent β Ξ c v := by
  classical
  exact Finset.sum_congr rfl fun a ha => by rw [e a (Finset.mem_filter.mp ha).1]
theorem partialComponent_sub (c : Fin h → ℤ_[p]) (u v : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC) :
    partialComponent β Ξ c (fun a => u a - v a) = partialComponent β Ξ c u - partialComponent β Ξ c v := by
  simp only [partialComponent, mul_sub, Finset.sum_sub_distrib]
theorem sum_bracket_mul_eq_sum_exp_mul_partialComponent (u : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC) :
    ∑ a ∈ Fintype.piFinset Ξ, br β a * u a = ∑ c ∈ Ξ 0, ex (Pi.single 0 (β 0 c)) * partialComponent β Ξ c u := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Fintype.piFinset Ξ) (t := Ξ 0) (g := fun a => a 0)
    (fun a ha => Fintype.mem_piFinset.mp ha 0)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [partialComponent, Finset.mul_sum]
  refine Finset.sum_congr (by congr) fun a ha => ?_
  rw [← (Finset.mem_filter.mp ha).2, ← mul_assoc]
  exact congrArg (· * u a) (exp_eq_expFirstVariable_mul_expTransverseVariables fun j => β j (a j))
theorem G_D (c : Fin h → ℤ_[p]) (B : ℕ) (u : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC) :
    partialComponent β Ξ c (fun a => divSPowPart B (u a)) = divSPowPart B (partialComponent β Ξ c u) := by
  rw [partialComponent, partialComponent, divSPowPart_sum]
  exact Finset.sum_congr rfl fun a _ => (divSPowPart_mul_of_free_of_s B (coeff_expTransverseVariables_eq_zero _) _).symm
theorem G_M (c : Fin h → ℤ_[p]) (k : ℕ) (u : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC) :
    partialComponent β Ξ c (fun a => exponentRestriction (fun I => I 0 < k) (u a)) = exponentRestriction (fun I => I 0 < k) (partialComponent β Ξ c u) := by
  rw [partialComponent, partialComponent, exponentRestriction_sum]
  exact Finset.sum_congr rfl fun a _ => (exponentRestriction_lt_mul_of_degree_zero (fun I => I 0) (fun _ _ => rfl) k (coeff_expTransverseVariables_eq_zero _) _).symm
theorem normLe_truncation_partialComponent (hR : Rg β r) (Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])) (i : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (c : Fin h → ℤ_[p]) (u : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC) (K : ℝ), 0 ≤ K →
      (∀ a ∈ Fintype.piFinset Ξ, HasGaussNormLe r (u a) K) → HasGaussNormLe r (transverseTruncation i (partialComponent β Ξ c u)) (C * K) := by
  classical
  obtain ⟨C, hC, hb⟩ := normLe_transverseTruncation_expTransverseVariables_mul (additiveBoundedGenericRadii_forall_nonneg hR) i (Fintype.piFinset Ξ) (fun a j => β j (a j))
  refine ⟨C, hC, fun c u K hK hu => ?_⟩
  rw [partialComponent, transverseTruncation, exponentRestriction_sum]
  exact gaussLe_sum (additiveBoundedGenericRadii_forall_nonneg hR) _ _ (mul_nonneg hC.le hK) fun a ha =>
    hb a (Finset.mem_filter.mp ha).1 _ K (hu a (Finset.mem_filter.mp ha).1)
theorem G_lim (c : Fin h → ℤ_[p]) {f : ℕ → (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC}
    {u : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC} (hu : ∀ a ∈ Fintype.piFinset Ξ, ∀ I,
      Tendsto (fun N => coeff I (f N a)) atTop (𝓝 (coeff I (u a)))) (I : Fin (m + 1) →₀ ℕ) :
    Tendsto (fun N => coeff I (partialComponent β Ξ c (f N))) atTop (𝓝 (coeff I (partialComponent β Ξ c u))) := by
  classical
  simp only [partialComponent, map_sum, coeff_mul]
  exact tendsto_finsetSum _ fun a ha => tendsto_finsetSum _ fun q _ =>
    (hu a (Finset.mem_filter.mp ha).1 q.2).const_mul _
theorem coeff_partialComponent_eq_zero_of_memLocalizedIdealPower (hR : Rg β r) (hS : Sys β r Ξ) {i : ℕ} {z : LeafSeriesFractionField m CC} (hz : MemLocalizedIdealPower β r z i) {c : Fin h → ℤ_[p]}
    (hc : c ∈ Ξ 0) {I : Fin (m + 1) →₀ ℕ} (hI : dg I < i) : coeff I (partialComponent β Ξ c (holomorphicComponentPart β r Ξ z)) = 0 := by
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  obtain ⟨⟨K, B, g, e, hg⟩, h0⟩ := memLocalizedIdealPower_iff_laurentTruncation_eq_zero.mp hz
  have hT := truncation_eq_zero_of_fieldTruncation_eq_zero e h0
  obtain ⟨C, -, hb⟩ := normLe_truncation_partialComponent hR Ξ i
  have hL := component_le_of_HLe hR hS (le_max_right _ 0) (HLe_mono hg (le_max_left _ 0))
  have h1 : ∑ c ∈ Ξ 0, ex (Pi.single 0 (β 0 c)) * transverseTruncation i (partialComponent β Ξ c (seriesComponents β r Ξ g)) = 0 := by
    rw [← hT]
    conv_rhs => rw [(component_spec hR hS ⟨_, hg⟩).1]
    rw [sum_bracket_mul_eq_sum_exp_mul_partialComponent, transverseTruncation, exponentRestriction_sum]
    exact Finset.sum_congr rfl fun c _ => (T_e0 i (fun _ => β 0 c) _).symm
  have h2 := eq_zero_of_sum_expSeries_mul_eq_zero (extendsPadicNorm_of_norm_prime_eq_inv hR.np) (additiveBoundedGenericRadii_forall_pos hR) (Ξ 0) (fun c => (Pi.single 0 (β 0 c) : Fin (m + 1) → CC)) _
    (fun c _ => (hb c _ _ (le_max_right _ 0) hL).1) (fun j a ha b hb hne => by
      by_cases hj : j = 0
      · subst hj
        simp only [Pi.single_eq_same] at hne ⊢
        exact expConvergenceRadius_lt_of_representatives_ne hR hS 0 ha hb fun he => hne (by rw [he])
      · simp [hj] at hne) (fun a ha b hb he => by
      have e0 : β 0 a = β 0 b := by simpa using congrFun he 0
      exact (hS 0 a).unique ⟨ha, by simp [hom]⟩ ⟨hb, by simp [e0, hom]⟩) h1 c hc
  rw [partialComponent_congr (holomorphicComponentPart_eq_divSPowPart hR hS ⟨_, hg⟩ e), G_D, D_coeff]
  exact (exponentRestriction_eq_zero_iff _ _).mp h2 _ (by rw [dg_add₂, dg_single_zero, zero_add]; exact hI)
theorem exponentRestriction_holomorphicComponentPart_eq_zero (hR : Rg β r) (hS : Sys β r Ξ) {k : ℕ} {x : LeafSeriesFractionField m CC} (hx : MemPowerMulHolomorphic β r x k) :
    ∀ a ∈ Fintype.piFinset Ξ, exponentRestriction (fun I => I 0 < k) (holomorphicComponentPart β r Ξ x a) = 0 := fun a ha => by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [zpow_natCast, ← ik_X_zero_pow_mul, holomorphicPart_ik_eq_component hR hS (X_zero_pow_mul_mem_holomorphic hR k hy) a ha,
    component_eq_of_decomposition hR hS (cmp_X hR k (component_spec hR hS hy)) a ha]
  exact (exponentRestriction_eq_zero_iff _ _).mpr fun I hI => coeff_X_pow_lt _ _ _ hI
theorem coeff_partialComponent_eq_zero_of_memPowerMulHolomorphic (hR : Rg β r) (hS : Sys β r Ξ) {k : ℕ} {x : LeafSeriesFractionField m CC} (hx : MemPowerMulHolomorphic β r x k) (c : Fin h → ℤ_[p])
    {I : Fin (m + 1) →₀ ℕ} (hI : I 0 < k) : coeff I (partialComponent β Ξ c (holomorphicComponentPart β r Ξ x)) = 0 := by
  refine (exponentRestriction_eq_zero_iff (fun I => I 0 < k) _).mp ?_ I hI
  rw [← G_M, partialComponent_congr (exponentRestriction_holomorphicComponentPart_eq_zero hR hS hx)]
  simp [partialComponent]
theorem G_H_sub (hR : Rg β r) (hS : Sys β r Ξ) {x y : LeafSeriesFractionField m CC} (hx : MemLocalizationAwayS β r x) (hy : MemLocalizationAwayS β r y)
    (c : Fin h → ℤ_[p]) :
    partialComponent β Ξ c (holomorphicComponentPart β r Ξ (x - y)) = partialComponent β Ξ c (holomorphicComponentPart β r Ξ x) - partialComponent β Ξ c (holomorphicComponentPart β r Ξ y) := by
  rw [partialComponent_congr (holomorphicComponentPart_sub hR hS hx hy), partialComponent_sub]
theorem tendsto_coeff_partialComponent_zero (hR : Rg β r) (hS : Sys β r Ξ) {k : ℕ} {x : ℕ → LeafSeriesFractionField m CC} (hx : ∀ N, MemLocalizationAwayS β r (x N))
    (hy : ∀ i, ∃ y, MemPowerMulHolomorphicModIdeal β r y (k : ℤ) i ∧ EventuallyForAllEpsilon fun ε N => NormLeModIdealPower β r i (x N - y) ε) {c : Fin h → ℤ_[p]} (hc : c ∈ Ξ 0)
    {I : Fin (m + 1) →₀ ℕ} (hI : I 0 < k) :
    Tendsto (fun N => coeff I (partialComponent β Ξ c (holomorphicComponentPart β r Ξ (x N)))) atTop (𝓝 0) := by
  obtain ⟨y, hg, hs⟩ := hy (dg I + 1)
  have hyo := memLocalization_of_GO hR hg
  obtain ⟨z0, hz0, ho⟩ := hg
  obtain ⟨C, hC, hb⟩ := normLe_truncation_partialComponent hR Ξ (dg I + 1)
  have hP : 0 < ∏ i, r i ^ I i := Finset.prod_pos fun i _ => pow_pos (additiveBoundedGenericRadii_forall_pos hR i) _
  have y0 : coeff I (partialComponent β Ξ c (holomorphicComponentPart β r Ξ y)) = 0 := by
    have := coeff_partialComponent_eq_zero_of_memPowerMulHolomorphic hR hS ho c hI
    rwa [G_H_sub hR hS hyo hz0.1, map_sub, coeff_partialComponent_eq_zero_of_memLocalizedIdealPower hR hS hz0 hc (Nat.lt_succ_self _), sub_zero] at this
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨N0, hN⟩ := hs (ε / 2 * (∏ i, r i ^ I i) / C) (by positivity)
  refine ⟨N0, fun N h1 => ?_⟩
  obtain ⟨z, hz, hn⟩ := hN N h1
  have h2 := (hb c _ _ (by positivity) (H_Le hR hS (by positivity) hn)).2 I
  rw [coeff_exponentRestriction, if_pos (Nat.lt_succ_self _), G_H_sub hR hS (memLocalization_sub hR (hx N) hyo) hz.1,
    G_H_sub hR hS (hx N) hyo, map_sub, map_sub, y0, coeff_partialComponent_eq_zero_of_memLocalizedIdealPower hR hS hz hc (Nat.lt_succ_self _), sub_zero,
    sub_zero, mul_div_cancel₀ _ hC.ne'] at h2
  rw [dist_zero_right]
  exact (le_of_mul_le_mul_right h2 hP).trans_lt (half_lt_self hε)

end
end AbsoluteGrothendieck.DiscClassDeformation.ComponentNorms
