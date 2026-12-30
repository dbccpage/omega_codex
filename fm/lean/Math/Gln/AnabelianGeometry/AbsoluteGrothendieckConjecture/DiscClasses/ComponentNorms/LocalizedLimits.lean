import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ComponentNorms.PartialComponents

namespace AbsoluteGrothendieck.DiscClassDeformation.ComponentNorms
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries Filter Topology
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CharZero CC] {m h : ℕ} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}
variable [CompleteSpace CC]

theorem isRestricted_holomorphicComponentPart (hR : Rg β r) (hS : Sys β r Ξ) {x : LeafSeriesFractionField m CC} (hx : MemLocalizationAwayS β r x) :
    ∀ a ∈ Fintype.piFinset Ξ, IsRestricted r (holomorphicComponentPart β r Ξ x a) := fun a ha => hx.elim fun K hK =>
  (H_Le hR hS (le_max_right K 0) (NLe_mono (additiveBoundedGenericRadii_forall_nonneg hR 0) hK (le_max_left K 0)) a ha).1
theorem exists_limit_holomorphicComponentPart (hR : Rg β r) (hS : Sys β r Ξ) {x : ℕ → LeafSeriesFractionField m CC} (hx : ∀ N, MemLocalizationAwayS β r (x N))
    (hc : CauchyCondition fun ε N N' => NLe β r (x N - x N') ε) : ∃ u : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC,
    ∀ a ∈ Fintype.piFinset Ξ, IsRestricted r (u a) ∧
      ∀ I, Tendsto (fun N => coeff I (holomorphicComponentPart β r Ξ (x N) a)) atTop (𝓝 (coeff I (u a))) := by
  choose! u hu using fun a (ha : a ∈ Fintype.piFinset Ξ) =>
    exists_isRestricted_coeff_tendsto_of_cauchy (f := fun N => holomorphicComponentPart β r Ξ (x N) a) (additiveBoundedGenericRadii_forall_pos hR) (fun N => isRestricted_holomorphicComponentPart hR hS (hx N) a ha) fun ε hε => by
      obtain ⟨N0, hN⟩ := hc ε hε
      refine ⟨N0, fun N N' h1 h2 => ?_⟩
      have := H_Le hR hS hε.le (hN N N' h1 h2) a ha
      rwa [holomorphicComponentPart_sub hR hS (hx N) (hx N') a ha] at this
  exact ⟨u, hu⟩
theorem tendsto_low_coeff_holomorphicComponentPart_zero (hR : Rg β r) (hS : Sys β r Ξ) {k : ℕ} {x : ℕ → LeafSeriesFractionField m CC} (hx : ∀ N, MemLocalizationAwayS β r (x N))
    (hc : CauchyCondition fun ε N N' => NLe β r (x N - x N') ε)
    (hy : ∀ i, ∃ y, MemPowerMulHolomorphicModIdeal β r y (k : ℤ) i ∧ EventuallyForAllEpsilon fun ε N => NormLeModIdealPower β r i (x N - y) ε) :
    ∀ a ∈ Fintype.piFinset Ξ, ∀ I : Fin (m + 1) →₀ ℕ, I 0 < k →
      Tendsto (fun N => coeff I (holomorphicComponentPart β r Ξ (x N) a)) atTop (𝓝 0) := by
  obtain ⟨u, hu⟩ := exists_limit_holomorphicComponentPart hR hS hx hc
  have h1 := components_eq_zero_of_sum_bracket_mul_eq_zero hR hS (fun a => exponentRestriction (fun I => I 0 < k) (u a))
    (fun a ha => (Le_of_restr (hu a ha).1).elim fun K hK => (M_Le (additiveBoundedGenericRadii_forall_nonneg hR) _ hK.2).1) (by
      rw [sum_bracket_mul_eq_sum_exp_mul_partialComponent]
      refine Finset.sum_eq_zero fun c hc' => ?_
      rw [G_M, (exponentRestriction_eq_zero_iff _ _).mpr fun I hI => tendsto_nhds_unique
        (G_lim c (f := fun N => holomorphicComponentPart β r Ξ (x N)) (fun a ha => (hu a ha).2) I) (tendsto_coeff_partialComponent_zero hR hS hx hy hc' hI),
        mul_zero])
  intro a ha I hI
  rw [← (exponentRestriction_eq_zero_iff _ _).mp (h1 a ha) I hI]
  exact (hu a ha).2 I
theorem exists_holomorphic_limit_of_coeff_tendsto_zero (hR : Rg β r) (hS : Sys β r Ξ) {x : ℕ → LeafSeriesFractionField m CC} (hx : ∀ N, MemLocalizationAwayS β r (x N))
    (hc : CauchyCondition fun ε N N' => NLe β r (x N - x N') ε)
    (hV : ∀ B : ℕ, ∀ a ∈ Fintype.piFinset Ξ, ∀ I : Fin (m + 1) →₀ ℕ, I 0 < B →
      Tendsto (fun N => coeff I (holomorphicComponentPart β r Ξ (sK m CC ^ (B : ℤ) * x N) a)) atTop (𝓝 0)) :
    ∃ w ∈ HolomorphicFunctions β r, EventuallyForAllEpsilon fun ε N => NLe β r (x N - ik w) ε := by
  obtain ⟨u, hu⟩ := exists_limit_holomorphicComponentPart hR hS hx hc
  have hw : isComponentDecomposition β r Ξ (∑ a ∈ Fintype.piFinset Ξ, br β a * u a) u := ⟨rfl, fun a ha => (hu a ha).1⟩
  refine ⟨_, mem_holomorphic_of_componentDecomposition hw, fun ε hε => ?_⟩
  obtain ⟨N0, hN⟩ := hc ε hε
  refine ⟨N0, fun N h1 => ?_⟩
  obtain ⟨K, B, g, e, hg⟩ := hx N
  have hcm := isComponents_sub (component_spec hR hS ⟨_, hg⟩) (cmp_X hR B hw)
  refine ⟨B, _, by rw [sub_mul, e, map_sub, ik_X_zero_pow_mul, mul_comm], _, _, hcm.1, fun a ha => ⟨hcm.2 a ha, ?_⟩⟩
  refine lim_bd (f := fun N' => holomorphicComponentPart β r Ξ (sK m CC ^ (B : ℤ) * x N') a) (N0 := N0) (fun I => ?_) fun N' h2 => ?_
  · by_cases hI : I 0 < B
    · rw [coeff_X_pow_lt _ _ _ hI]; exact hV B a ha I hI
    · obtain ⟨J, rfl⟩ := exists_eq_single_zero_add_of_le B I (not_lt.mp hI)
      rw [coeff_single_add_X_zero_pow_mul]
      refine ((hu a ha).2 J).congr fun N' => ?_
      rw [← D_coeff, divSPowPart_holomorphicComponentPart_s_pow_mul hR hS (hx N') B a ha]
  · have h3 := H_Le hR hS (mul_nonneg (zpow_nonneg (additiveBoundedGenericRadii_forall_nonneg hR 0) _) hε.le)
      (NLe_zpow hR (B : ℤ) (hN N N' h1 h2)) a ha
    rw [mul_sub, holomorphicComponentPart_sub hR hS (memLocalization_zpow_mul hR _ (hx N)) (memLocalization_zpow_mul hR _ (hx N')) a ha] at h3
    have h4 : sK m CC ^ (B : ℤ) * x N = ik g := by rw [zpow_natCast, mul_comm, e]
    rwa [h4, holomorphicPart_ik_eq_component hR hS ⟨_, hg⟩ a ha, zpow_natCast (r 0), mul_comm (r 0 ^ B)] at h3
omit [CompleteSpace CC] in
theorem NLe_zpow' (hR : Rg β r) (c : ℤ) {x : LeafSeriesFractionField m CC} {K : ℝ} (hx : NLe β r x (K / r 0 ^ c)) :
    NLe β r (sK m CC ^ c * x) K := by
  have := NLe_zpow hR c hx
  rwa [mul_div_cancel₀ _ (zpow_pos (additiveBoundedGenericRadii_forall_pos hR 0) c).ne'] at this
omit [CompleteSpace CC] in
theorem cauchy_zpow_mul (hR : Rg β r) (c : ℤ) {x : ℕ → LeafSeriesFractionField m CC} (hc : CauchyCondition fun ε N N' => NLe β r (x N - x N') ε) :
    CauchyCondition fun ε N N' => NLe β r (sK m CC ^ c * x N - sK m CC ^ c * x N') ε := fun ε hε => by
  obtain ⟨N0, hN⟩ := hc _ (div_pos hε (zpow_pos (additiveBoundedGenericRadii_forall_pos hR 0) c))
  exact ⟨N0, fun N N' h1 h2 => by simpa only [mul_sub] using NLe_zpow' hR c (hN N N' h1 h2)⟩
omit [CompleteSpace CC] in
theorem memPowerMulHolomorphic_s_zpow_mul (c : ℤ) {a : ℤ} {x : LeafSeriesFractionField m CC} (hx : MemPowerMulHolomorphic β r x a) : MemPowerMulHolomorphic β r (sK m CC ^ c * x) (c + a) := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y, hy, by rw [zpow_add₀ fractionCoord_ne_zero, mul_assoc]⟩
theorem exists_memPowerMulHolomorphic_limit_of_coeff_tendsto_zero (hR : Rg β r) (hS : Sys β r Ξ) (a : ℤ) {x : ℕ → LeafSeriesFractionField m CC} (hx : ∀ N, MemLocalizationAwayS β r (x N))
    (hc : CauchyCondition fun ε N N' => NLe β r (x N - x N') ε)
    (hV : ∀ B : ℕ, ∀ ξ ∈ Fintype.piFinset Ξ, ∀ I : Fin (m + 1) →₀ ℕ, I 0 < B →
      Tendsto (fun N => coeff I (holomorphicComponentPart β r Ξ (sK m CC ^ ((B : ℤ) - a) * x N) ξ)) atTop (𝓝 0)) :
    ∃ y, MemPowerMulHolomorphic β r y a ∧ EventuallyForAllEpsilon fun ε N => NLe β r (x N - y) ε := by
  have hs : sK m CC ≠ 0 := fractionCoord_ne_zero
  obtain ⟨w, hw, h1⟩ := exists_holomorphic_limit_of_coeff_tendsto_zero hR hS (x := fun N => sK m CC ^ (-a) * x N) (fun N => memLocalization_zpow_mul hR _ (hx N))
    (cauchy_zpow_mul hR _ hc) fun B ξ hξ I hI => by
      simpa only [← mul_assoc, ← zpow_add₀ hs, ← sub_eq_add_neg] using hV B ξ hξ I hI
  refine ⟨_, ⟨w, hw, rfl⟩, fun ε hε => ?_⟩
  obtain ⟨N0, hN⟩ := h1 _ (div_pos hε (zpow_pos (additiveBoundedGenericRadii_forall_pos hR 0) a))
  refine ⟨N0, fun N h2 => ?_⟩
  have := NLe_zpow' hR a (hN N h2)
  rwa [mul_sub, ← mul_assoc, ← zpow_add₀ hs, add_neg_cancel, zpow_zero, one_mul] at this
theorem exists_memPowerMulHolomorphic_limit_modIdeal_of_cauchy (hR : Rg β r) (i : ℕ) (a : ℤ) (x : ℕ → LeafSeriesFractionField m CC) (hx : ∀ N, MemPowerMulHolomorphicModIdeal β r (x N) a i)
    (hc : CauchyCondition fun ε N N' => NLe β r (x N - x N') ε) :
    ∃ y, MemPowerMulHolomorphic β r y a ∧ EventuallyForAllEpsilon fun ε N => NormLeModIdealPower β r i (x N - y) ε := by
  obtain ⟨Ξ, hS⟩ := sys_exists hR
  obtain ⟨C, hC, hb⟩ := exists_fieldTruncation_norm_le hR i
  have ho := fun N => memLocalization_of_GO hR (hx N)
  obtain ⟨y, hy, h1⟩ := exists_memPowerMulHolomorphic_limit_of_coeff_tendsto_zero hR hS a (x := fun N => laurentTruncation i (x N)) (fun N => memLocalization_fieldTruncation hR i (ho N))
    (fun ε hε => by
      obtain ⟨N0, hN⟩ := hc _ (div_pos hε hC)
      refine ⟨N0, fun N N' h1 h2 => ?_⟩
      have := hb _ _ (div_pos hε hC).le (hN N N' h1 h2)
      rwa [mul_div_cancel₀ _ hC.ne', fieldTruncation_sub hR i (ho N) (ho N')] at this)
    fun B ξ hξ I hI => tendsto_const_nhds.congr fun N => by
      have h2 := memPowerMulHolomorphic_s_zpow_mul ((B : ℤ) - a) (HO_fieldTruncation_of_GO hR (hx N))
      rw [sub_add_cancel] at h2
      exact ((exponentRestriction_eq_zero_iff _ _).mp (exponentRestriction_holomorphicComponentPart_eq_zero hR hS h2 ξ hξ) I hI).symm
  refine ⟨y, hy, fun ε hε => ?_⟩
  obtain ⟨N0, hN⟩ := h1 ε hε
  refine ⟨N0, fun N h2 => ⟨_, sub_fieldTruncation_mem_ideal hR i (ho N), ?_⟩⟩
  rw [show x N - y - (x N - laurentTruncation i (x N)) = laurentTruncation i (x N) - y by ring]
  exact hN N h2
theorem exists_memPowerMulHolomorphic_limit_of_limits_modIdeal (hR : Rg β r) (a : ℤ) (x : ℕ → LeafSeriesFractionField m CC) (hx : ∀ N, MemLocalizationAwayS β r (x N))
    (hc : CauchyCondition fun ε N N' => NLe β r (x N - x N') ε)
    (hy : ∀ i, ∃ y, MemPowerMulHolomorphicModIdeal β r y a i ∧ EventuallyForAllEpsilon fun ε N => NormLeModIdealPower β r i (x N - y) ε) :
    ∃ y, MemPowerMulHolomorphic β r y a ∧ EventuallyForAllEpsilon fun ε N => NLe β r (x N - y) ε := by
  obtain ⟨Ξ, hS⟩ := sys_exists hR
  refine exists_memPowerMulHolomorphic_limit_of_coeff_tendsto_zero hR hS a hx hc fun B => tendsto_low_coeff_holomorphicComponentPart_zero hR hS (x := fun N => sK m CC ^ ((B : ℤ) - a) * x N)
    (fun N => memLocalization_zpow_mul hR _ (hx N)) (cauchy_zpow_mul hR _ hc) fun i => ?_
  obtain ⟨y, ⟨z0, hz0, ho⟩, hs⟩ := hy i
  have h2 := memPowerMulHolomorphic_s_zpow_mul ((B : ℤ) - a) ho
  rw [sub_add_cancel, mul_sub] at h2
  refine ⟨_, ⟨_, memLocalizedIdealPower_s_zpow_mul hR _ hz0, h2⟩, fun ε hε => ?_⟩
  obtain ⟨N0, hN⟩ := hs _ (div_pos hε (zpow_pos (additiveBoundedGenericRadii_forall_pos hR 0) ((B : ℤ) - a)))
  refine ⟨N0, fun N h1 => ?_⟩
  obtain ⟨z, hz, h3⟩ := hN N h1
  refine ⟨_, memLocalizedIdealPower_s_zpow_mul hR ((B : ℤ) - a) hz, ?_⟩
  rw [← mul_sub, ← mul_sub]
  exact NLe_zpow' hR _ h3

theorem component_norm_limits (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.DiscClassDeformation.Norm_Cut p := by
  intro CC _ _ _ _ _ m h β r hR
  exact ⟨fun x K A g hK hx e hg => holomorphicNormLe_of_localizedNormLe_mul_s_pow hR hK hx e hg,
    fun x hx => eq_zero_of_forall_localizedNormLe hR one_pos fun ε hε => by rw [one_mul]; exact hx ε hε, memLocalizedIdealPower_of_forall_normLeModIdeal hR, exists_memPowerMulHolomorphic_limit_modIdeal_of_cauchy hR, exists_memPowerMulHolomorphic_limit_of_limits_modIdeal hR⟩
theorem component_norm_properties (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.DiscClassDeformation.NormOfUniqueness p := fun _ => component_norm_limits p

end
end AbsoluteGrothendieck.DiscClassDeformation.ComponentNorms
