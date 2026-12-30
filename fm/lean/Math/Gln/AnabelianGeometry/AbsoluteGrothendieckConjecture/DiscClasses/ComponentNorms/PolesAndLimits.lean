import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ComponentNorms.Truncation

namespace AbsoluteGrothendieck.DiscClassDeformation.ComponentNorms
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries Filter Topology
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CharZero CC] {m h : ℕ} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}

theorem holomorphicNormLe_of_localizedNormLe_mul_s_pow (hR : Rg β r) {x : LeafSeriesFractionField m CC} {K : ℝ} {A : ℕ} {g : PS m CC} (hK : 0 ≤ K) (hx : NLe β r x K)
    (e : x * sK m CC ^ A = ik g) (hg : g ∈ HolomorphicFunctions β r) : HLe β r g (K * r 0 ^ A) := by
  obtain ⟨Ξ, hS⟩ := sys_exists hR
  have h1 := NLe_zpow hR (A : ℤ) hx
  rw [zpow_natCast, zpow_natCast, mul_comm _ x, e, mul_comm] at h1
  refine ⟨_, _, (component_spec hR hS hg).1, fun a ha => ?_⟩
  rw [← holomorphicPart_ik_eq_component hR hS hg a ha]
  exact H_Le hR hS (mul_nonneg hK (pow_nonneg (additiveBoundedGenericRadii_forall_nonneg hR 0) A)) h1 a ha
theorem eq_zero_of_forall_localizedNormLe (hR : Rg β r) {x : LeafSeriesFractionField m CC} {C : ℝ} (hC : 0 < C) (hx : ∀ ε : ℝ, 0 < ε → NLe β r x (C * ε)) :
    x = 0 := by
  obtain ⟨Ξ, hS⟩ := sys_exists hR
  obtain ⟨B, g, e, hg⟩ := hx 1 one_pos
  have hB : 0 < r 0 ^ B := pow_pos (additiveBoundedGenericRadii_forall_pos hR 0) B
  have hz : ∀ a ∈ Fintype.piFinset Ξ, seriesComponents β r Ξ g a = 0 := fun a ha => by
    ext I
    have hP : 0 < ∏ i, r i ^ I i := Finset.prod_pos fun i _ => pow_pos (additiveBoundedGenericRadii_forall_pos hR i) _
    have : ‖coeff I (seriesComponents β r Ξ g a)‖ * ∏ i, r i ^ I i ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
      have h1 := holomorphicNormLe_of_localizedNormLe_mul_s_pow hR (by positivity) (hx (ε / (C * r 0 ^ B)) (by positivity)) e ⟨_, hg⟩
      have h2 := (component_le_of_HLe hR hS (by positivity) h1 a ha).2 I
      rwa [show C * (ε / (C * r 0 ^ B)) * r 0 ^ B = 0 + ε by field_simp; ring] at h2
    simpa using norm_le_zero_iff.mp (nonpos_of_mul_nonpos_left this hP)
  have hg0 : g = 0 := by
    rw [(component_spec hR hS ⟨_, hg⟩).1]; exact Finset.sum_eq_zero fun a ha => by rw [hz a ha, mul_zero]
  rw [hg0, map_zero] at e
  exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero B fractionCoord_ne_zero)
theorem truncation_eq_zero_of_fieldTruncation_eq_zero {i B : ℕ} {x : LeafSeriesFractionField m CC} {g : PS m CC} (e : x * sK m CC ^ B = ik g) (h0 : laurentTruncation i x = 0) :
    transverseTruncation i g = 0 := toFraction_injective₂ (by rw [← fieldTruncation_mul_pow_eq i e, h0, zero_mul, map_zero])
theorem memLocalizedIdealPower_iff_laurentTruncation_eq_zero {i : ℕ} {x : LeafSeriesFractionField m CC} : MemLocalizedIdealPower β r x i ↔ MemLocalizationAwayS β r x ∧ laurentTruncation i x = 0 := by
  refine and_congr_right fun ⟨_, B, g, e, _⟩ => ⟨fun ho => ?_, fun h0 a => ?_⟩
  · have : transverseTruncation i g = 0 := (exponentRestriction_eq_zero_iff _ g).mpr fun I hI => by
      obtain ⟨B', g', e', hz⟩ := ho ((I 0 : ℤ) + 1)
      rw [← coeff_single_add_X_zero_pow_mul B', X_pow_mul_eq_of_two_representations e e']
      by_cases hb : (Finsupp.single 0 B' + I : Fin (m + 1) →₀ ℕ) 0 < B
      · exact coeff_X_pow_lt _ _ _ hb
      · obtain ⟨J, hJ⟩ := exists_eq_single_zero_add_of_le B _ (not_lt.mp hb)
        have h1 := congrArg dg hJ
        have h2 := congrArg (fun I : Fin (m + 1) →₀ ℕ => I 0) hJ
        simp only [dg_add₂, dg_single_zero, Finsupp.add_apply, Finsupp.single_eq_same] at h1 h2
        rw [hJ, coeff_single_add_X_zero_pow_mul]
        exact hz J (by omega) (by omega)
    have h1 := fieldTruncation_mul_pow_eq i e
    rw [this, map_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero B fractionCoord_ne_zero)
  · exact ⟨B, g, e, fun I hI _ => (exponentRestriction_eq_zero_iff _ g).mp (truncation_eq_zero_of_fieldTruncation_eq_zero e h0) I hI⟩
theorem memLocalization_sub (hR : Rg β r) {x y : LeafSeriesFractionField m CC} (hx : MemLocalizationAwayS β r x) (hy : MemLocalizationAwayS β r y) : MemLocalizationAwayS β r (x - y) :=
  hx.elim fun _ h1 => hy.elim fun _ h2 => ⟨_, NLe_sub (additiveBoundedGenericRadii_forall_nonneg hR) h1 h2⟩
theorem memLocalization_add (hR : Rg β r) {x y : LeafSeriesFractionField m CC} (hx : MemLocalizationAwayS β r x) (hy : MemLocalizationAwayS β r y) : MemLocalizationAwayS β r (x + y) :=
  hx.elim fun _ h1 => hy.elim fun _ h2 => ⟨_, NLe_add (additiveBoundedGenericRadii_forall_nonneg hR) h1 h2⟩
theorem memLocalization_zpow_mul (hR : Rg β r) (c : ℤ) {x : LeafSeriesFractionField m CC} (hx : MemLocalizationAwayS β r x) : MemLocalizationAwayS β r (sK m CC ^ c * x) :=
  hx.elim fun _ h1 => ⟨_, NLe_zpow hR c h1⟩
theorem memLocalization_of_order_HO (hR : Rg β r) {a : ℤ} {x : LeafSeriesFractionField m CC} (hx : MemPowerMulHolomorphic β r x a) : MemLocalizationAwayS β r x := by
  obtain ⟨y, ⟨K, hy⟩, rfl⟩ := hx
  exact memLocalization_zpow_mul hR a ⟨K, NLe_of_HLe hy⟩
theorem memLocalization_of_GO (hR : Rg β r) {a : ℤ} {i : ℕ} {x : LeafSeriesFractionField m CC} (hx : MemPowerMulHolomorphicModIdeal β r x a i) : MemLocalizationAwayS β r x := by
  obtain ⟨z, hz, hx⟩ := hx
  simpa using memLocalization_add hR (memLocalization_of_order_HO hR hx) hz.1
theorem memLocalization_fieldTruncation (hR : Rg β r) (i : ℕ) {x : LeafSeriesFractionField m CC} (hx : MemLocalizationAwayS β r x) : MemLocalizationAwayS β r (laurentTruncation i x) := by
  obtain ⟨C, -, hb⟩ := exists_fieldTruncation_norm_le hR i
  obtain ⟨K, hK⟩ := hx
  exact ⟨_, hb x _ (le_max_right K 0) (NLe_mono (additiveBoundedGenericRadii_forall_nonneg hR 0) hK (le_max_left K 0))⟩
theorem sub_fieldTruncation_mem_ideal (hR : Rg β r) (i : ℕ) {x : LeafSeriesFractionField m CC} (hx : MemLocalizationAwayS β r x) : MemLocalizedIdealPower β r (x - laurentTruncation i x) i := by
  refine memLocalizedIdealPower_iff_laurentTruncation_eq_zero.mpr ⟨memLocalization_sub hR hx (memLocalization_fieldTruncation hR i hx), ?_⟩
  rw [fieldTruncation_sub hR i hx (memLocalization_fieldTruncation hR i hx), sub_eq_zero]
  obtain ⟨_, B, g, e, _⟩ := hx
  refine mul_right_cancel₀ (pow_ne_zero B (fractionCoord_ne_zero (m := m) (CC := CC))) ?_
  rw [fieldTruncation_mul_pow_eq i (fieldTruncation_mul_pow_eq i e), fieldTruncation_mul_pow_eq i e, transverseTruncation, transverseTruncation, M_M]
theorem memLocalizedIdealPower_s_zpow_mul (hR : Rg β r) (c : ℤ) {i : ℕ} {z : LeafSeriesFractionField m CC} (hz : MemLocalizedIdealPower β r z i) :
    MemLocalizedIdealPower β r (sK m CC ^ c * z) i := by
  obtain ⟨h1, h2⟩ := memLocalizedIdealPower_iff_laurentTruncation_eq_zero.mp hz
  refine memLocalizedIdealPower_iff_laurentTruncation_eq_zero.mpr ⟨memLocalization_zpow_mul hR c h1, ?_⟩
  obtain ⟨_, B, g, e, _⟩ := h1
  rw [fieldTruncation_zpow_mul i c e, h2, mul_zero]
theorem memLocalizedIdealPower_of_forall_normLeModIdeal (hR : Rg β r) (i : ℕ) (x : LeafSeriesFractionField m CC) (hx : ∀ ε : ℝ, 0 < ε → NormLeModIdealPower β r i x ε) : MemLocalizedIdealPower β r x i := by
  have ho : MemLocalizationAwayS β r x := by
    obtain ⟨z, hz, h1⟩ := hx 1 one_pos
    simpa using memLocalization_add hR ⟨_, h1⟩ hz.1
  obtain ⟨C, hC, hb⟩ := exists_fieldTruncation_norm_le hR i
  refine memLocalizedIdealPower_iff_laurentTruncation_eq_zero.mpr ⟨ho, eq_zero_of_forall_localizedNormLe hR hC fun ε hε => ?_⟩
  obtain ⟨z, hz, h1⟩ := hx ε hε
  have := hb _ _ hε.le h1
  rwa [fieldTruncation_sub hR i ho hz.1, (memLocalizedIdealPower_iff_laurentTruncation_eq_zero.mp hz).2, sub_zero] at this
theorem HO_fieldTruncation_of_GO (hR : Rg β r) {i : ℕ} {a : ℤ} {x : LeafSeriesFractionField m CC} (hx : MemPowerMulHolomorphicModIdeal β r x a i) : MemPowerMulHolomorphic β r (laurentTruncation i x) a := by
  have ho := memLocalization_of_GO hR hx
  obtain ⟨z, hz, y, ⟨K, hy⟩, e⟩ := hx
  obtain ⟨C, -, hb⟩ := T_HLe hR i
  refine ⟨transverseTruncation i y, ⟨_, hb y _ (le_max_right K 0) (HLe_mono hy (le_max_left K 0))⟩, ?_⟩
  have h1 := fieldTruncation_sub hR i ho hz.1
  have h2 : laurentTruncation i (ik y) * sK m CC ^ 0 = ik (transverseTruncation i y) := fieldTruncation_mul_pow_eq i (by simp)
  rw [(memLocalizedIdealPower_iff_laurentTruncation_eq_zero.mp hz).2, sub_zero, e, fieldTruncation_zpow_mul i a (B := 0) (g := y) (by simp)] at h1
  rw [← h1, ← h2]; simp

theorem lim_bd {f : ℕ → PS m CC} {u v : PS m CC} {K : ℝ} {N0 : ℕ}
    (hu : ∀ I, Tendsto (fun N => coeff I (f N)) atTop (𝓝 (coeff I u))) (hb : ∀ N, N0 ≤ N → HasGaussNormLe r (v - f N) K)
    (I : Fin (m + 1) →₀ ℕ) : ‖coeff I (v - u)‖ * ∏ i, r i ^ I i ≤ K := by
  have h1 := (((hu I).const_sub (coeff I v)).norm).mul_const (∏ i, r i ^ I i)
  rw [map_sub]
  exact le_of_tendsto h1 (eventually_atTop.mpr ⟨N0, fun N hN => by simpa using (hb N hN).2 I⟩)
theorem exists_isRestricted_coeff_tendsto_of_cauchy [CompleteSpace CC] (hr : ∀ i, 0 < r i) {f : ℕ → PS m CC} (hf : ∀ N, IsRestricted r (f N))
    (hc : CauchyCondition fun ε N N' => HasGaussNormLe r (f N - f N') ε) :
    ∃ u, IsRestricted r u ∧ ∀ I, Tendsto (fun N => coeff I (f N)) atTop (𝓝 (coeff I u)) := by
  have hP : ∀ I : Fin (m + 1) →₀ ℕ, 0 < ∏ i, r i ^ I i := fun I => Finset.prod_pos fun i _ => pow_pos (hr i) _
  have h1 : ∀ I : Fin (m + 1) →₀ ℕ, ∃ c, Tendsto (fun N => coeff I (f N)) atTop (𝓝 c) := fun I =>
    cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => by
      obtain ⟨N0, hN⟩ := hc (ε / 2 * ∏ i, r i ^ I i) (mul_pos (half_pos hε) (hP I))
      refine ⟨N0, fun N h1 N' h2 => ?_⟩
      rw [dist_eq_norm, ← map_sub]
      exact (le_of_mul_le_mul_right ((hN N N' h1 h2).2 I) (hP I)).trans_lt (half_lt_self hε))
  obtain ⟨u, hu⟩ : ∃ u : PS m CC, ∀ I, Tendsto (fun N => coeff I (f N)) atTop (𝓝 (coeff I u)) := by
    choose u hu using h1
    exact ⟨u, hu⟩
  refine ⟨u, ?_, hu⟩
  unfold IsRestricted
  simp only [finsupp_prod_pow_eq_prod]
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun I =>
    hb.trans_le (mul_nonneg (norm_nonneg _) (hP I).le), fun ε hε => ?_⟩
  obtain ⟨N0, hN⟩ := hc (ε / 2) (half_pos hε)
  have h2 := hf N0
  unfold IsRestricted at h2
  simp only [finsupp_prod_pow_eq_prod] at h2
  filter_upwards [(tendsto_order.mp h2).2 _ (half_pos hε)] with I hI
  have h3 := lim_bd hu (fun N h1 => hN N0 N le_rfl h1) I
  have h4 : ‖coeff I (u : PS m CC)‖ ≤ ‖coeff I (f N0)‖ + ‖coeff I (f N0 - u)‖ := by
    rw [map_sub]; simpa using norm_sub_le (coeff I (f N0)) (coeff I (f N0) - coeff I (u : PS m CC))
  nlinarith [mul_le_mul_of_nonneg_right h4 (hP I).le]

end
end AbsoluteGrothendieck.DiscClassDeformation.ComponentNorms
