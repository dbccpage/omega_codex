import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Components

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  [IsUltrametricDist CC] [CharZero CC] {io : ℂ_[p] →+* CC} {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}

theorem coeff_single_add_X_mul (j : Fin (m + 1)) (g : PS m CC) (I : Fin (m + 1) →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.single j 1 + I) (MvPowerSeries.X j * g) = MvPowerSeries.coeff I g := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_add_monomial_mul, one_mul]

theorem Le_of_X_mul (hr : ∀ i, 0 < r i) (j : Fin (m + 1)) {g : PS m CC} {K : ℝ}
    (hg : HasGaussNormLe r (MvPowerSeries.X j * g) (K * r j)) : HasGaussNormLe r g K := by
  have e : ∀ I : Fin (m + 1) →₀ ℕ, ‖MvPowerSeries.coeff I g‖ * ∏ i, r i ^ I i =
      (‖MvPowerSeries.coeff (Finsupp.single j 1 + I) (MvPowerSeries.X j * g)‖ *
        ∏ i, r i ^ (Finsupp.single j 1 + I : Fin (m + 1) →₀ ℕ) i) / r j := fun I => by
    have := (hr j).ne'
    rw [coeff_single_add_X_mul, prod_pow_multiIndex_add, prod_pow_finsupp_single]; field_simp
  refine ⟨?_, fun I => by rw [e, div_le_iff₀ (hr j)]; exact hg.2 _⟩
  have h1 := hg.1
  unfold MvPowerSeries.IsRestricted at h1 ⊢
  simp only [finsupp_prod_pow_eq_prod] at h1 ⊢
  have h2 := (h1.comp (add_right_injective (Finsupp.single j 1)).tendsto_cofinite).div_const (r j)
  rw [zero_div] at h2
  exact h2.congr fun I => (e I).symm

theorem componentDecomposition_mul_left {f u : PS m CC} {g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC}
    (hu : MvPowerSeries.IsRestricted r u) (hg : isComponentDecomposition β r Ξ f g) : isComponentDecomposition β r Ξ (u * f) fun a => u * g a := by
  refine ⟨?_, fun a ha => MvPowerSeries.isRestricted.mul r hu (hg.2 a ha)⟩
  rw [hg.1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem eq_zero_of_Le (hr : ∀ i, 0 < r i) {g : PS m CC} {K : ℝ} (hK : K ≤ 0) (hg : HasGaussNormLe r g K) : g = 0 := by
  ext I
  have hP : 0 < ∏ i, r i ^ I i := Finset.prod_pos fun k _ => pow_pos (hr k) _
  have := (hg.2 I).trans hK
  simpa using norm_le_zero_iff.mp (le_of_mul_le_mul_right (by rwa [zero_mul]) hP)

theorem eq_zero_of_HLe (hr : ∀ i, 0 < r i) {f : PS m CC} {K : ℝ} (hK : K ≤ 0) (hf : HLe β r f K) : f = 0 := by
  obtain ⟨T, g, rfl, hg⟩ := hf
  exact Finset.sum_eq_zero fun a ha => by rw [eq_zero_of_Le hr hK (hg a ha), mul_zero]

theorem HLe_X_mul_iff (S : thickLeafComponentSetting io β r Ξ) (hG : Gen β r) (j : Fin (m + 1)) {f : PS m CC} (hf : f ∈ HolomorphicFunctions β r)
    {K : ℝ} : HLe β r (MvPowerSeries.X j * f) (K * r j) ↔ HLe β r f K := by
  refine ⟨fun h1 => ?_, fun h1 => by rw [mul_comm K]; exact HLe_X_mul (Set_nn S) j h1⟩
  rcases le_total K 0 with hK | hK
  · have := eq_zero_of_HLe S.pos (mul_nonpos_of_nonpos_of_nonneg hK (Set_nn S j)) h1
    rw [(mul_eq_zero.mp this).resolve_left (mvPowerSeries_X_ne_zero₂ j)]
    exact HLe_zero
  obtain ⟨g, hg⟩ := Cmp_exists S hf
  rw [HLe_iff S hG (componentDecomposition_mul_left (gaussLe_X (Set_nn S) j).1 hg) (mul_nonneg hK (Set_nn S j))] at h1
  exact (HLe_iff S hG hg hK).mpr fun a ha => Le_of_X_mul S.pos j (h1 a ha)

theorem HLe_X_pow_mul_iff (S : thickLeafComponentSetting io β r Ξ) (hG : Gen β r) (j : Fin (m + 1)) (k : ℕ) {f : PS m CC}
    (hf : f ∈ HolomorphicFunctions β r) {K : ℝ} : HLe β r (MvPowerSeries.X j ^ k * f) (K * r j ^ k) ↔ HLe β r f K := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨K', hK'⟩ := hf
    rw [pow_succ', pow_succ, mul_assoc, ← mul_assoc K,
      HLe_X_mul_iff S hG j ⟨_, HLe_X_pow_mul (Set_nn S) j k hK'⟩, ih]

theorem NLe_iff (S : thickLeafComponentSetting io β r Ξ) (hG : Gen β r) {x : LeafSeriesFractionField m CC} {a : ℕ} {g : PS m CC}
    (e : x * sK m CC ^ a = ik g) (hg : g ∈ HolomorphicFunctions β r) {K : ℝ} : NLe β r x K ↔ HLe β r g (K * r 0 ^ a) := by
  refine ⟨fun ⟨b, g', e', hg'⟩ => ?_, fun h1 => ⟨a, g, e, h1⟩⟩
  obtain ⟨e1, h1⟩ := NLe_shift (Set_nn S) e' hg' a
  have e2 : MvPowerSeries.X 0 ^ a * g' = MvPowerSeries.X 0 ^ b * g := by
    apply IsFractionRing.injective (PS m CC) (LeafSeriesFractionField m CC)
    refine e1.symm.trans ?_
    rw [map_mul, map_pow, ← fractionCoord_eq_algebraMap_X]
    show _ = sK m CC ^ b * ik g
    rw [← e]; ring
  rw [e2, pow_add, mul_comm (r 0 ^ b), ← mul_assoc] at h1
  exact (HLe_X_pow_mul_iff S hG 0 b hg).mp h1

theorem nle_toFraction_iff_hle (S : thickLeafComponentSetting io β r Ξ) (hG : Gen β r) {g : PS m CC} (hg : g ∈ HolomorphicFunctions β r) {K : ℝ} :
    NLe β r (ik g) K ↔ HLe β r g K := by
  simpa using NLe_iff S hG (x := ik g) (a := 0) (by simp) hg (K := K)

theorem eq_zero_of_NLe (hr : ∀ i, 0 < r i) {x : LeafSeriesFractionField m CC} {K : ℝ} (hK : K ≤ 0) (hx : NLe β r x K) : x = 0 := by
  obtain ⟨a, g, e, hg⟩ := hx
  rw [eq_zero_of_HLe hr (mul_nonpos_of_nonpos_of_nonneg hK (pow_nonneg (hr 0).le a)) hg, map_zero] at e
  exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero _ fractionCoord_ne_zero)

theorem eq_zero_of_HLe_small (S : thickLeafComponentSetting io β r Ξ) (hG : Gen β r) {f : PS m CC}
    (hf : ∀ ε, 0 < ε → HLe β r f ε) : f = 0 := by
  obtain ⟨g, hg⟩ := Cmp_exists S ⟨1, hf 1 one_pos⟩
  refine eq_zero_of_HLe S.pos le_rfl ((HLe_iff S hG hg le_rfl).mpr fun a ha => ⟨hg.2 a ha, fun I => ?_⟩)
  exact le_of_forall_pos_le_add fun ε hε => by
    rw [zero_add]; exact ((HLe_iff S hG hg hε.le).mp (hf ε hε) a ha).2 I

theorem mem_W0_of_cross {R f : ℕ} (L : LeafModule₂ p CC m h R f) (hd : L.dK ≠ 0) {ψ : Fin R → LeafSeriesFractionField m CC}
    (hψ : ∀ i j, ψ i * L.dK j - ψ j * L.dK i = 0) : ψ ∈ L.W0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hd
  have hk' : L.dK k ≠ 0 := hk
  refine Submodule.mem_span_singleton.mpr ⟨ψ k / L.dK k, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hk']
  exact (sub_eq_zero.mp (hψ i k)).symm

theorem classNormLe_zero_iff_mem_coboundaries {R f : ℕ} (L : LeafModule₂ p CC m h R f) (hr : ∀ i, 0 < r i) (hd : L.dK ≠ 0)
    {ψ : Fin R → LeafSeriesFractionField m CC} : L.Bd r ψ 0 ↔ ψ ∈ L.W0 :=
  ⟨fun hψ => mem_W0_of_cross L hd fun i j => eq_zero_of_NLe hr le_rfl (hψ i j),
    fun hψ => Bd_of_mem_W0 L hψ 0⟩
end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
