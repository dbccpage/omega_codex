import Gln.AnabelianGeometry.RiemannExistence.Analysis.CauchyRiemannSolution.Sheets

noncomputable section

namespace NonPolarizableAndCovers

open MeasureTheory Complex Metric Set Filter Topology
open scoped Classical ENNReal

variable {S : Set ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Base S}

namespace Sheets

variable (sh : Sheets S Y p)

def P (n : ℕ) : Set ℂ := disjointed sh.O n

def Q (k : ℕ × ℕ) : Set ℂ := if k.2 < sh.d k.1 then sh.P k.1 else ∅

def ν : Measure ((ℕ × ℕ) × ℂ) :=
  Measure.sum fun k => (volume.restrict (sh.Q k)).map (Prod.mk k)

def lift {M : Type*} (F : Y → M) (x : (ℕ × ℕ) × ℂ) : M := F (sh.s x.1.1 x.1.2 x.2)

theorem P_meas (n : ℕ) : MeasurableSet (sh.P n) :=
  MeasurableSet.disjointed (fun n => (sh.isOpen n).measurableSet) n

theorem P_sub (n : ℕ) : sh.P n ⊆ sh.O n := disjointed_subset _ _

theorem Q_meas (k : ℕ × ℕ) : MeasurableSet (sh.Q k) := by
  unfold Q; split_ifs
  · exact sh.P_meas _
  · exact MeasurableSet.empty

theorem mem_Q {k : ℕ × ℕ} {z : ℂ} (h : z ∈ sh.Q k) : k.2 < sh.d k.1 ∧ z ∈ sh.P k.1 := by
  unfold Q at h; split_ifs at h with h1
  · exact ⟨h1, h⟩
  · exact absurd h (notMem_empty _)

theorem Q_O {k : ℕ × ℕ} {z : ℂ} (h : z ∈ sh.Q k) : z ∈ sh.O k.1 := sh.P_sub _ (sh.mem_Q h).2

theorem Q_S {k : ℕ × ℕ} {z : ℂ} (h : z ∈ sh.Q k) : z ∉ S := sh.sub _ (sh.Q_O h)

theorem P_unique {n m : ℕ} {z : ℂ} (hn : z ∈ sh.P n) (hm : z ∈ sh.P m) : n = m := by
  by_contra hne
  exact Set.disjoint_left.1 (disjoint_disjointed sh.O hne) hn hm

theorem P_cover {z : ℂ} (hz : z ∉ S) : ∃ n, z ∈ sh.P n := by
  obtain ⟨n, h⟩ := sh.cover z hz
  have : z ∈ ⋃ n, disjointed sh.O n := by rw [iUnion_disjointed]; exact mem_iUnion.2 ⟨n, h⟩
  exact mem_iUnion.1 this

theorem ps {k : ℕ × ℕ} {z : ℂ} (h : z ∈ sh.Q k) : ((p (sh.s k.1 k.2 z) : Base S) : ℂ) = z :=
  (sh.sec _ _ (sh.mem_Q h).1).2.2.2 z (sh.Q_O h)

theorem fin_Q (z : ℂ) : ∃ F : Finset (ℕ × ℕ), ∀ k ∉ F, z ∉ sh.Q k := by
  by_cases hS : z ∈ S
  · exact ⟨∅, fun k _ hq => sh.Q_S hq hS⟩
  · obtain ⟨n, hn⟩ := sh.P_cover hS
    refine ⟨(Finset.range (sh.d n)).image (fun j => (n, j)), fun k hk hq => hk ?_⟩
    obtain ⟨h1, h2⟩ := sh.mem_Q hq
    have := sh.P_unique hn h2
    exact Finset.mem_image.2 ⟨k.2, Finset.mem_range.2 (by rw [this]; exact h1), by rw [this]⟩

theorem finsum_O {M : Type*} [AddCommMonoid M] (b : Y → M) {n : ℕ} {z : ℂ} (hz : z ∈ sh.O n)
    (hS : z ∉ S) :
    ∑ᶠ y ∈ p ⁻¹' {(⟨z, hS⟩ : Base S)}, b y = ∑ j ∈ Finset.range (sh.d n), b (sh.s n j z) := by
  rw [← finsum_mem_coe_finset]
  refine (finsum_mem_eq_of_bijOn (fun j => sh.s n j z) ⟨?_, ?_, ?_⟩ (fun j _ => rfl)).symm
  · intro j hj
    simp only [Finset.coe_range, mem_Iio] at hj
    simp only [mem_preimage, mem_singleton_iff]
    exact Subtype.ext ((sh.sec n j hj).2.2.2 z hz)
  · intro j hj j' hj' h
    simp only [Finset.coe_range, mem_Iio] at hj hj'
    exact sh.inj n z hz j j' hj hj' h
  · intro y hy
    simp only [mem_preimage, mem_singleton_iff] at hy
    obtain ⟨j, hj, rfl⟩ := sh.surj n z hz y (by rw [hy])
    exact ⟨j, by simpa using hj, rfl⟩

theorem finsum_tsum {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (b : Y → M) {z : ℂ}
    (hS : z ∉ S) :
    ∑ᶠ y ∈ p ⁻¹' {(⟨z, hS⟩ : Base S)}, b y =
      ∑' k, (sh.Q k).indicator (fun z => b (sh.s k.1 k.2 z)) z := by
  obtain ⟨n, hn⟩ := sh.P_cover hS
  rw [sh.finsum_O b (sh.P_sub n hn) hS,
    tsum_eq_sum (s := (Finset.range (sh.d n)).image (fun j => (n, j)))]
  · rw [Finset.sum_image (fun j _ j' _ h => (Prod.mk.inj h).2)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hq : z ∈ sh.Q (n, j) := by
      simp only [Q, Finset.mem_range.1 hj, if_true]; exact hn
    rw [indicator_of_mem hq]
  · intro k hk
    apply indicator_of_notMem
    intro hq
    apply hk
    obtain ⟨h1, h2⟩ := sh.mem_Q hq
    have := sh.P_unique hn h2
    exact Finset.mem_image.2 ⟨k.2, Finset.mem_range.2 (by rw [this]; exact h1), by rw [this]⟩

theorem tsum_S {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (b : Y → M) {z : ℂ}
    (hS : z ∈ S) : ∑' k, (sh.Q k).indicator (fun z => b (sh.s k.1 k.2 z)) z = 0 :=
  (tsum_congr fun k => indicator_of_notMem (fun hq => sh.Q_S hq hS) _).trans tsum_zero

theorem trY_eq_tsum_indicator (b : Y → ℝ) (z : ℂ) :
    trY p b z = ∑' k, (sh.Q k).indicator (fun z => b (sh.s k.1 k.2 z)) z := by
  unfold trY; split_ifs with h
  · exact (sh.tsum_S b h).symm
  · exact sh.finsum_tsum b h

theorem complexTrace_eq_tsum_sheets (b : Y → ℂ) (z : ℂ) :
    fibreTrace₂ p b z = ∑' k, (sh.Q k).indicator (fun z => b (sh.s k.1 k.2 z)) z := by
  unfold fibreTrace₂; split_ifs with h
  · exact (sh.tsum_S b h).symm
  · exact sh.finsum_tsum b h

theorem summable_ind {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (b : Y → M) (z : ℂ) :
    Summable fun k => (sh.Q k).indicator (fun z => b (sh.s k.1 k.2 z)) z := by
  obtain ⟨F, hF⟩ := sh.fin_Q z
  exact summable_of_ne_finset_zero fun k hk => indicator_of_notMem (hF k hk) _

include sh in
theorem trY_nonneg {b : Y → ℝ} (hb : ∀ y, 0 ≤ b y) (z : ℂ) : 0 ≤ trY p b z := by
  rw [sh.trY_eq_tsum_indicator]; exact tsum_nonneg fun k => indicator_nonneg (fun _ _ => hb _) _

include sh in
theorem trY_comp_proj_mul (c : ℂ → ℝ) (G : Y → ℝ) (z : ℂ) :
    trY p (fun y => c (p y : ℂ) * G y) z = c z * trY p G z := by
  rw [sh.trY_eq_tsum_indicator, sh.trY_eq_tsum_indicator, ← tsum_mul_left]
  congr 1; funext k
  by_cases hq : z ∈ sh.Q k
  · simp only [indicator_of_mem hq, sh.ps hq]
  · simp only [indicator_of_notMem hq, mul_zero]

theorem lintegral_ν (G : (ℕ × ℕ) × ℂ → ℝ≥0∞) :
    ∫⁻ x, G x ∂sh.ν = ∑' k, ∫⁻ z in sh.Q k, G (k, z) := by
  unfold ν
  rw [lintegral_sum_measure]
  congr 1; funext k
  rw [(measurableEmbedding_prodMk_left k).lintegral_map]

theorem integral_ν {G : (ℕ × ℕ) × ℂ → ℂ} (hG : Integrable G sh.ν) :
    ∫ x, G x ∂sh.ν = ∑' k, ∫ z in sh.Q k, G (k, z) := by
  unfold ν at hG ⊢
  rw [integral_sum_measure hG]
  congr 1; funext k
  rw [(measurableEmbedding_prodMk_left k).integral_map]

theorem ae_ν : ∀ᵐ x ∂sh.ν, x.2 ∈ sh.Q x.1 := by
  rw [ae_iff]
  have hA : MeasurableSet {x : (ℕ × ℕ) × ℂ | ¬ x.2 ∈ sh.Q x.1} := by
    have : {x : (ℕ × ℕ) × ℂ | ¬ x.2 ∈ sh.Q x.1} = ⋃ k, {k} ×ˢ (sh.Q k)ᶜ := by
      ext ⟨k, z⟩; simp
    rw [this]
    exact MeasurableSet.iUnion fun k => (measurableSet_singleton k).prod (sh.Q_meas k).compl
  unfold ν
  rw [Measure.sum_apply _ hA, ENNReal.tsum_eq_zero]
  intro k
  have hk := (measurableEmbedding_prodMk_left (β := ℂ) k).measurable
  rw [Measure.map_apply hk hA, Measure.restrict_apply (hk hA)]
  convert measure_empty (μ := (volume : Measure ℂ))
  ext z; simp

theorem aestronglyMeasurable_sheets_iff {M : Type*} [TopologicalSpace M] [TopologicalSpace.PseudoMetrizableSpace M]
    {G : (ℕ × ℕ) × ℂ → M} :
    AEStronglyMeasurable G sh.ν ↔
      ∀ k, AEStronglyMeasurable (fun z => G (k, z)) (volume.restrict (sh.Q k)) := by
  unfold ν
  rw [aestronglyMeasurable_sum_measure_iff]
  exact forall_congr' fun k => (measurableEmbedding_prodMk_left k).aestronglyMeasurable_map_iff

theorem core_lint (G : Y → ℝ) (hG : ∀ y, 0 ≤ G y)
    (hm : AEStronglyMeasurable (sh.lift G) sh.ν) :
    ∫⁻ z, ENNReal.ofReal (trY p G z) = ∫⁻ x, ENNReal.ofReal (sh.lift G x) ∂sh.ν ∧
      AEStronglyMeasurable (trY p G) volume := by
  have hm' := sh.aestronglyMeasurable_sheets_iff.1 hm
  have htr : ∀ z, ENNReal.ofReal (trY p G z) =
      ∑' k, (sh.Q k).indicator (fun z => ENNReal.ofReal (G (sh.s k.1 k.2 z))) z := by
    intro z
    rw [sh.trY_eq_tsum_indicator, ENNReal.ofReal_tsum_of_nonneg (fun k => indicator_nonneg (fun _ _ => hG _) _)
      (sh.summable_ind G z)]
    congr 1; funext k
    by_cases hq : z ∈ sh.Q k
    · simp only [indicator_of_mem hq]
    · simp only [indicator_of_notMem hq, ENNReal.ofReal_zero]
  have hmk : ∀ k, AEMeasurable
      (fun z => (sh.Q k).indicator (fun z => ENNReal.ofReal (G (sh.s k.1 k.2 z))) z) volume :=
    fun k => (aemeasurable_indicator_iff (sh.Q_meas k)).2 (hm' k).aemeasurable.ennreal_ofReal
  constructor
  · rw [sh.lintegral_ν]
    simp_rw [htr]
    rw [lintegral_tsum hmk]
    congr 1; funext k
    rw [lintegral_indicator (sh.Q_meas k)]
    rfl
  · have : trY p G = fun z =>
        (∑' k, (sh.Q k).indicator (fun z => ENNReal.ofReal (G (sh.s k.1 k.2 z))) z).toReal := by
      funext z; rw [← htr, ENNReal.toReal_ofReal (sh.trY_nonneg hG z)]
    rw [this]
    exact (AEMeasurable.ennreal_tsum hmk).ennreal_toReal.aestronglyMeasurable

theorem core_int (F : Y → ℂ) (hi : Integrable (sh.lift F) sh.ν) :
    ∫ z, fibreTrace₂ p F z = ∫ x, sh.lift F x ∂sh.ν := by
  have hm' := sh.aestronglyMeasurable_sheets_iff.1 hi.1
  have h2 : ∫⁻ x, ‖sh.lift F x‖ₑ ∂sh.ν < ∞ := hi.2
  have hmk : ∀ k, AEStronglyMeasurable ((sh.Q k).indicator (fun z => F (sh.s k.1 k.2 z)))
      volume := fun k => (aestronglyMeasurable_indicator_iff (sh.Q_meas k)).2 (hm' k)
  rw [sh.integral_ν hi]
  simp_rw [sh.complexTrace_eq_tsum_sheets F]
  rw [integral_tsum hmk]
  · congr 1; funext k; rw [integral_indicator (sh.Q_meas k)]; rfl
  · rw [sh.lintegral_ν] at h2
    refine ne_of_lt (lt_of_eq_of_lt ?_ h2)
    congr 1; funext k
    rw [← lintegral_indicator (sh.Q_meas k)]
    congr 1; funext z
    rw [enorm_indicator_eq_indicator_enorm]; rfl

theorem memLp_two_lift_and_integral_norm_sq_eq (F : Y → ℂ) (hm : AEStronglyMeasurable (sh.lift F) sh.ν)
    (hi : Integrable (trY p fun y => ‖F y‖ ^ 2)) :
    MemLp (sh.lift F) 2 sh.ν ∧
      ∫ x, ‖sh.lift F x‖ ^ 2 ∂sh.ν = ∫ z, trY p (fun y => ‖F y‖ ^ 2) z := by
  have hmG : AEStronglyMeasurable (sh.lift fun y => ‖F y‖ ^ 2) sh.ν := hm.norm.pow 2
  obtain ⟨hl, -⟩ := sh.core_lint (fun y => ‖F y‖ ^ 2) (fun y => by positivity) hmG
  have hnn : ∀ z, 0 ≤ trY p (fun y => ‖F y‖ ^ 2) z := sh.trY_nonneg (fun y => by positivity)
  have hfin : ∫⁻ x, ENNReal.ofReal (‖sh.lift F x‖ ^ 2) ∂sh.ν < ∞ := by
    have := (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)).1 hi.2
    rw [hl] at this; exact this
  have hint : Integrable (fun x => ‖sh.lift F x‖ ^ 2) sh.ν :=
    ⟨hmG, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by positivity)).2 hfin⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).2 hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity) hint.1,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hi.1, hl]
  rfl

theorem aestronglyMeasurable_lift (F : Y → ℂ)
    (hcont : ∀ n j, j < sh.d n → ContinuousOn (F ∘ sh.s n j) (sh.O n)) :
    AEStronglyMeasurable (sh.lift F) sh.ν := by
  rw [sh.aestronglyMeasurable_sheets_iff]; intro k
  by_cases hk : k.2 < sh.d k.1
  · have hQ : sh.Q k = sh.P k.1 := by simp only [Q, hk, if_true]
    rw [hQ]
    exact ((hcont _ _ hk).mono (sh.P_sub _)).aestronglyMeasurable (sh.P_meas _)
  · have hQ : sh.Q k = ∅ := by simp only [Q, hk, if_false]
    rw [hQ, Measure.restrict_empty]; exact aestronglyMeasurable_zero_measure _

theorem dbar_lift_cont (hc : Cov S Y p) {a : Y → ℂ} (ha : SmoothY p a) (n j : ℕ)
    (hj : j < sh.d n) : ContinuousOn (dbarOnCover p a ∘ sh.s n j) (sh.O n) :=
  (dbar_contOn (sh.isOpen n) (ha _ _ (sh.sec n j hj))).congr fun z hz =>
    dbarOnCover_apply_section hc (sh.sec n j hj) a hz

theorem integrable_trY_norm_sq (hc : Cov S Y p) (F : Y → ℂ) (hF : HasCompactSupport F)
    (hcont : ∀ n j, j < sh.d n → ContinuousOn (F ∘ sh.s n j) (sh.O n)) :
    Integrable (trY p fun y => ‖F y‖ ^ 2) := by
  set K := (fun y => ((p y : Base S) : ℂ)) '' tsupport F
  have hK : IsCompact K := hF.isCompact.image (continuous_subtype_val.comp hc.cov.continuous)
  have hcontS : ContinuousOn (trY p fun y => ‖F y‖ ^ 2) Sᶜ := by
    intro z hz
    obtain ⟨n, hn⟩ := sh.cover z hz
    have heq : (trY p fun y => ‖F y‖ ^ 2) =ᶠ[𝓝 z]
        fun w => ∑ j ∈ Finset.range (sh.d n), ‖F (sh.s n j w)‖ ^ 2 := by
      filter_upwards [(sh.isOpen n).mem_nhds hn] with w hw
      rw [trY, dif_neg (sh.sub n hw), sh.finsum_O _ hw]
    have hca : ContinuousAt (fun w => ∑ j ∈ Finset.range (sh.d n), ‖F (sh.s n j w)‖ ^ 2) z := by
      refine ContinuousOn.continuousAt ?_ ((sh.isOpen n).mem_nhds hn)
      exact continuousOn_finset_sum _ fun j hj => (hcont n j (Finset.mem_range.1 hj)).norm.pow 2
    exact (hca.congr heq.symm).continuousWithinAt
  have hKS : K ⊆ Sᶜ := by rintro _ ⟨y, -, rfl⟩; exact (p y).2
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero
    ((hcontS.mono hKS).integrableOn_compact hK) ?_
  intro z hz
  rw [sh.trY_eq_tsum_indicator]
  refine (tsum_congr fun k => ?_).trans tsum_zero
  by_cases hq : z ∈ sh.Q k
  · rw [indicator_of_mem hq]
    have : F (sh.s k.1 k.2 z) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hy => hz ⟨_, hy, sh.ps hq⟩
    simp [this]
  · exact indicator_of_notMem hq _

end Sheets

end NonPolarizableAndCovers

end
