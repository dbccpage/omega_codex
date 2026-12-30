import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real ENNReal

namespace AreaFormPushforward

variable {S : Surf} {x : S.C → ℂ}

private structure IsCover (S : Surf) (x : S.C → ℂ) (ψ : ℕ → ℂ → S.C) (U D : ℕ → Set ℂ) : Prop where
  param : ∀ n, S.Param (ψ n) (U n)
  sub : ∀ n, D n ⊆ U n
  meas : ∀ n, MeasurableSet (D n)
  inv : ∀ n, ∀ z ∈ U n, x (ψ n z) = z ∧ S.del 0 x (ψ n z) * S.jac (ψ n) z = 1
  disj : Pairwise (Function.onFun Disjoint fun n => ψ n '' D n)
  fin : (⋃ n, ψ n '' D n)ᶜ.Finite

private lemma finite_bad (hx : S.IsMeromorphicTensor 0 x) (h0 : ¬ S.del 0 x =ᶠ[cofinite] 0) :
    {P | ¬ (S.HolAt 0 x P ∧ S.del 0 x P ≠ 0)}.Finite := by
  have hd : S.IsMeromorphicTensor 1 (S.del 0 x) := fun P => (hx P).del
  rcases hd.zero_or_div with h | ⟨D, hD⟩
  · exact absurd h h0
  exact Filter.eventually_cofinite.1 (hx.eventually_holAt.and hD.eventually_ne)

private lemma finite_fibre (hx : S.IsMeromorphicTensor 0 x) (h0 : ¬ S.del 0 x =ᶠ[cofinite] 0) (t : ℂ) :
    (x ⁻¹' {t}).Finite := by
  have hm : S.IsMeromorphicTensor 0 (fun P => x P - t) := fun P => (hx P).sub (Surf.IsMeromorphicTensorAt.const t)
  rcases hm.zero_or_div with h | ⟨D, hD⟩
  · exfalso
    apply h0
    filter_upwards [h] with P hP
    have e : x =ᶠ[𝓝 P] fun _ => t := by
      rw [← nhdsNE_sup_pure P]
      refine Filter.eventually_sup.2 ⟨(Surf.nhdsNE_le_cofinite P) (h.mono fun Q hQ => ?_),
        Filter.eventually_pure.2 ?_⟩
      · simpa [sub_eq_zero] using hQ
      · simpa [sub_eq_zero] using hP
    rw [Surf.del_congr e]
    simp only [Surf.del, Surf.chartCoeff_type_zero_zero, Pi.zero_apply]
    exact wirtingerDz_const t
  · have e : {P | x P = t}.Finite := by
      simpa [sub_eq_zero] using Filter.eventually_cofinite.1 hD.eventually_ne
    exact e

private lemma exists_cover (hx : S.IsMeromorphicTensor 0 x) (h0 : ¬ S.del 0 x =ᶠ[cofinite] 0) :
    ∃ (ψ : ℕ → ℂ → S.C) (U D : ℕ → Set ℂ), IsCover S x ψ U D := by
  classical
  have hP : ∀ P, ∃ ψ : ℂ → S.C, ∃ U : Set ℂ, S.Param ψ U ∧
      (S.HolAt 0 x P ∧ S.del 0 x P ≠ 0 → P ∈ ψ '' U) ∧
      ∀ z ∈ U, x (ψ z) = z ∧ S.del 0 x (ψ z) * S.jac ψ z = 1 := by
    intro P
    by_cases hg : S.HolAt 0 x P ∧ S.del 0 x P ≠ 0
    · obtain ⟨ψ, U, hψ, hU, hψP, hz⟩ := Surf.exists_param hg.1 hg.2
      exact ⟨ψ, U, hψ, fun _ => ⟨x P, hU, hψP⟩, hz⟩
    · exact ⟨fun _ => P, ∅, ⟨isOpen_empty, injOn_empty _, continuousOn_empty _,
        fun z hz => hz.elim⟩, fun h => (hg h).elim, fun z hz => hz.elim⟩
  choose ψ0 U0 hψ0 hcov hinv using hP
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun P => ψ0 P '' U0 P)
    fun P => (hψ0 P).isOpen_image
  obtain ⟨P0⟩ : Nonempty S.C := inferInstance
  obtain ⟨f, hf⟩ := (hTc.insert P0).exists_eq_range (insert_nonempty _ _)
  set O : ℕ → Set S.C := fun n => ψ0 (f n) '' U0 (f n) with hO
  have hOU : ⋃ n, O n = ⋃ P, ψ0 P '' U0 P := by
    apply subset_antisymm
    · exact iUnion_subset fun n => subset_iUnion (fun P => ψ0 P '' U0 P) (f n)
    · rw [← hTU]
      intro Q hQ
      simp only [mem_iUnion] at hQ
      obtain ⟨P, hPT, hQP⟩ := hQ
      have : P ∈ range f := hf ▸ mem_insert_of_mem _ hPT
      obtain ⟨n, rfl⟩ := this
      exact mem_iUnion.2 ⟨n, hQP⟩
  have hOm : ∀ n, MeasurableSet (O n) := fun n => (hψ0 (f n)).isOpen_image.measurableSet
  set D : ℕ → Set ℂ := fun n =>
    U0 (f n) ∩ (U0 (f n)).piecewise (ψ0 (f n)) (fun _ => P0) ⁻¹' disjointed O n with hD
  have him : ∀ n, ψ0 (f n) '' D n = disjointed O n := by
    intro n
    ext Q
    constructor
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      simpa [Set.piecewise_eq_of_mem _ _ _ hz] using hz'
    · intro hQ
      obtain ⟨z, hz, rfl⟩ := disjointed_subset O n hQ
      exact ⟨z, ⟨hz, by simpa [Set.piecewise_eq_of_mem _ _ _ hz] using hQ⟩, rfl⟩
  refine ⟨fun n => ψ0 (f n), fun n => U0 (f n), D, ⟨fun n => hψ0 _, fun n => inter_subset_left,
    fun n => ?_, fun n => hinv _, ?_, ?_⟩⟩
  · exact (hψ0 (f n)).isOpen.measurableSet.inter
      ((ContinuousOn.measurable_piecewise (hψ0 (f n)).cont continuousOn_const
        (hψ0 (f n)).isOpen.measurableSet) (MeasurableSet.disjointed hOm n))
  · intro m n hmn
    simp only [Function.onFun, him]
    exact disjoint_disjointed O hmn
  · have e : (⋃ n, ψ0 (f n) '' D n) = ⋃ P, ψ0 P '' U0 P := by
      simp only [him]
      rw [iUnion_disjointed, hOU]
    rw [e]
    refine (finite_bad hx h0).subset fun Q hQ hg => hQ (mem_iUnion.2 ⟨Q, hcov Q hg⟩)

private lemma IsCover.fibre_sum {ψ : ℕ → ℂ → S.C} {U D : ℕ → Set ℂ} (c : IsCover S x ψ U D)
    {M : Type*} [AddCommMonoid M] [TopologicalSpace M] {t : ℂ}
    (ht : t ∉ x '' (⋃ n, ψ n '' D n)ᶜ) (hfin : (x ⁻¹' {t}).Finite) (f : S.C → M) :
    ∑ᶠ P ∈ x ⁻¹' {t}, f P = ∑' n, (D n).indicator (fun z => f (ψ n z)) t := by
  classical
  set I : Set ℕ := {n | t ∈ D n}
  have hmem : ∀ n ∈ I, x (ψ n t) = t := fun n hn => (c.inv n t (c.sub n hn)).1
  have hinj : InjOn (fun n => ψ n t) I := by
    intro m hm n hn e
    by_contra hmn
    have e' : ψ m t = ψ n t := e
    have h1 : ψ m t ∈ ψ m '' D m := mem_image_of_mem _ hm
    have h2 : ψ m t ∈ ψ n '' D n := e' ▸ mem_image_of_mem _ hn
    exact Set.disjoint_left.1 (c.disj hmn) h1 h2
  have himg : (fun n => ψ n t) '' I = x ⁻¹' {t} := by
    ext P
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact hmem n hn
    · intro hP
      have hPU : P ∈ ⋃ n, ψ n '' D n := by
        by_contra hPE
        exact ht ⟨P, hPE, hP⟩
      obtain ⟨n, z, hz, rfl⟩ := mem_iUnion.1 hPU
      have hzt : z = t := by
        have := (c.inv n z (c.sub n hz)).1
        rw [← this]
        exact hP
      subst hzt
      exact ⟨n, hz, rfl⟩
  have hI : I.Finite := Set.Finite.of_finite_image (himg ▸ hfin) hinj
  rw [← himg, finsum_mem_image hinj, finsum_mem_eq_finite_toFinset_sum _ hI]
  rw [tsum_eq_sum (s := hI.toFinset)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have : t ∈ D n := by simpa [I] using hn
    simp [Set.indicator_of_mem this]
  · intro n hn
    have : t ∉ D n := by simpa [I] using hn
    simp [Set.indicator_of_notMem this]

private lemma pull_eq {ψ : ℂ → S.C} {z : ℂ} (h : S.C → ℂ) (hz : S.del 0 x (ψ z) * S.jac ψ z = 1) :
    S.pull 1 1 h ψ z = h (ψ z) / (‖S.del 0 x (ψ z)‖ ^ 2 : ℝ) := by
  have hj : S.jac ψ z = (S.del 0 x (ψ z))⁻¹ := eq_inv_of_mul_eq_one_right hz
  simp only [Surf.pull, zpow_one, hj, map_inv₀]
  rw [mul_assoc, ← mul_inv, Complex.mul_conj, Complex.normSq_eq_norm_sq, div_eq_mul_inv]

private lemma IsCover.lintegral_pieces {ψ : ℕ → ℂ → S.C} {U D : ℕ → Set ℂ} (c : IsCover S x ψ U D)
    (h : S.C → ℂ) {V : Set ℂ} (hV : MeasurableSet V) :
    ∫⁻ P in x ⁻¹' V, ‖S.dens h P‖ₑ ∂S.area =
      ∑' n, ∫⁻ t in D n ∩ V, ‖h (ψ n t) / (‖S.del 0 x (ψ n t)‖ ^ 2 : ℝ)‖ₑ := by
  have himg : ∀ n, x ⁻¹' V ∩ ψ n '' D n = ψ n '' (D n ∩ V) := by
    intro n; ext P; constructor
    · rintro ⟨hP, z, hz, rfl⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      have e := (c.inv n z (c.sub n hz)).1
      rw [mem_preimage, e] at hP
      exact hP
    · rintro ⟨z, ⟨hz, hzV⟩, rfl⟩
      refine ⟨?_, z, hz, rfl⟩
      rw [mem_preimage, (c.inv n z (c.sub n hz)).1]
      exact hzV
  have hae : (x ⁻¹' V : Set S.C) =ᵐ[S.area] (⋃ n, ψ n '' (D n ∩ V) : Set S.C) := by
    refine Surf.ae_of_cofinite (c.fin.eventually_cofinite_notMem.mono fun P hP => ?_)
    rw [mem_compl_iff, not_not] at hP
    obtain ⟨n, hn⟩ := mem_iUnion.1 hP
    refine propext ⟨fun hPV => mem_iUnion.2 ⟨n, himg n ▸ ⟨hPV, hn⟩⟩, fun hP' => ?_⟩
    obtain ⟨m, hm⟩ := mem_iUnion.1 hP'
    exact ((himg m).symm ▸ hm : P ∈ x ⁻¹' V ∩ ψ m '' D m).1
  rw [setLIntegral_congr hae, lintegral_iUnion (fun n => (c.param n).measurableSet_image
    ((c.meas n).inter hV) (inter_subset_left.trans (c.sub n)))
    (fun m n hmn => (c.disj hmn).mono (image_mono inter_subset_left) (image_mono inter_subset_left))]
  congr 1
  funext n
  rw [(c.param n).lintegral ((c.meas n).inter hV) (inter_subset_left.trans (c.sub n)) h]
  refine setLIntegral_congr_fun ((c.meas n).inter hV) (fun t ht => ?_)
  rw [pull_eq h (c.inv n t (c.sub n ht.1)).2]

private lemma IsCover.aestronglyMeasurable {ψ : ℕ → ℂ → S.C} {U D : ℕ → Set ℂ}
    (c : IsCover S x ψ U D) (hx : S.IsMeromorphicTensor 0 x) {h : S.C → ℂ}
    (hm : AEStronglyMeasurable (S.dens h) S.area) (n : ℕ) :
    AEStronglyMeasurable
      (fun t => (D n).indicator (fun z => h (ψ n z) / (‖S.del 0 x (ψ n z)‖ ^ 2 : ℝ)) t) volume := by
  classical
  set q : S.C → ℂ := fun P => S.del 0 x P * conj (S.del 0 x P) with hq
  have hqm : Measurable (S.dens q) := by
    apply Surf.measurable_dens
    filter_upwards [hx.eventually_holAt] with P hP
    have h1 : S.SurfaceContDiffAt 0 1 0 (S.del 0 x) P := hP.del.smoothAt.surfaceContDiffAt_of_smoothAt 0
    have h2 : S.SurfaceContDiffAt 0 0 1 (fun Q => conj (S.del 0 x Q)) P := h1.conj
    simpa using h1.mul h2
  obtain ⟨P0⟩ : Nonempty S.C := inferInstance
  set ψt : ℂ → S.C := (U n).piecewise (ψ n) (fun _ => P0) with hψt
  have hψm : Measurable ψt := ContinuousOn.measurable_piecewise (c.param n).cont
    continuousOn_const (c.param n).isOpen.measurableSet
  have hac : (volume.restrict (D n)).map ψt ≪ S.area := by
    refine Measure.AbsolutelyContinuous.mk fun B hB hB0 => ?_
    rw [Measure.map_apply hψm hB, Measure.restrict_apply (hψm hB)]
    have hW : MeasurableSet (ψt ⁻¹' B ∩ D n) := (hψm hB).inter (c.meas n)
    have hWU : ψt ⁻¹' B ∩ D n ⊆ U n := inter_subset_right.trans (c.sub n)
    have key := (c.param n).lintegral hW hWU q
    have h1 : ∫⁻ z in ψt ⁻¹' B ∩ D n, ‖S.pull 1 1 q (ψ n) z‖ₑ = volume (ψt ⁻¹' B ∩ D n) := by
      rw [← setLIntegral_one]
      refine setLIntegral_congr_fun hW (fun z hz => ?_)
      have hz' := (c.inv n z (hWU hz)).2
      rw [pull_eq q hz']
      have hd : S.del 0 x (ψ n z) ≠ 0 := left_ne_zero_of_mul_eq_one hz'
      have hn : ((‖S.del 0 x (ψ n z)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hd)
      simp only [hq, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [div_self hn]
      simp
    have h2 : ψ n '' (ψt ⁻¹' B ∩ D n) ⊆ B := by
      rintro _ ⟨z, ⟨hzB, hzD⟩, rfl⟩
      simpa [hψt, Set.piecewise_eq_of_mem _ _ _ (c.sub n hzD)] using hzB
    rw [← h1, ← key]
    exact le_antisymm ((lintegral_mono_set h2).trans (setLIntegral_measure_zero _ _ hB0).le)
      bot_le
  have hhm : AEStronglyMeasurable (fun t => S.dens h (ψt t)) (volume.restrict (D n)) :=
    (hm.mono_ac hac).comp_aemeasurable hψm.aemeasurable
  have hqi : AEStronglyMeasurable (fun t => (S.dens q (ψt t))⁻¹) (volume.restrict (D n)) :=
    (hqm.comp hψm).inv.aestronglyMeasurable
  refine (aestronglyMeasurable_indicator_iff (c.meas n)).2 ((hhm.mul hqi).congr ?_)
  refine (ae_restrict_mem (c.meas n)).mono fun z hz => ?_
  have hzU := c.sub n hz
  have hd : S.del 0 x (ψ n z) ≠ 0 := left_ne_zero_of_mul_eq_one (c.inv n z hzU).2
  have hw : ((S.wt (ψ n z) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Surf.wt_pos _).ne'
  have hn : ((‖S.del 0 x (ψ n z)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hd)
  have hψz : ψt z = ψ n z := Set.piecewise_eq_of_mem _ _ _ hzU
  show S.dens h (ψt z) * (S.dens q (ψt z))⁻¹ = h (ψ n z) / (‖S.del 0 x (ψ n z)‖ ^ 2 : ℝ)
  rw [hψz, Surf.dens_eq, Surf.dens_eq]
  simp only [hq, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  field_simp

private lemma IsCover.finite_index {ψ : ℕ → ℂ → S.C} {U D : ℕ → Set ℂ} (c : IsCover S x ψ U D)
    {t : ℂ} (hfin : (x ⁻¹' {t}).Finite) : {n | t ∈ D n}.Finite := by
  refine Set.Finite.of_finite_image (f := fun n => ψ n t)
    (hfin.subset (image_subset_iff.2 fun n hn => (c.inv n t (c.sub n hn)).1)) ?_
  intro m hm n hn heq
  by_contra hne
  have e : ψ m t ∈ ψ n '' D n := by
    rw [show ψ m t = ψ n t from heq]
    exact ⟨t, hn, rfl⟩
  exact Set.disjoint_left.1 (c.disj hne) ⟨t, hm, rfl⟩ e

private lemma IsCover.ae_not_mem {ψ : ℕ → ℂ → S.C} {U D : ℕ → Set ℂ} (c : IsCover S x ψ U D) :
    ∀ᵐ t ∂(volume : Measure ℂ), t ∉ x '' (⋃ n, ψ n '' D n)ᶜ :=
  measure_eq_zero_iff_ae_notMem.1 ((c.fin.image x).measure_zero _)

private lemma push_lintegral {h : S.C → ℂ} (hx : S.IsMeromorphicTensor 0 x) (h0 : ¬ S.del 0 x =ᶠ[cofinite] 0)
    (hm : AEStronglyMeasurable (S.dens h) S.area) {V : Set ℂ} (hV : MeasurableSet V) :
    ∫⁻ P in x ⁻¹' V, ‖S.dens h P‖ₑ ∂S.area =
      ∫⁻ t in V, ∑ᶠ P ∈ x ⁻¹' {t}, ‖h P / (‖S.del 0 x P‖ ^ 2 : ℝ)‖ₑ := by
  obtain ⟨ψ, U, D, c⟩ := exists_cover hx h0
  rw [c.lintegral_pieces h hV]
  have e : ∀ n, ∫⁻ t in D n ∩ V, ‖h (ψ n t) / (‖S.del 0 x (ψ n t)‖ ^ 2 : ℝ)‖ₑ =
      ∫⁻ t in V, ‖(D n).indicator (fun z => h (ψ n z) / (‖S.del 0 x (ψ n z)‖ ^ 2 : ℝ)) t‖ₑ := by
    intro n
    rw [← Measure.restrict_restrict (c.meas n), ← lintegral_indicator (c.meas n)]
    simp only [enorm_indicator_eq_indicator_enorm]
  simp only [e]
  rw [← lintegral_tsum fun n => ((c.aestronglyMeasurable hx hm n).enorm).restrict]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [c.ae_not_mem] with t ht
  rw [c.fibre_sum ht (finite_fibre hx h0 t)]
  simp only [enorm_indicator_eq_indicator_enorm]

private lemma push_int {h : S.C → ℂ} (hx : S.IsMeromorphicTensor 0 x) (h0 : ¬ S.del 0 x =ᶠ[cofinite] 0)
    (hi : S.AreaIntegrable h) :
    Integrable (fun t : ℂ => ∑ᶠ P ∈ x ⁻¹' {t}, h P / (‖S.del 0 x P‖ ^ 2 : ℝ)) ∧
      S.int h = ∫ t : ℂ, ∑ᶠ P ∈ x ⁻¹' {t}, h P / (‖S.del 0 x P‖ ^ 2 : ℝ) := by
  obtain ⟨ψ, U, D, c⟩ := exists_cover hx h0
  set g : ℕ → ℂ → ℂ := fun n t =>
    (D n).indicator (fun z => h (ψ n z) / (‖S.del 0 x (ψ n z)‖ ^ 2 : ℝ)) t with hg
  have hm := hi.aestronglyMeasurable
  have hgm : ∀ n, AEStronglyMeasurable (g n) volume := c.aestronglyMeasurable hx hm
  have hfin : ∑' n, ∫⁻ t, ‖g n t‖ₑ = ∫⁻ P, ‖S.dens h P‖ₑ ∂S.area := by
    have e := c.lintegral_pieces h MeasurableSet.univ
    rw [preimage_univ, Measure.restrict_univ] at e
    rw [e]
    congr 1
    funext n
    simp only [hg, enorm_indicator_eq_indicator_enorm, inter_univ]
    rw [lintegral_indicator (c.meas n)]
  have hlt : ∑' n, ∫⁻ t, ‖g n t‖ₑ ≠ ⊤ := hfin ▸ hi.2.ne
  have hF : (fun t : ℂ => ∑ᶠ P ∈ x ⁻¹' {t}, h P / (‖S.del 0 x P‖ ^ 2 : ℝ)) =ᵐ[volume]
      fun t => ∑' n, g n t := by
    filter_upwards [c.ae_not_mem] with t ht
    exact c.fibre_sum ht (finite_fibre hx h0 t) _
  have hsum : ∀ᵐ t ∂(volume : Measure ℂ), Summable fun n => g n t := by
    refine Eventually.of_forall fun t => summable_of_hasFiniteSupport ?_
    refine (c.finite_index (finite_fibre hx h0 t)).subset fun n hn => ?_
    by_contra hn'
    exact hn (Set.indicator_of_notMem (s := D n) hn' _)
  have hsm : AEStronglyMeasurable (fun t => ∑' n, g n t) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N t => ∑ n ∈ Finset.range N, g n t)
      (fun N => Finset.aestronglyMeasurable_fun_sum _ fun n _ => hgm n)
      (hsum.mono fun t ht => ht.hasSum.tendsto_sum_nat)
  have hint : Integrable (fun t => ∑' n, g n t) := by
    refine ⟨hsm, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun t => enorm_tsum_le_tsum_enorm) ?_
    rw [lintegral_tsum fun n => (hgm n).enorm]
    exact lt_top_iff_ne_top.2 hlt
  refine ⟨hint.congr hF.symm, ?_⟩
  rw [integral_congr_ae hF, integral_tsum hgm hlt]
  have hU : (univ : Set S.C) =ᵐ[S.area] ⋃ n, ψ n '' D n := by
    refine Surf.ae_of_cofinite (c.fin.eventually_cofinite_notMem.mono fun P hP => ?_)
    rw [mem_compl_iff, not_not] at hP
    exact propext ⟨fun _ => hP, fun _ => trivial⟩
  rw [Surf.int, ← setIntegral_univ, setIntegral_congr_set hU,
    integral_iUnion (fun n => (c.param n).measurableSet_image (c.meas n) (c.sub n)) c.disj
      hi.integrableOn]
  congr 1
  funext n
  rw [(c.param n).setIntegral (c.meas n) (c.sub n) h,
    setIntegral_congr_fun (c.meas n) (fun t ht => pull_eq h (c.inv n t (c.sub n ht)).2),
    ← integral_indicator (c.meas n)]

end AreaFormPushforward

theorem pushforwardLemmas_holds : PushforwardLemmasOf := by
  show PushforwardLemmas
  exact ⟨fun hx h0 hi => AreaFormPushforward.push_int hx h0 hi,
    fun hx h0 hm _ hV => AreaFormPushforward.push_lintegral hx h0 hm hV⟩

end AbcNumberFields.Torelli
