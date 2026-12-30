import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.IntegrandBound
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ComplexOrder ENNReal
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z ArtinGaloisProofs.StabilizerFiniteness
set_option linter.unusedSectionVars false

theorem thMeas : ThMeas := by
  intro h1 h2 h3 h4 h5 K _ _ N X D η' η hD h' hη φ hφ P hPol
  refine (thetaIntegrand_meas X h1 h3 hPol hφ h' hη).aestronglyMeasurable.congr ?_
  refine (ae_restrict_iff' ((measurableSet_slab_of_isFD X hD).prod hD.1)).2 (Filter.Eventually.of_forall fun z hz => ?_)
  have hc1 := hD.2.1 _ hz.1.1
  have hc2 := hD.2.1 _ hz.2
  simp only [thetaValueExtendZero, hc1, hc2, and_self, ite_true]

set_option maxHeartbeats 800000 in
theorem thFin : ThFin := by
  intro h1 h2 h3 h4 h5 K _ _ N X D η' η hD h' hη φ hφ P hPol t
  haveI := countable_ga_quotient X
  haveI : SigmaFinite X.μ := by
    show SigmaFinite ((volume : Measure X.H).prod Measure.count)
    infer_instance
  obtain ⟨C', A', hC'c, hC'sub, hcpt'⟩ := h'.cpt
  obtain ⟨C, A, hCc, hCsub, hcpt⟩ := hη.cpt
  have hFm : Measurable (ThetaFinitenessIntegrand X P φ η' η t) := Fz_meas h1 h3 hPol hφ h' hη
  have hpos : ∀ z ∈ X.slab D ×ˢ D, ‖(X.m z.2 / X.m z.1) ^ t * ‖thv X P φ z.1.2.out z.2.2.out z.1.1 z.2.1
      (η' z.1.1 z.1.2.out) (η z.2.1 z.2.2.out)‖‖ₑ = ThetaFinitenessIntegrand X P φ η' η t z := by
    intro z hz
    have hc1 := hD.2.1 _ hz.1.1
    have hc2 := hD.2.1 _ hz.2
    have hm1 := m_pos X hc1
    have hm2 := m_pos X hc2
    rw [Real.enorm_eq_ofReal (by positivity)]
    simp only [ThetaFinitenessIntegrand, thetaValueExtendZero, hc1, hc2, and_self, ite_true]
    congr 1
    rw [Real.div_rpow hm2.le hm1.le, Real.rpow_neg hm1.le, div_eq_mul_inv]
  show ∫⁻ z in X.slab D ×ˢ D, _ ∂(X.μ.prod X.μ) < ∞
  rw [setLIntegral_congr_fun ((measurableSet_slab_of_isFD X hD).prod hD.1) hpos, ← Measure.prod_restrict,
    lintegral_prod _ hFm.aemeasurable]
  have hE : MeasurableSet (ConeAsCompactUnion X C ×ˢ ClassesOfFinset X A) := (Sc_meas X hCc).prod MeasurableSpace.measurableSet_top
  have hEc : ∀ z ∈ ConeAsCompactUnion X C ×ˢ ClassesOfFinset X A, z.1 ∈ X.cone := fun z hz => Sc_cone X hCsub hz.1
  have hin : ∀ z1, ∫⁻ z2 in D, ThetaFinitenessIntegrand X P φ η' η t (z1, z2) ∂X.μ ≤
      ∫⁻ z2 in ConeAsCompactUnion X C ×ˢ ClassesOfFinset X A, ThetaFinitenessIntegrand X P φ η' η t (z1, z2) ∂X.μ := fun z1 =>
    cmp X h5 hD (fun z2 => ThetaFinitenessIntegrand X P φ η' η t (z1, z2)) (hFm.comp measurable_prodMk_left) hE hEc
      (fun g z2 hz2 => Fz_inv2 h3 h5 hD hPol hφ hη g z1 z2 hz2)
      (fun z2 _ hne => by
        obtain ⟨hc1, hc2, hthv⟩ := Fz_ne hne
        have hη0 : η z2.1 z2.2.out ≠ 0 := fun h0 => hthv (by
          rw [h0]; exact thetaValue_zero_right X h3 hPol hφ _ _ hc1 hc2 _)
        exact to_E X hcpt z2 hc2 hη0)
  set Ψ : X.Z → ℝ≥0∞ := fun z1 => ∫⁻ z2 in ConeAsCompactUnion X C ×ˢ ClassesOfFinset X A, ThetaFinitenessIntegrand X P φ η' η t (z1, z2) ∂X.μ with hΨ
  have hΨm : Measurable Ψ := hFm.lintegral_prod_right'
  set Mset : Set X.Z := {z | 1 ≤ X.m z ∧ X.m z ≤ Real.exp 1} with hMdef
  have hMm : MeasurableSet Mset :=
    (measurableSet_le measurable_const (meas_m X)).inter (measurableSet_le (meas_m X) measurable_const)
  obtain ⟨d1, d2, hd1, hd⟩ := exists_dete_bounds_of_isCompact X hC'c hC'sub
  obtain ⟨a1, a2, ha1, ha⟩ := exists_adet_bounds₂ X A'
  have hda : 0 < d1 * a1 := mul_pos hd1 ha1
  have hdd : 0 < max (d2 * a2) (d1 * a1) := hda.trans_le (le_max_right _ _)
  set K1 : Set X.H := (fun p : ℝ × X.H => p.1 • p.2) ''
    (Set.Icc (min 1 (max (d2 * a2) (d1 * a1))⁻¹) (max 1 (Real.exp 1 / (d1 * a1))) ×ˢ C') with hyp195
  have hK1 : IsCompact K1 := (isCompact_Icc.prod hC'c).image continuous_smul
  have hsmin : 0 < min 1 (max (d2 * a2) (d1 * a1))⁻¹ := lt_min one_pos (inv_pos.2 hdd)
  have hK1c : K1 ⊆ X.cone := by
    rintro _ ⟨p, hp, rfl⟩
    exact smul_cone X (hsmin.trans_le hp.1.1) (hC'sub hp.2)
  have hmemProdInter : ∀ z ∈ ConeAsCompactUnion X C' ×ˢ ClassesOfFinset X A', z ∈ Mset → z ∈ (K1 ×ˢ ClassesOfFinset X A') ∩ Mset := by
    rintro ⟨x, q⟩ ⟨hx, hq⟩ hM
    refine ⟨⟨?_, hq⟩, hM⟩
    obtain ⟨s, hs, y0, hy0, rfl⟩ := Sc_mem X hx
    have hD1 : d1 * a1 ≤ X.detProduct₂ y0 * Setup.adet q.out :=
      mul_le_mul (hd y0 hy0).1 (ha q hq).1 ha1.le (hd1.le.trans (hd y0 hy0).1)
    have hD2 : X.detProduct₂ y0 * Setup.adet q.out ≤ max (d2 * a2) (d1 * a1) :=
      (mul_le_mul (hd y0 hy0).2 (ha q hq).2 (zero_lt_adelicDet _).le (hd1.le.trans ((hd y0 hy0).1.trans (hd y0 hy0).2))).trans
        (le_max_left _ _)
    have hmeq : X.m (s • y0, q) = s ^ (N * X.Φ.card) * (X.detProduct₂ y0 * Setup.adet q.out) := by
      simp only [Setup.m, coneDeterminant_smul_eq]; ring
    have hM' := hM
    simp only [hMdef, Set.mem_setOf_eq, hmeq] at hM'
    have hr := s_range (k_pos X) hs hda hD1 hD2 hM'.1 hM'.2
    exact ⟨(s, y0), ⟨hr, hy0⟩, rfl⟩
  have hE'm : MeasurableSet ((K1 ×ˢ ClassesOfFinset X A') ∩ Mset) :=
    (hK1.isClosed.measurableSet.prod MeasurableSpace.measurableSet_top).inter hMm
  have hE'c : ∀ z ∈ (K1 ×ˢ ClassesOfFinset X A') ∩ Mset, z.1 ∈ X.cone := fun z hz => hK1c hz.1.1
  have hout := cmp X h5 hD (Mset.indicator Ψ) (hΨm.indicator hMm) hE'm hE'c
    (fun h z1 hz1 => by
      have hmm := m_mv X h z1
      have hΨh : Ψ z1 = NormDetJacobianFactor h * Ψ (mv X h z1) := by
        simp only [hΨ]
        rw [← lintegral_const_mul' _ _ (jacobian_Jg_ne_top h)]
        exact lintegral_congr fun z2 => Fz_inv1 h3 h5 hD hPol hφ h' h z1 z2 hz1
      by_cases hM : z1 ∈ Mset
      · have hM' : mv X h z1 ∈ Mset := by simp only [hMdef, Set.mem_setOf_eq, hmm]; exact hM
        rw [Set.indicator_of_mem hM, Set.indicator_of_mem hM', hΨh]
      · have hM' : mv X h z1 ∉ Mset := by simp only [hMdef, Set.mem_setOf_eq, hmm]; exact hM
        rw [Set.indicator_of_notMem hM, Set.indicator_of_notMem hM', mul_zero])
    (fun z1 _ hne => by
      have hM : z1 ∈ Mset := by
        by_contra hM; exact hne (Set.indicator_of_notMem hM _)
      rw [Set.indicator_of_mem hM] at hne
      obtain ⟨z2, hz2⟩ : ∃ z2, ThetaFinitenessIntegrand X P φ η' η t (z1, z2) ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hne (by simp only [hΨ, hcon, lintegral_zero])
      obtain ⟨hc1, hc2, hthv⟩ := Fz_ne hz2
      have hη0 : η' z1.1 z1.2.out ≠ 0 := fun h0 => hthv (by
        rw [h0]; exact thetaValue_zero_left X h3 hPol hφ _ _ hc1 hc2 _)
      obtain ⟨h, hh⟩ := to_E X hcpt' z1 hc1 hη0
      refine ⟨h, hmemProdInter _ hh ?_⟩
      show 1 ≤ X.m (mv X h z1) ∧ X.m (mv X h z1) ≤ Real.exp 1
      rw [m_mv]; exact hM)
  obtain ⟨c, hc⟩ := F_bound X h1 h2 h3 hPol hφ h' hη t hK1 hK1c A' hCc hCsub A
  have hRr : (Module.finrank ℝ X.H : ℝ) < (Module.finrank ℝ X.H : ℝ) + 1 := by linarith
  have hI0 := fin_E X C A hRr c
  have hμ : X.μ ((K1 ×ˢ ClassesOfFinset X A') ∩ Mset) < ∞ := (measure_mono Set.inter_subset_left).trans_lt (fin_K X hK1 A')
  have hslab : X.slab D = Mset ∩ D := by
    ext z; simp only [Setup.slab, hMdef, Set.mem_setOf_eq, Set.mem_inter_iff]; tauto
  calc ∫⁻ z1 in X.slab D, ∫⁻ z2 in D, ThetaFinitenessIntegrand X P φ η' η t (z1, z2) ∂X.μ ∂X.μ ≤ ∫⁻ z1 in X.slab D, Ψ z1 ∂X.μ :=
        lintegral_mono fun z1 => hin z1
    _ = ∫⁻ z1 in D, Mset.indicator Ψ z1 ∂X.μ := by
        rw [lintegral_indicator hMm, Measure.restrict_restrict hMm, hslab]
    _ ≤ ∫⁻ z1 in (K1 ×ˢ ClassesOfFinset X A') ∩ Mset, Mset.indicator Ψ z1 ∂X.μ := hout
    _ = ∫⁻ z1 in (K1 ×ˢ ClassesOfFinset X A') ∩ Mset, Ψ z1 ∂X.μ :=
        setLIntegral_congr_fun hE'm fun z hz => Set.indicator_of_mem hz.2 _
    _ ≤ ∫⁻ z1 in (K1 ×ˢ ClassesOfFinset X A') ∩ Mset, ∫⁻ z2 in ConeAsCompactUnion X C ×ˢ ClassesOfFinset X A,
          ENNReal.ofReal (c * (1 + ‖z2.1‖) ^ (-((Module.finrank ℝ X.H : ℝ) + 1))) ∂X.μ ∂X.μ :=
        setLIntegral_mono measurable_const fun z1 hz1 =>
          setLIntegral_mono (ENNReal.measurable_ofReal.comp (measurable_const.mul
            ((measurable_const.add measurable_fst.norm).pow_const _))) fun z2 hz2 =>
            hc z1 hz1.1 hz1.2.1 hz1.2.2 z2 hz2
    _ < ∞ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top hI0 hμ

theorem s1M_holds' : S1M := s1M_of_thMeas_of_thFin thMeas thFin

end ArtinGaloisProofs.ThetaIntegralHolomorphy
