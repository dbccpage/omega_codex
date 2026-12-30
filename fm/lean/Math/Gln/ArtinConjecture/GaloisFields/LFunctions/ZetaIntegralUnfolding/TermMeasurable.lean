import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralUnfolding.TermwiseUnfolding
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter Topology
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralUnfolding
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def KerCont : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (l : GL (Fin N) K)
  (A : X.H → X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (B : X.H → X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)),
  ContinuousOn A X.cone → ContinuousOn B X.cone →
  ContinuousOn (fun p : X.H × X.H => X.ker p.1 p.2 l (A p.1) (B p.2)) (X.cone ×ˢ X.cone)

def Ccc (X : Setup K N) : Set (X.Z × X.Z) := {w | w.1.1 ∈ X.cone ∧ w.2.1 ∈ X.cone}

lemma measurable_indicator_of_continuousOn₂ (X : Setup K N) (hc : Countable (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) (G : X.Z × X.Z → ℂ)
    (hG : ∀ q q' : FiniteAdelicGeneralLinear₂ K N ⧸ X.U, ContinuousOn (fun p : X.H × X.H => G ((p.1, q), (p.2, q'))) (X.cone ×ˢ X.cone)) :
    Measurable ((Ccc X).indicator G) := by
  have := measurableSingletonClass_levelQuotient X
  let H : (X.H × X.H) × ((FiniteAdelicGeneralLinear₂ K N ⧸ X.U) × (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) → ℂ := fun r =>
    (X.cone ×ˢ X.cone).indicator (fun p : X.H × X.H => G ((p.1, r.2.1), (p.2, r.2.2))) r.1
  have hH : Measurable H := by
    refine measurable_from_prod_countable_left fun qq => ?_
    have hm : MeasurableSet (X.cone ×ˢ X.cone) := (coneMeas_proof X).prod (coneMeas_proof X)
    have := (hG qq.1 qq.2).measurable_piecewise (continuousOn_const (c := (0 : ℂ))) hm
    convert this using 1
    funext p
    simp only [H, Set.indicator, Set.piecewise]
  have hp : Measurable (fun w : X.Z × X.Z => ((w.1.1, w.2.1), (w.1.2, w.2.2))) := by fun_prop
  have : (Ccc X).indicator G = H ∘ (fun w : X.Z × X.Z => ((w.1.1, w.2.1), (w.1.2, w.2.2))) := by
    funext w
    by_cases h : w ∈ Ccc X
    · rw [Set.indicator_of_mem h]
      show G w = (X.cone ×ˢ X.cone).indicator (fun p : X.H × X.H => G ((p.1, w.1.2), (p.2, w.2.2))) (w.1.1, w.2.1)
      rw [Set.indicator_of_mem (show (w.1.1, w.2.1) ∈ X.cone ×ˢ X.cone from h)]
    · rw [Set.indicator_of_notMem h]
      show (0 : ℂ) = (X.cone ×ˢ X.cone).indicator (fun p : X.H × X.H => G ((p.1, w.1.2), (p.2, w.2.2))) (w.1.1, w.2.1)
      rw [Set.indicator_of_notMem (show (w.1.1, w.2.1) ∉ X.cone ×ˢ X.cone from h)]
  rw [this]
  exact hH.comp hp

lemma meas_tsum {α : Type} [MeasurableSpace α] {ι : Type} [Countable ι] (g : ι → α → ℂ) (hg : ∀ i, Measurable (g i)) :
    Measurable (fun w => ∑' i, g i w) := by
  set S : Set α := {w | (∑' i, (‖g i w‖₊ : ENNReal)) ≠ ⊤} with hSdef
  have hS : MeasurableSet S := by
    have hm : Measurable (fun w => ∑' i, (‖g i w‖₊ : ENNReal)) :=
      Measurable.ennreal_tsum fun i => (hg i).nnnorm.coe_nnreal_ennreal
    exact (hm (measurableSet_singleton ⊤)).compl
  have hsum : ∀ w ∈ S, Summable (fun i => g i w) := by
    intro w hw
    have h1 : Summable (fun i => ‖g i w‖₊) := ENNReal.tsum_coe_ne_top_iff_summable.mp hw
    exact summable_norm_iff.mp (NNReal.summable_coe.mpr h1)
  set g' : ι → α → ℂ := fun i => S.indicator (g i) with hg'
  have hg'm : ∀ i, Measurable (g' i) := fun i => (hg i).indicator hS
  have hsum' : ∀ w, Summable (fun i => g' i w) := by
    intro w
    by_cases hw : w ∈ S
    · simpa [hg', Set.indicator_of_mem hw] using hsum w hw
    · simp only [hg', Set.indicator_of_notMem hw]; exact summable_zero
  have heq : (fun w => ∑' i, g i w) = fun w => ∑' i, g' i w := by
    funext w
    by_cases hw : w ∈ S
    · simp only [hg', Set.indicator_of_mem hw]
    · simp only [hg', Set.indicator_of_notMem hw, tsum_zero]
      refine tsum_eq_zero_of_not_summable fun h => hw ?_
      have h2 : Summable (fun i => ‖g i w‖) := summable_norm_iff.mpr h
      have h3 : Summable (fun i => ‖g i w‖₊) := NNReal.summable_coe.mp h2
      exact ENNReal.tsum_coe_ne_top_iff_summable.mpr h3
  rw [heq]
  refine measurable_of_tendsto_metrizable' (SummationFilter.unconditional ι).filter
    (f := fun F : Finset ι => fun w => ∑ i ∈ F, g' i w) (fun F => Finset.measurable_sum _ fun i _ => hg'm i) ?_
  exact tendsto_pi_nhds.mpr fun w => (hsum' w).hasSum

lemma ratio_cont (X : Setup K N) (s : ℂ) (q q' : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    ContinuousOn (fun p : X.H × X.H => ((X.m (p.2, q') / X.m (p.1, q) : ℝ) : ℂ) ^ s) (X.cone ×ˢ X.cone) := by
  have hd := continuous_setup_dete X
  have h1 : ContinuousOn (fun p : X.H × X.H => X.m (p.2, q') / X.m (p.1, q)) (X.cone ×ˢ X.cone) := by
    show ContinuousOn (fun p : X.H × X.H => (X.detProduct₂ p.2 * Setup.adet q'.out) / (X.detProduct₂ p.1 * Setup.adet q.out)) _
    refine ContinuousOn.div ?_ ?_ ?_
    · exact Continuous.continuousOn (by fun_prop)
    · exact Continuous.continuousOn (by fun_prop)
    · intro p hp
      exact (mul_pos (zero_lt_coneDeterminant X _ hp.1) (adelicDet_positive _)).ne'
  refine (Complex.continuous_ofReal.comp_continuousOn h1).cpow_const fun p hp => ?_
  refine Complex.ofReal_mem_slitPlane.mpr ?_
  unfold Setup.m
  exact div_pos (mul_pos (zero_lt_coneDeterminant X _ hp.2) (adelicDet_positive _)) (mul_pos (zero_lt_coneDeterminant X _ hp.1) (adelicDet_positive _))

theorem zetaTermsMeasurable_of_kerCont (hC : Cnt) (hK : KerCont) : ZetaTermsMeasurable := by
  intro K _ _ N X D η' η hFD hη' hη φ hφ s
  have hc := hC K N X
  have := measurableSingletonClass_levelQuotient X
  have hsub : X.slab D ×ˢ D ⊆ Ccc X := fun w hw => ⟨hFD.2.1 _ hw.1.1, hFD.2.1 _ hw.2⟩
  have hmSD : MeasurableSet (X.slab D ×ˢ D) := (measurableSet_slab₅ X hc D hFD.1).prod hFD.1
  have hcont : ∀ l q q', ContinuousOn (fun p : X.H × X.H => term X φ η' η s l ((p.1, q), (p.2, q')))
      (X.cone ×ˢ X.cone) := by
    intro l q q'
    have hk := hK K N X l (fun x => η' x q.out) (fun x => η x q'.out) (hη'.smooth q.out).continuousOn
      (hη.smooth q'.out).continuousOn
    show ContinuousOn (fun p : X.H × X.H => ((X.m (p.2, q') / X.m (p.1, q) : ℝ) : ℂ) ^ s *
      (φ (q.out⁻¹ * iK K N l * q'.out).val * X.ker p.1 p.2 l (η' p.1 q.out) (η p.2 q'.out))) _
    exact (ratio_cont X s q q').mul (continuousOn_const.mul hk)
  refine ⟨?_, ?_, ?_⟩
  · have hm : Measurable (fun w => ∑' l, (Ccc X).indicator (term X φ η' η s l) w) :=
      meas_tsum _ fun l => measurable_indicator_of_continuousOn₂ X hc _ (hcont l)
    refine hm.aestronglyMeasurable.congr ?_
    refine (ae_restrict_iff' hmSD).2 (Eventually.of_forall fun w hw => ?_)
    rw [termIntegrand_eq]
    exact tsum_congr fun l => Set.indicator_of_mem (hsub hw) _
  · have hm : Measurable (fun w => ∑' l, ‖(Ccc X).indicator (term X φ η' η s l) w‖ₑ) :=
      Measurable.ennreal_tsum fun l => (measurable_indicator_of_continuousOn₂ X hc _ (hcont l)).enorm
    refine hm.aemeasurable.congr ?_
    refine (ae_restrict_iff' hmSD).2 (Eventually.of_forall fun w hw => ?_)
    exact tsum_congr fun l => by rw [Set.indicator_of_mem (hsub hw)]
  · intro z
    refine Measurable.enorm ?_
    by_cases hz : z ∈ X.slab D
    · have hz1 : z.1 ∈ X.cone := hFD.2.1 z hz.1
      refine measurable_from_prod_countable_left fun q => ?_
      have hF : (fun x : X.H => f X D φ η' η s (z, (x, q))) =
          X.cone.piecewise (fun x => ((X.detProduct₂ x * Setup.adet q.out / X.m z : ℝ) : ℂ) ^ s *
            φ (z.2.out⁻¹ * q.out).val * X.ker z.1 x 1 (η' z.1 z.2.out) (η x q.out)) (fun _ => 0) := by
        funext x
        rw [f_eq_Fz X D φ η' η s z hz]
        unfold UnfoldedIntegrandAt
        by_cases hx : x ∈ X.cone
        · rw [if_pos hx, Set.piecewise_eq_of_mem _ _ _ hx]
        · rw [if_neg hx, Set.piecewise_eq_of_notMem _ _ _ hx]
      rw [hF]
      refine ContinuousOn.measurable_piecewise ?_ continuousOn_const (coneMeas_proof X)
      have hk := (hK K N X 1 (fun _ => η' z.1 z.2.out) (fun x => η x q.out) continuousOn_const
        (hη.smooth q.out).continuousOn).comp (continuousOn_const.prodMk continuousOn_id)
        (fun x hx => (⟨hz1, hx⟩ : (z.1, x) ∈ X.cone ×ˢ X.cone))
      have hr := (ratio_cont X s z.2 q).comp (continuousOn_const.prodMk continuousOn_id)
        (fun x hx => (⟨hz1, hx⟩ : (z.1, x) ∈ X.cone ×ˢ X.cone))
      refine ((hr.congr fun x hx => ?_).mul continuousOn_const).mul hk
      simp only [Function.comp, Setup.m]
      rfl
    · have h0 : (fun z'' => f X D φ η' η s (z, z'')) = fun _ => 0 := by
        funext z''
        exact Set.indicator_of_notMem (fun h => hz h.1) _
      rw [h0]
      exact measurable_const

theorem unfoldingIntegralSplit_of' (hK : KerCont) : UnfoldingIntegralSplit := fun hC hD hM hA hQ hQL =>
  unfI_of_adelicDetProperties_of_quo hC hD hM hA hQ hQL (zetaTermsMeasurable_of_kerCont hC hK)
end ArtinGaloisProofs.ThetaIntegralUnfolding
