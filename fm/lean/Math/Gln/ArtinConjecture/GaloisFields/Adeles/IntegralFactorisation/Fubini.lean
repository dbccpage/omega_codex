import Gln.ArtinConjecture.GaloisFields.Adeles.IntegralFactorisation.ArchimedeanFactor
import Gln.ArtinConjecture.GaloisFields.Adeles.IntegralFactorisation.HaarMeasure
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GlobalIntegralFactorisation
open ArtinGalois.AutomorphicHeckeAnalysis.AntiInvariantHaarMeasure
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {k : Fld} [NumberField k] [IsCMField k]

theorem re0 (g : GlobalChoices k) (hinf : ∀ y : InfiniteAdeleRing k, g.c (y, 0) = (fun w =>
    (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm ((starRingEnd ℂ)
      (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w) (y w))), 0))
    (h0 : ∀ x : RamanujanSelberg.Ad k, x.1 = 0 → (g.c x).1 = 0) {y : RamanujanSelberg.Ad k} (hy : y ∈ AntiInvariantAdeles g.c) (w : InfinitePlace k) :
    (eW w (y.1 w)).re = 0 := by
  have hneg := am_neg g hy
  have hsplit : y = mkA y.1 0 + mkA 0 y.2 :=
    Prod.ext (add_zero y.1).symm (zero_add y.2).symm
  have hz : (g.c (mkA 0 y.2)).1 = 0 := h0 _ rfl
  have h1 : (g.c y).1 = (g.c (mkA y.1 0)).1 := by
    conv_lhs => rw [hsplit]
    rw [map_add]
    show (g.c (mkA y.1 0)).1 + (g.c (mkA 0 y.2)).1 = _
    rw [hz, add_zero]
  have hc' : g.c (mkA y.1 0) = mkA (fun w => (eW w).symm ((starRingEnd ℂ) (eW w (y.1 w)))) 0 := hinf y.1
  rw [hneg, hc'] at h1
  have h2 : -(y.1 w) = (eW w).symm ((starRingEnd ℂ) (eW w (y.1 w))) := congrFun h1 w
  have h3 : eW w (-(y.1 w)) = (starRingEnd ℂ) (eW w (y.1 w)) := by
    rw [h2, RingEquiv.apply_symm_apply]
  rw [map_neg] at h3
  have h4 := congrArg Complex.re h3
  rw [Complex.neg_re, Complex.conj_re] at h4
  linarith

theorem inf_eq (g : GlobalChoices k) (hinf : ∀ y : InfiniteAdeleRing k, g.c (y, 0) = (fun w =>
    (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm ((starRingEnd ℂ)
      (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w) (y w))), 0))
    (h0 : ∀ x : RamanujanSelberg.Ad k, x.1 = 0 → (g.c x).1 = 0) {y : RamanujanSelberg.Ad k} (hy : y ∈ AntiInvariantAdeles g.c) :
    mkA y.1 0 = ArtinGalois.AutomorphicHeckeAnalysis.Fg.iInf (fun w => (eW w (y.1 w)).im) := by
  refine Prod.ext (funext fun w => ?_) rfl
  show y.1 w = (eW w).symm (Complex.I * ((eW w (y.1 w)).im : ℂ))
  rw [RingEquiv.eq_symm_apply]
  conv_lhs => rw [← Complex.re_add_im (eW w (y.1 w)), re0 g hinf h0 hy w]
  simp [mul_comm]

theorem isClosed_antiInvariantFiniteAdeles (g : GlobalChoices k) : IsClosed (AntiInvariantFiniteAdeles g : Set (FiniteAdeleRing (𝓞 k) k)) := by
  have hc : Continuous fun z : FiniteAdeleRing (𝓞 k) k => mkA 0 z :=
    (continuous_const.prodMk continuous_id : Continuous fun z : FiniteAdeleRing (𝓞 k) k =>
      ((0 : InfiniteAdeleRing k), z))
  exact isClosed_eq (g.hc.1.comp hc) (continuous_neg.comp hc)

theorem val_emb (g : GlobalChoices k) (ι : Type) [Fintype ι] :
    MeasurableEmbedding (fun (z : ι → AntiInvariantFiniteAdeles g) a => ((z a : AntiInvariantFiniteAdeles g) : FiniteAdeleRing (𝓞 k) k)) :=
  (Topology.IsClosedEmbedding.piMap fun _ => (isClosed_antiInvariantFiniteAdeles g).isClosedEmbedding_subtypeVal).measurableEmbedding

theorem integralAt_splitPlaceEmbedding_iff {g : GlobalChoices k} (hcl : HasLocalConjugation g) (ι : Type) (v : (places k).V) (h : (places k).split v)
    (y : ι → (g.Qs v h).x.K) (a : ι) : ArtinGalois.AutomorphicHeckeAnalysis.Fg.IsIntegralAbovePlace v (splitPlaceEmbedding g ι v h y a) ↔ ‖y a‖ ≤ 1 := by
  have key : ∀ (x : FiniteAdeleRing (𝓞 k) k) (p q : RamanujanSelberg.Pl k), p = q → ‖x p‖ = ‖x q‖ := by
    rintro x p q rfl; rfl
  have h1 : ‖(splitPlaceEmbedding g ι v h y a).2 v.1‖ = ‖y a‖ := by
    rw [← key _ _ _ (g.hs v h).1, splitPlaceEmbedding_snd_apply_self hcl ι v h y a]
  have h2 : ‖(splitPlaceEmbedding g ι v h y a).2 (conjOf v.1)‖ = ‖(splitPlaceEmbedding g ι v h y a).2 v.1‖ :=
    (norm_component_eq_conjOf_of_antiInvariant hcl (splitPlaceEmbedding_snd_mem_antiInvariant hcl ι v h y a) v.1).symm
  show ‖(splitPlaceEmbedding g ι v h y a).2 v.1‖ ≤ 1 ∧ ‖(splitPlaceEmbedding g ι v h y a).2 (conjOf v.1)‖ ≤ 1 ↔ _
  rw [h2, h1, and_self]

theorem integralAt_inertPlaceEmbedding_iff (g : GlobalChoices k) (ι : Type) (v : (places k).V) (h : ¬ (places k).split v)
    (b : ι → (g.Qi v h).y.K) (a : ι) :
    ArtinGalois.AutomorphicHeckeAnalysis.Fg.IsIntegralAbovePlace v (inertPlaceEmbedding g ι v h b a) ↔ ‖(g.Qi v h).δv * (g.Qi v h).e.f (b a)‖ ≤ 1 := by
  have key : ∀ (x : FiniteAdeleRing (𝓞 k) k) (p q : RamanujanSelberg.Pl k), p = q → ‖x p‖ = ‖x q‖ := by
    rintro x p q rfl; rfl
  have h1 : ‖(inertPlaceEmbedding g ι v h b a).2 v.1‖ = ‖(g.Qi v h).δv * (g.Qi v h).e.f (b a)‖ := by
    rw [← key _ _ _ (g.hi v h).1, inertPlaceEmbedding_snd_apply_self g ι v h b a]
  show ‖(inertPlaceEmbedding g ι v h b a).2 v.1‖ ≤ 1 ∧ ‖(inertPlaceEmbedding g ι v h b a).2 (conjOf v.1)‖ ≤ 1 ↔ _
  rw [not_split h, h1, and_self]

def cV (g : GlobalChoices k) (ι : Type) [Fintype ι] (v : (places k).V) : ℂ :=
  if h : (places k).split v then
    (((Measure.pi fun _ : ι => (g.Qs v h).D.dx) {y | ∀ a, ‖y a‖ ≤ 1}).toReal : ℂ)⁻¹
  else (((Measure.pi fun _ : ι => (g.Qi v h).Dy.dx) {b | ∀ a, ‖(g.Qi v h).δv * (g.Qi v h).e.f (b a)‖ ≤ 1}).toReal : ℂ)⁻¹

theorem cV_ne_zero (g : GlobalChoices k) (ι : Type) [Fintype ι] (v : (places k).V) : cV g ι v ≠ 0 := by
  unfold cV
  split_ifs with h
  · have := (g.Qs v h).D.haar
    obtain ⟨h0, h1⟩ := ball_pi ι (g.Qs v h).w (g.Qs v h).D.dx
    exact inv_ne_zero (by exact_mod_cast (ENNReal.toReal_pos h0 h1).ne')
  · have := (g.Qi v h).Dy.haar
    obtain ⟨h0, h1⟩ := pi_measure_scaledUnitBall_ne_zero_ne_top ι (g.Qi v h) (g.Qi v h).Dy.dx
    exact inv_ne_zero (by exact_mod_cast (ENNReal.toReal_pos h0 h1).ne')

theorem measurableSet_pi_unitBall_adicCompletion {K : Type} [Field K] [NumberField K] (ι : Type) [Fintype ι] (w : RamanujanSelberg.Pl K) :
    MeasurableSet {y : ι → w.adicCompletion K | ∀ a, ‖y a‖ ≤ 1} := by
  have e : {y : ι → w.adicCompletion K | ∀ a, ‖y a‖ ≤ 1} = Set.univ.pi fun _ => {x | ‖x‖ ≤ 1} := by ext y; simp
  rw [e]
  exact MeasurableSet.univ_pi fun _ => (isClosed_le continuous_norm continuous_const).measurableSet

theorem measurableSet_pi_scaledUnitBall {F' k' : Type} [Field F'] [NumberField F'] [Field k'] [NumberField k'] [Algebra F' k'] {G : Glob F' k'}
    (ι : Type) [Fintype ι] (Q : QL G) : MeasurableSet {b : ι → Q.y.K | ∀ a, ‖Q.δv * Q.e.f (b a)‖ ≤ 1} := by
  have e : {b : ι → Q.y.K | ∀ a, ‖Q.δv * Q.e.f (b a)‖ ≤ 1} = Set.univ.pi fun _ => {b | ‖Q.δv * Q.e.f b‖ ≤ 1} := by
    ext y; simp
  rw [e]
  exact MeasurableSet.univ_pi fun _ =>
    (isClosed_le (continuous_norm.comp (continuous_const.mul Q.e.cont)) continuous_const).measurableSet

theorem normalised_localIntegral_indicator_integral_eq_one {g : GlobalChoices k} (hcl : HasLocalConjugation g) (ι : Type) [Fintype ι] (v : (places k).V) :
    cV g ι v * ArtinGalois.AutomorphicHeckeAnalysis.Fg.LocalComponentIntegral g ι v (fun x => if ∀ a, ArtinGalois.AutomorphicHeckeAnalysis.Fg.IsIntegralAbovePlace v (x a) then 1 else 0) = 1 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Fg.LocalComponentIntegral cV
  split_ifs with h
  · have := (g.Qs v h).D.haar
    obtain ⟨h0, h1⟩ := ball_pi ι (g.Qs v h).w (g.Qs v h).D.dx
    have e : (fun y : ι → (g.Qs v h).x.K => (fun x : ι → RamanujanSelberg.Ad k => if ∀ a, ArtinGalois.AutomorphicHeckeAnalysis.Fg.IsIntegralAbovePlace v (x a) then (1 : ℂ) else 0)
        (fun a => ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (g.Qs v h).w (y a) - g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (g.Qs v h).w (y a)))) =
        Set.indicator {y | ∀ a, ‖y a‖ ≤ 1} (fun _ => 1) := by
      funext y
      simp only [Set.indicator_apply, Set.mem_setOf_eq]
      exact if_congr (forall_congr' fun a => integralAt_splitPlaceEmbedding_iff hcl ι v h y a) rfl rfl
    rw [e, integral_indicator_const _ (measurableSet_pi_unitBall_adicCompletion ι (g.Qs v h).w), Measure.real, Complex.real_smul, mul_one]
    exact inv_mul_cancel₀ (by exact_mod_cast (ENNReal.toReal_pos h0 h1).ne')
  · have := (g.Qi v h).Dy.haar
    obtain ⟨h0, h1⟩ := pi_measure_scaledUnitBall_ne_zero_ne_top ι (g.Qi v h) (g.Qi v h).Dy.dx
    have e : (fun b : ι → (g.Qi v h).y.K => (fun x : ι → RamanujanSelberg.Ad k => if ∀ a, ArtinGalois.AutomorphicHeckeAnalysis.Fg.IsIntegralAbovePlace v (x a) then (1 : ℂ) else 0)
        (fun a => ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (g.Qi v h).w ((g.Qi v h).δv * (g.Qi v h).e.f (b a)))) =
        Set.indicator {b | ∀ a, ‖(g.Qi v h).δv * (g.Qi v h).e.f (b a)‖ ≤ 1} (fun _ => 1) := by
      funext b
      simp only [Set.indicator_apply, Set.mem_setOf_eq]
      exact if_congr (forall_congr' fun a => integralAt_inertPlaceEmbedding_iff g ι v h b a) rfl rfl
    rw [e, integral_indicator_const _ (measurableSet_pi_scaledUnitBall ι (g.Qi v h)), Measure.real, Complex.real_smul, mul_one]
    exact inv_mul_cancel₀ (by exact_mod_cast (ENNReal.toReal_pos h0 h1).ne')

theorem antiInvariantAdelicFubini_of_local (hI : AmInfFin) (hB : IntegralPointsCompactNhds) (hL : ArtinGalois.AutomorphicHeckeAnalysis.Fg.ConjLoc) : ArtinGalois.AutomorphicHeckeAnalysis.Fg.AntiInvariantAdelicFubini := by
  intro hC k _ _ g ι _
  have hcl := cl_of hL g
  obtain ⟨hinf, hfin0, -, -, -⟩ := hL hC k g
  obtain ⟨hcpt, hint⟩ := hB hL k g ι
  let K₀ : TopologicalSpace.PositiveCompacts (ι → AntiInvariantFiniteAdeles g) := ⟨⟨everywhereIntegralPoints g ι, hcpt⟩, hint⟩
  let ν : Measure (ι → AntiInvariantFiniteAdeles g) := Measure.addHaarMeasure K₀
  have hνH : ν.IsAddHaarMeasure := inferInstance
  have hνb : ν (everywhereIntegralPoints g ι) = 1 := Measure.addHaarMeasure_self
  obtain ⟨κ, hκ0, hκT, hemb, hmap⟩ := hI hL k g ι ν hνH
  refine ⟨(κ.toReal : ℂ), cV g ι, ∅, ?_, cV_ne_zero g ι, fun v _ => normalised_localIntegral_indicator_integral_eq_one hcl ι v, ?_⟩
  · exact_mod_cast (ENNReal.toReal_pos hκ0 hκT).ne'
  intro T f fI fv _ hms hmi hf
  have hsfS : ∀ v : SplitPlacesIn T, SigmaFinite (nuS g ι v.1.1 v.2) := fun v => by
    have := splitLocalMeasure_isAddHaarMeasure ι v.1.1 v.2 (g := g); infer_instance
  have hsfI : ∀ v : InertPlacesIn T, SigmaFinite (nuI g ι v.1.1 v.2) := fun v => by
    have := inertLocalMeasure_isAddHaarMeasure ι v.1.1 v.2 (g := g); infer_instance
  have hσν : SigmaFinite (ν.map fun (z : ι → AntiInvariantFiniteAdeles g) a => ((z a : AntiInvariantFiniteAdeles g) : FiniteAdeleRing (𝓞 k) k)) :=
    (val_emb g ι).sigmaFinite_map
  let G : (ι → FiniteAdeleRing (𝓞 k) k) → ℂ := fun z => if ∀ v, v ∉ T → ∀ a, ArtinGalois.AutomorphicHeckeAnalysis.Fg.IsIntegralAbovePlace v (mkA 0 (z a)) then
    ∏ v ∈ T, fv v (fun a => ArtinGalois.AutomorphicHeckeAnalysis.Fg.componentAbovePlace v (mkA 0 (z a))) else 0
  let FI : (ι → InfinitePlace k → ℝ) → ℂ := fun r => fI (fun a => ArtinGalois.AutomorphicHeckeAnalysis.Fg.iInf (r a))
  have hfF : ∀ b, f b = FI (amCo g ι b).1 * G (amCo g ι b).2 := by
    intro b
    rw [hf b]
    by_cases hb : ∀ v, v ∉ T → ∀ a, ArtinGalois.AutomorphicHeckeAnalysis.Fg.IsIntegralAbovePlace v (b a).1
    · have hb' : ∀ v, v ∉ T → ∀ a, ArtinGalois.AutomorphicHeckeAnalysis.Fg.IsIntegralAbovePlace v (mkA 0 ((amCo g ι b).2 a)) := hb
      rw [if_pos hb]
      simp only [G, FI, if_pos hb']
      congr 1
      congr 1
      funext a
      exact inf_eq g hinf hfin0 (b a).2
    · have hb' : ¬ ∀ v, v ∉ T → ∀ a, ArtinGalois.AutomorphicHeckeAnalysis.Fg.IsIntegralAbovePlace v (mkA 0 ((amCo g ι b).2 a)) := hb
      rw [if_neg hb]
      simp only [G, if_neg hb', mul_zero]
  let Hf : LocalCoordinateSpace₂ g ι T → ℂ := fun y => (∏ v : SplitPlacesIn T, fv v.1.1 (splitPlaceEmbedding g ι v.1.1 v.2 (y.1 v))) *
    ∏ v : InertPlacesIn T, fv v.1.1 (inertPlaceEmbedding g ι v.1.1 v.2 (y.2 v))
  have hHm : Measurable Hf := by
    refine Measurable.mul (Finset.measurable_prod _ fun v _ => ?_) (Finset.measurable_prod _ fun v _ => ?_)
    · exact (hms v.1.1 v.1.2 v.2).comp ((measurable_pi_apply v).comp measurable_fst)
    · exact (hmi v.1.1 v.1.2 v.2).comp ((measurable_pi_apply v).comp measurable_snd)
  have hGz : ∀ z : ι → AntiInvariantFiniteAdeles g, G (fun a => (z a).1) = (IntegralOffPoints g ι T).indicator (fun z => Hf (antiInvariantLocalProjection g ι T z)) z := by
    intro z
    simp only [G, Set.indicator_apply]
    by_cases hz : z ∈ IntegralOffPoints g ι T
    · have hz' : ∀ v, v ∉ T → ∀ a, ArtinGalois.AutomorphicHeckeAnalysis.Fg.IsIntegralAbovePlace v (mkA 0 (z a).1) := hz
      rw [if_pos hz', if_pos hz, ← Finset.prod_coe_sort T,
        ← Fintype.prod_subtype_mul_prod_subtype (fun v : T => (places k).split v.1)]
      congr 1
      · refine Finset.prod_congr rfl fun v _ => ?_
        congr 1
        funext a
        exact local_part_reconstruct_split hcl (z a).2 v.1.1 v.2
      · refine Finset.prod_congr rfl fun v _ => ?_
        congr 1
        funext a
        exact local_part_reconstruct_inert hcl (z a).2 v.1.1 v.2
    · have hz' : ¬ ∀ v, v ∉ T → ∀ a, ArtinGalois.AutomorphicHeckeAnalysis.Fg.IsIntegralAbovePlace v (mkA 0 (z a).1) := hz
      rw [if_neg hz', if_neg hz]
  have hG : ∫ z, G z ∂(ν.map fun (z : ι → AntiInvariantFiniteAdeles g) a => ((z a : AntiInvariantFiniteAdeles g) : FiniteAdeleRing (𝓞 k) k)) =
      ∏ v ∈ T, cV g ι v * ArtinGalois.AutomorphicHeckeAnalysis.Fg.LocalComponentIntegral g ι v (fv v) := by
    rw [(val_emb g ι).integral_map, integral_congr_ae (Filter.Eventually.of_forall hGz),
      integral_indicator (isOpen_integralOutside₂ ι T).measurableSet,
      ← integral_map (continuous_localCoordinates ι T).measurable.aemeasurable hHm.aestronglyMeasurable,
      amHaarT_main ι T hcl ν hνH hνb]
    refine (integral_prod_mul (μ := Measure.pi fun v : SplitPlacesIn T => nuS g ι v.1.1 v.2)
      (ν := Measure.pi fun v : InertPlacesIn T => nuI g ι v.1.1 v.2)
      (fun ys : ∀ v : SplitPlacesIn T, ι → (g.Qs v.1.1 v.2).x.K => ∏ v : SplitPlacesIn T, fv v.1.1 (splitPlaceEmbedding g ι v.1.1 v.2 (ys v)))
      (fun yi : ∀ v : InertPlacesIn T, ι → (g.Qi v.1.1 v.2).y.K => ∏ v : InertPlacesIn T, fv v.1.1 (inertPlaceEmbedding g ι v.1.1 v.2 (yi v)))).trans ?_
    rw [integral_fintype_prod_eq_prod (fun (v : SplitPlacesIn T) y => fv v.1.1 (splitPlaceEmbedding g ι v.1.1 v.2 y)),
      integral_fintype_prod_eq_prod (fun (v : InertPlacesIn T) y => fv v.1.1 (inertPlaceEmbedding g ι v.1.1 v.2 y)),
      ← Finset.prod_coe_sort T, ← Fintype.prod_subtype_mul_prod_subtype (fun v : T => (places k).split v.1)]
    congr 1
    · refine Finset.prod_congr rfl fun v _ => ?_
      unfold nuS cV ArtinGalois.AutomorphicHeckeAnalysis.Fg.LocalComponentIntegral
      rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, NNReal.coe_inv, Complex.ofReal_inv,
        dif_pos v.2, dif_pos v.2]
      rfl
    · refine Finset.prod_congr rfl fun v _ => ?_
      unfold nuI cV ArtinGalois.AutomorphicHeckeAnalysis.Fg.LocalComponentIntegral
      rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, NNReal.coe_inv, Complex.ofReal_inv,
        dif_neg v.2, dif_neg v.2]
      rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall hfF), ← hemb.integral_map (fun p => FI p.1 * G p.2), hmap,
    integral_smul_measure, integral_prod_mul, hG, Complex.real_smul]
  ring

end ArtinGaloisProofs.GlobalIntegralFactorisation
