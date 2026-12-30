import Gln.ArtinConjecture.GaloisFields.Adeles.IntegralFactorisation.AdelicLift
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

instance localField_borelSpace (x : LocalCorrespondence.LF) : BorelSpace x.K := ⟨rfl⟩
theorem fsc : SecondCountableTopology (FiniteAdeleRing (𝓞 k) k) := inferInstance
instance secondCountable_factor_space (g : GlobalChoices k) : SecondCountableTopology (AntiInvariantFiniteAdeles g) := @TopologicalSpace.Subtype.secondCountableTopology _ _ _ fsc

variable {g : GlobalChoices k} (ι : Type) [Fintype ι] (T : Finset (places k).V)

instance product_space_borelSpace : BorelSpace (LocalCoordinateSpace₂ g ι T) := Prod.borelSpace

theorem val_cont (a : ι) : Continuous fun z : ι → AntiInvariantFiniteAdeles g => ((z a : AntiInvariantFiniteAdeles g) : FiniteAdeleRing (𝓞 k) k) :=
  continuous_subtype_val.comp (continuous_apply a)

theorem ev_cont (a : ι) (p : RamanujanSelberg.Pl k) : Continuous fun z : ι → AntiInvariantFiniteAdeles g => ((z a : AntiInvariantFiniteAdeles g) : FiniteAdeleRing (𝓞 k) k) p :=
  (RestrictedProduct.continuous_eval p).comp (val_cont ι a)

theorem continuous_localCoordinates : Continuous (antiInvariantLocalProjection g ι T) := by
  refine Continuous.prodMk (continuous_pi fun v => continuous_pi fun a => ?_) (continuous_pi fun v => continuous_pi fun a => ?_)
  · exact ev_cont ι a _
  · exact (rho_cont _).comp (ev_cont ι a _)

theorem localCoordinates_add (z z' : ι → AntiInvariantFiniteAdeles g) : antiInvariantLocalProjection g ι T (z + z') = antiInvariantLocalProjection g ι T z + antiInvariantLocalProjection g ι T z' := by
  refine Prod.ext (funext fun v => funext fun a => rfl) (funext fun v => funext fun a => ?_)
  exact rho_add _ _ _

theorem um {K : Type} [NormedAddCommGroup K] [IsUltrametricDist K] {x0 : K} (x : K) (h0 : ‖x0‖ ≤ 1) :
    ‖x0 + x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  constructor
  · intro h
    have := IsUltrametricDist.norm_add_le_max (x0 + x) (-x0)
    rw [add_neg_cancel_comm, norm_neg] at this
    exact this.trans (max_le h h0)
  · intro h
    exact (IsUltrametricDist.norm_add_le_max x0 x).trans (max_le h0 h)

theorem add_mem_integralOutside_iff {z0 : ι → AntiInvariantFiniteAdeles g} (h0 : z0 ∈ IntegralOffPoints g ι T) (z : ι → AntiInvariantFiniteAdeles g) : z0 + z ∈ IntegralOffPoints g ι T ↔ z ∈ IntegralOffPoints g ι T := by
  constructor
  · intro h v hv a
    obtain ⟨h1, h2⟩ := h v hv a
    obtain ⟨h01, h02⟩ := h0 v hv a
    exact ⟨(um _ h01).1 h1, (um _ h02).1 h2⟩
  · intro h v hv a
    obtain ⟨h1, h2⟩ := h v hv a
    obtain ⟨h01, h02⟩ := h0 v hv a
    exact ⟨(um _ h01).2 h1, (um _ h02).2 h2⟩

theorem isOpen_integralOutside₂ : IsOpen (IntegralOffPoints g ι T) := by
  classical
  let T' : Finset (RamanujanSelberg.Pl k) := T.image (fun v => v.1) ∪ T.image (fun v => conjOf v.1)
  have key : IntegralOffPoints g ι T = ⋂ a, (fun z : ι → AntiInvariantFiniteAdeles g => ((z a : AntiInvariantFiniteAdeles g) : FiniteAdeleRing (𝓞 k) k)) ⁻¹'
      {x | ∀ w ∉ T', Valued.v (x w) ≤ 1} := by
    ext z
    simp only [IntegralOffPoints, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro h a w hw
      obtain ⟨v, hv⟩ := exists_place_eq_or_eq_conjOf w
      have hvT : v ∉ T := by
        intro hvT
        apply hw
        rcases hv with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hvT)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvT)
      obtain ⟨h1, h2⟩ := h v hvT a
      rcases hv with rfl | rfl
      · exact (ArtinGaloisProofs.rks_nu.valued_le_one_iff_norm_le_one _ _).2 h1
      · exact (ArtinGaloisProofs.rks_nu.valued_le_one_iff_norm_le_one _ _).2 h2
    · intro h v hv a
      have hne : ∀ v' ∈ T, v' ≠ v := fun v' hv' e => hv (e ▸ hv')
      have h1 : v.1 ∉ T' := by
        intro hm
        rcases Finset.mem_union.1 hm with hm | hm <;> obtain ⟨v', hv', e⟩ := Finset.mem_image.1 hm
        · exact hne v' hv' (Subtype.ext e)
        · exact (placesAbove_ne_of_ne (hne v' hv')).2.1 e.symm
      have h2 : conjOf v.1 ∉ T' := by
        intro hm
        rcases Finset.mem_union.1 hm with hm | hm <;> obtain ⟨v', hv', e⟩ := Finset.mem_image.1 hm
        · exact (placesAbove_ne_of_ne (hne v' hv')).2.2.1 e.symm
        · exact (placesAbove_ne_of_ne (hne v' hv')).2.2.2 e.symm
      exact ⟨(ArtinGaloisProofs.rks_nu.valued_le_one_iff_norm_le_one _ _).1 (h a _ h1), (ArtinGaloisProofs.rks_nu.valued_le_one_iff_norm_le_one _ _).1 (h a _ h2)⟩
  rw [key]
  exact isOpen_iInter_of_finite fun a => (ArtinGaloisProofs.AdelicFubiniFiniteComponents.isOpen_finiteAdeles_integral_outside T').preimage (val_cont ι a)

theorem nu_inv (hcl : HasLocalConjugation g) (ν : Measure (ι → AntiInvariantFiniteAdeles g)) [ν.IsAddLeftInvariant] :
    ((ν.restrict (IntegralOffPoints g ι T)).map (antiInvariantLocalProjection g ι T)).IsAddLeftInvariant := by
  constructor
  intro y
  have hx : liftE ι T hcl y ∈ IntegralOffPoints g ι T := lift_mem_integralOutside ι T hcl y
  have hm : Measurable (fun x : ι → AntiInvariantFiniteAdeles g => liftE ι T hcl y + x) := (continuous_const.add continuous_id).measurable
  have hpre : (fun x : ι → AntiInvariantFiniteAdeles g => liftE ι T hcl y + x) ⁻¹' IntegralOffPoints g ι T = IntegralOffPoints g ι T := Set.ext fun x => add_mem_integralOutside_iff ι T hx x
  have e1 : (ν.restrict (IntegralOffPoints g ι T)).map (fun x : ι → AntiInvariantFiniteAdeles g => liftE ι T hcl y + x) = ν.restrict (IntegralOffPoints g ι T) := by
    conv_lhs => rw [← hpre]
    rw [← Measure.restrict_map hm (isOpen_integralOutside₂ ι T).measurableSet, map_add_left_eq_self]
  have hy : Measurable (fun z : LocalCoordinateSpace₂ g ι T => y + z) := (continuous_const.add continuous_id).measurable
  show ((ν.restrict (IntegralOffPoints g ι T)).map (antiInvariantLocalProjection g ι T)).map (fun z => y + z) = (ν.restrict (IntegralOffPoints g ι T)).map (antiInvariantLocalProjection g ι T)
  rw [Measure.map_map hy (continuous_localCoordinates ι T).measurable]
  have e2 : (fun z : LocalCoordinateSpace₂ g ι T => y + z) ∘ antiInvariantLocalProjection g ι T = antiInvariantLocalProjection g ι T ∘ (fun x : ι → AntiInvariantFiniteAdeles g => liftE ι T hcl y + x) := by
    funext x; simp only [Function.comp, localCoordinates_add, localCoordinates_lift]
  rw [e2, ← Measure.map_map (continuous_localCoordinates ι T).measurable hm, e1]

def integralCoordinateBox : Set (LocalCoordinateSpace₂ g ι T) :=
  (Set.univ.pi fun v : SplitPlacesIn T => {y : ι → (g.Qs v.1.1 v.2).x.K | ∀ a, ‖y a‖ ≤ 1}) ×ˢ
    (Set.univ.pi fun v : InertPlacesIn T => {b : ι → (g.Qi v.1.1 v.2).y.K | ∀ a, ‖(g.Qi v.1.1 v.2).δv * (g.Qi v.1.1 v.2).e.f (b a)‖ ≤ 1})

theorem box_eq (hcl : HasLocalConjugation g) : IntegralOffPoints g ι T ∩ antiInvariantLocalProjection g ι T ⁻¹' integralCoordinateBox ι T = everywhereIntegralPoints g ι := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_preimage, integralCoordinateBox, Set.mem_prod, Set.mem_univ_pi, Set.mem_ofPred_eq, everywhereIntegralPoints, IntegralOffPoints]
  constructor
  · rintro ⟨hA, hs, hi⟩ a w
    have key : ∀ p q : RamanujanSelberg.Pl k, p = q → ‖(z a).1 p‖ ≤ 1 → ‖(z a).1 q‖ ≤ 1 := by
      rintro p q rfl h; exact h
    obtain ⟨v, hv⟩ := exists_place_eq_or_eq_conjOf w
    by_cases hvT : v ∈ T
    · by_cases hsp : (places k).split v
      · have h := hs ⟨⟨v, hvT⟩, hsp⟩ a
        have hw : (g.Qs v hsp).w = v.1 := (g.hs v hsp).1
        replace h : ‖(z a).1 v.1‖ ≤ 1 := key _ _ hw h
        rcases hv with rfl | rfl
        · exact h
        · rw [← norm_component_eq_conjOf_of_antiInvariant hcl (z a).2]; exact h
      · have h := hi ⟨⟨v, hvT⟩, hsp⟩ a
        change ‖(g.Qi v hsp).δv * (g.Qi v hsp).e.f (rho (g.Qi v hsp) ((z a).1 (g.Qi v hsp).w))‖ ≤ 1 at h
        rw [emb_rho _ _ (sigma_component_eq_neg_of_antiInvariant hcl (z a).2 v hsp)] at h
        replace h : ‖(z a).1 v.1‖ ≤ 1 := key _ _ (g.hi v hsp).1 h
        rcases hv with rfl | rfl
        · exact h
        · rw [not_split hsp]; exact h
    · obtain ⟨h1, h2⟩ := hA v hvT a
      rcases hv with rfl | rfl
      · exact h1
      · exact h2
  · intro h
    refine ⟨fun v _ a => ⟨h a _, h a _⟩, fun v a => h a _, fun v a => ?_⟩
    change ‖(g.Qi v.1.1 v.2).δv * (g.Qi v.1.1 v.2).e.f (rho (g.Qi v.1.1 v.2) ((z a).1 (g.Qi v.1.1 v.2).w))‖ ≤ 1
    rw [emb_rho _ _ (sigma_component_eq_neg_of_antiInvariant hcl (z a).2 v.1.1 v.2)]
    exact h a _

theorem ball_meas {K : Type} [Field K] [NumberField K] (w : RamanujanSelberg.Pl K) (μ : Measure (w.adicCompletion K))
    [μ.IsAddHaarMeasure] : μ {x | ‖x‖ ≤ 1} ≠ 0 ∧ μ {x | ‖x‖ ≤ 1} ≠ ⊤ := by
  have e : {x : w.adicCompletion K | ‖x‖ ≤ 1} = {x | Valued.v x ≤ 1} := Set.ext fun x => (ArtinGaloisProofs.rks_nu.valued_le_one_iff_norm_le_one w x).symm
  rw [e]
  exact ⟨((ArtinGaloisProofs.AdelicFubiniFiniteComponents.int_open w).measure_pos μ ⟨0, by simp⟩).ne', (ArtinGaloisProofs.AdelicFubiniFiniteComponents.int_compact w).measure_lt_top.ne⟩

theorem ball_pi {K : Type} [Field K] [NumberField K] (w : RamanujanSelberg.Pl K) (μ : Measure (w.adicCompletion K))
    [μ.IsAddHaarMeasure] : (Measure.pi fun _ : ι => μ) {y | ∀ a, ‖y a‖ ≤ 1} ≠ 0 ∧
      (Measure.pi fun _ : ι => μ) {y | ∀ a, ‖y a‖ ≤ 1} ≠ ⊤ := by
  have e : {y : ι → w.adicCompletion K | ∀ a, ‖y a‖ ≤ 1} = Set.univ.pi fun _ => {x | ‖x‖ ≤ 1} := by
    ext y; simp
  rw [e, Measure.pi_pi]
  obtain ⟨h0, h1⟩ := ball_meas w μ
  exact ⟨Finset.prod_ne_zero_iff.2 fun _ _ => h0, ENNReal.prod_ne_top fun _ _ => h1⟩

theorem measure_scaledUnitBall_ne_zero_ne_top {F' k' : Type} [Field F'] [NumberField F'] [Field k'] [NumberField k'] [Algebra F' k'] {G : Glob F' k'}
    (Q : QL G) (μ : Measure Q.y.K) [μ.IsAddHaarMeasure] :
    μ {b | ‖Q.δv * Q.e.f b‖ ≤ 1} ≠ 0 ∧ μ {b | ‖Q.δv * Q.e.f b‖ ≤ 1} ≠ ⊤ := by
  have hc : Continuous fun b : Q.y.K => Q.δv * Q.e.f b := continuous_const.mul Q.e.cont
  have hball : {x : Q.x.K | ‖x‖ ≤ 1} = {x | Valued.v x ≤ 1} := Set.ext fun x => (ArtinGaloisProofs.rks_nu.valued_le_one_iff_norm_le_one Q.w x).symm
  have hopen : IsOpen {b : Q.y.K | ‖Q.δv * Q.e.f b‖ ≤ 1} := by
    have := (ArtinGaloisProofs.AdelicFubiniFiniteComponents.int_open Q.w).preimage hc
    rwa [← hball] at this
  have hclosed : IsClosed {b : Q.y.K | ‖Q.δv * Q.e.f b‖ ≤ 1} := isClosed_le (continuous_norm.comp hc) continuous_const
  have hK : IsCompact ({x : Q.x.K | ‖x‖ ≤ 1} ∩ {x | Q.σ x = -x}) := by
    rw [hball]
    exact (ArtinGaloisProofs.AdelicFubiniFiniteComponents.int_compact Q.w).inter_right (isClosed_eq Q.cont continuous_neg)
  have hsub : {b : Q.y.K | ‖Q.δv * Q.e.f b‖ ≤ 1} ⊆ rho Q '' ({x : Q.x.K | ‖x‖ ≤ 1} ∩ {x | Q.σ x = -x}) :=
    fun b hb => ⟨Q.δv * Q.e.f b, ⟨hb, sig_emb Q b⟩, rho_emb Q b⟩
  exact ⟨(hopen.measure_pos μ ⟨0, by simp⟩).ne',
    ((hK.image (rho_cont Q)).of_isClosed_subset hclosed hsub).measure_lt_top.ne⟩

theorem pi_measure_scaledUnitBall_ne_zero_ne_top {F' k' : Type} [Field F'] [NumberField F'] [Field k'] [NumberField k'] [Algebra F' k'] {G : Glob F' k'}
    (Q : QL G) (μ : Measure Q.y.K) [μ.IsAddHaarMeasure] :
    (Measure.pi fun _ : ι => μ) {b | ∀ a, ‖Q.δv * Q.e.f (b a)‖ ≤ 1} ≠ 0 ∧
      (Measure.pi fun _ : ι => μ) {b | ∀ a, ‖Q.δv * Q.e.f (b a)‖ ≤ 1} ≠ ⊤ := by
  have e : {b : ι → Q.y.K | ∀ a, ‖Q.δv * Q.e.f (b a)‖ ≤ 1} = Set.univ.pi fun _ => {b | ‖Q.δv * Q.e.f b‖ ≤ 1} := by
    ext y; simp
  rw [e, Measure.pi_pi]
  obtain ⟨h0, h1⟩ := measure_scaledUnitBall_ne_zero_ne_top Q μ
  exact ⟨Finset.prod_ne_zero_iff.2 fun _ _ => h0, ENNReal.prod_ne_top fun _ _ => h1⟩

end ArtinGaloisProofs.GlobalIntegralFactorisation
