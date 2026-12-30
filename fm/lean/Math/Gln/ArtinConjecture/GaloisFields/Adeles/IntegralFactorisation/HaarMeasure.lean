import Gln.ArtinConjecture.GaloisFields.Adeles.IntegralFactorisation.IntegralBox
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

variable {k : Fld} [NumberField k] [IsCMField k] {g : GlobalChoices k} (ι : Type) [Fintype ι] (T : Finset (places k).V)

theorem ball_open {K : Type} [Field K] [NumberField K] (w : RamanujanSelberg.Pl K) : IsOpen {x : w.adicCompletion K | ‖x‖ ≤ 1} := by
  have e : {x : w.adicCompletion K | ‖x‖ ≤ 1} = {x | Valued.v x ≤ 1} := Set.ext fun x => (ArtinGaloisProofs.rks_nu.valued_le_one_iff_norm_le_one w x).symm
  rw [e]; exact ArtinGaloisProofs.AdelicFubiniFiniteComponents.int_open w

theorem isOpen_scaledUnitBall {F' k' : Type} [Field F'] [NumberField F'] [Field k'] [NumberField k'] [Algebra F' k'] {G : Glob F' k'}
    (Q : QL G) : IsOpen {b : Q.y.K | ‖Q.δv * Q.e.f b‖ ≤ 1} :=
  (ball_open Q.w).preimage (continuous_const.mul Q.e.cont)

theorem isOpen_integralCoordinateBox : IsOpen (integralCoordinateBox (g := g) ι T) := by
  refine IsOpen.prod (isOpen_set_pi Set.finite_univ fun v _ => ?_) (isOpen_set_pi Set.finite_univ fun v _ => ?_)
  · have e : {y : ι → (g.Qs v.1.1 v.2).x.K | ∀ a, ‖y a‖ ≤ 1} = Set.univ.pi fun _ => {x | ‖x‖ ≤ 1} := by ext y; simp
    rw [e]; exact isOpen_set_pi Set.finite_univ fun a _ => ball_open _
  · have e : {b : ι → (g.Qi v.1.1 v.2).y.K | ∀ a, ‖(g.Qi v.1.1 v.2).δv * (g.Qi v.1.1 v.2).e.f (b a)‖ ≤ 1} =
        Set.univ.pi fun _ => {b | ‖(g.Qi v.1.1 v.2).δv * (g.Qi v.1.1 v.2).e.f b‖ ≤ 1} := by ext y; simp
    rw [e]; exact isOpen_set_pi Set.finite_univ fun a _ => isOpen_scaledUnitBall _

theorem zero_mem_integralCoordinateBox : (0 : LocalCoordinateSpace₂ g ι T) ∈ integralCoordinateBox ι T := by
  refine ⟨fun v _ a => by simp, fun v _ a => by simp⟩

theorem norm_one {m : ENNReal} (h0 : m ≠ 0) (h1 : m ≠ ⊤) : ((m.toNNReal⁻¹ : NNReal) : ENNReal) * m = 1 := by
  rw [ENNReal.coe_inv ((ENNReal.toNNReal_ne_zero).2 ⟨h0, h1⟩), ENNReal.coe_toNNReal h1, ENNReal.inv_mul_cancel h0 h1]

theorem splitLocalMeasure_isAddHaarMeasure (v : (places k).V) (h : (places k).split v) : (nuS g ι v h).IsAddHaarMeasure := by
  have := (g.Qs v h).D.haar
  obtain ⟨h0, h1⟩ := ball_pi ι (g.Qs v h).w (g.Qs v h).D.dx
  exact Measure.IsAddHaarMeasure.nnreal_smul _ (inv_ne_zero ((ENNReal.toNNReal_ne_zero).2 ⟨h0, h1⟩))

theorem inertLocalMeasure_isAddHaarMeasure (v : (places k).V) (h : ¬ (places k).split v) : (nuI g ι v h).IsAddHaarMeasure := by
  have := (g.Qi v h).Dy.haar
  obtain ⟨h0, h1⟩ := pi_measure_scaledUnitBall_ne_zero_ne_top ι (g.Qi v h) (g.Qi v h).Dy.dx
  exact Measure.IsAddHaarMeasure.nnreal_smul _ (inv_ne_zero ((ENNReal.toNNReal_ne_zero).2 ⟨h0, h1⟩))

theorem splitLocalMeasure_unitBall (v : (places k).V) (h : (places k).split v) : nuS g ι v h {y | ∀ a, ‖y a‖ ≤ 1} = 1 := by
  have := (g.Qs v h).D.haar
  obtain ⟨h0, h1⟩ := ball_pi ι (g.Qs v h).w (g.Qs v h).D.dx
  unfold nuS
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact norm_one h0 h1

theorem inertLocalMeasure_scaledUnitBall (v : (places k).V) (h : ¬ (places k).split v) :
    nuI g ι v h {b | ∀ a, ‖(g.Qi v h).δv * (g.Qi v h).e.f (b a)‖ ≤ 1} = 1 := by
  have := (g.Qi v h).Dy.haar
  obtain ⟨h0, h1⟩ := pi_measure_scaledUnitBall_ne_zero_ne_top ι (g.Qi v h) (g.Qi v h).Dy.dx
  unfold nuI
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact norm_one h0 h1

theorem amHaarT_main (hcl : HasLocalConjugation g) (ν : Measure (ι → AntiInvariantFiniteAdeles g)) (hν : ν.IsAddHaarMeasure) (hbox : ν (everywhereIntegralPoints g ι) = 1) :
    (ν.restrict (IntegralOffPoints g ι T)).map (antiInvariantLocalProjection g ι T) =
      (Measure.pi fun v : SplitPlacesIn T => nuS g ι v.1.1 v.2).prod (Measure.pi fun v : InertPlacesIn T => nuI g ι v.1.1 v.2) := by
  have : ∀ v : SplitPlacesIn T, (nuS g ι v.1.1 v.2).IsAddHaarMeasure := fun v => splitLocalMeasure_isAddHaarMeasure ι _ _
  have : ∀ v : InertPlacesIn T, (nuI g ι v.1.1 v.2).IsAddHaarMeasure := fun v => inertLocalMeasure_isAddHaarMeasure ι _ _
  have := hν
  have : ∀ v : SplitPlacesIn T, SigmaFinite (nuS g ι v.1.1 v.2) := fun v => inferInstance
  have : ∀ v : InertPlacesIn T, SigmaFinite (nuI g ι v.1.1 v.2) := fun v => inferInstance
  have hp1 : (Measure.pi fun v : SplitPlacesIn T => nuS g ι v.1.1 v.2).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun v : SplitPlacesIn T => nuS g ι v.1.1 v.2)
  have hp2 : (Measure.pi fun v : InertPlacesIn T => nuI g ι v.1.1 v.2).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun v : InertPlacesIn T => nuI g ι v.1.1 v.2)
  have : ((Measure.pi fun v : SplitPlacesIn T => nuS g ι v.1.1 v.2).prod (Measure.pi fun v : InertPlacesIn T => nuI g ι v.1.1 v.2)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have := nu_inv ι T hcl ν
  have hm : Measurable (antiInvariantLocalProjection g ι T) := (continuous_localCoordinates ι T).measurable
  have hνbox : (ν.restrict (IntegralOffPoints g ι T)).map (antiInvariantLocalProjection g ι T) (integralCoordinateBox ι T) = 1 := by
    rw [Measure.map_apply hm (isOpen_integralCoordinateBox ι T).measurableSet, Measure.restrict_apply (hm (isOpen_integralCoordinateBox ι T).measurableSet),
      Set.inter_comm, box_eq ι T hcl, hbox]
  have : IsFiniteMeasureOnCompacts ((ν.restrict (IntegralOffPoints g ι T)).map (antiInvariantLocalProjection g ι T)) := ⟨fun C hC =>
    measure_lt_top_of_isCompact_of_isAddLeftInvariant (integralCoordinateBox ι T) (isOpen_integralCoordinateBox ι T) ⟨0, zero_mem_integralCoordinateBox ι T⟩
      (by rw [hνbox]; exact ENNReal.one_ne_top) hC⟩
  have e := Measure.isAddLeftInvariant_eq_smul ((ν.restrict (IntegralOffPoints g ι T)).map (antiInvariantLocalProjection g ι T))
    ((Measure.pi fun v : SplitPlacesIn T => nuS g ι v.1.1 v.2).prod (Measure.pi fun v : InertPlacesIn T => nuI g ι v.1.1 v.2))
  have hH : ((Measure.pi fun v : SplitPlacesIn T => nuS g ι v.1.1 v.2).prod (Measure.pi fun v : InertPlacesIn T => nuI g ι v.1.1 v.2))
      (integralCoordinateBox ι T) = 1 := by
    unfold integralCoordinateBox
    rw [Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    simp only [splitLocalMeasure_unitBall, inertLocalMeasure_scaledUnitBall, Finset.prod_const_one, mul_one]
  have h1 := congrArg (fun m : Measure (LocalCoordinateSpace₂ g ι T) => m (integralCoordinateBox ι T)) e
  rw [hνbox, Measure.smul_apply, hH, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
  have hs : Measure.addHaarScalarFactor ((ν.restrict (IntegralOffPoints g ι T)).map (antiInvariantLocalProjection g ι T))
      ((Measure.pi fun v : SplitPlacesIn T => nuS g ι v.1.1 v.2).prod (Measure.pi fun v : InertPlacesIn T => nuI g ι v.1.1 v.2)) = 1 := by
    exact_mod_cast h1.symm
  rw [e, hs, one_smul]

theorem amHaarT_holds : ArtinGalois.AutomorphicHeckeAnalysis.AntiInvariantHaarMeasure.AmHaarT := by
  intro hL k _ _ g ι _ ν hν hbox T
  exact ⟨(continuous_localCoordinates ι T).measurable, amHaarT_main ι T (cl_of hL g) ν hν hbox⟩

end ArtinGaloisProofs.GlobalIntegralFactorisation
