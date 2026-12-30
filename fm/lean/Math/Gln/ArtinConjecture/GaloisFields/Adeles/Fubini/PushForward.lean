import Gln.ArtinConjecture.GaloisFields.Adeles.Fubini.Projection
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
open NumberField MeasureTheory IsDedekindDomain Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AdelicFubiniFiniteComponents
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  [MeasurableSpace (ι → RamanujanSelberg.Ad K)] [BorelSpace (ι → RamanujanSelberg.Ad K)] [MeasurableSpace (ι → InfiniteAdeleRing K)]
  [BorelSpace (ι → InfiniteAdeleRing K)] [∀ w : RamanujanSelberg.Pl K, MeasurableSpace (ι → w.adicCompletion K)]
  [∀ w : RamanujanSelberg.Pl K, BorelSpace (ι → w.adicCompletion K)]

instance t2Inf : T2Space (InfiniteAdeleRing K) := inferInstanceAs (T2Space (∀ w : InfinitePlace K, w.Completion))

example (T : Finset (RamanujanSelberg.Pl K)) : BorelSpace (PartialAdelicVectors K ι T) := inferInstance
example (T : Finset (RamanujanSelberg.Pl K)) : LocallyCompactSpace (PartialAdelicVectors K ι T) := inferInstance
example (T : Finset (RamanujanSelberg.Pl K)) : SecondCountableTopology (PartialAdelicVectors K ι T) := inferInstance
example (T : Finset (RamanujanSelberg.Pl K)) : IsTopologicalAddGroup (PartialAdelicVectors K ι T) := inferInstance
example : T2Space (ι → InfiniteAdeleRing K) := inferInstance

theorem measurable_pr (T : Finset (RamanujanSelberg.Pl K)) : Measurable (pr T : (ι → RamanujanSelberg.Ad K) → PartialAdelicVectors K ι T) := (continuous_pr₅ T).measurable

def nu (T : Finset (RamanujanSelberg.Pl K)) (μ : Measure (ι → RamanujanSelberg.Ad K)) : Measure (PartialAdelicVectors K ι T) := (μ.restrict (IntegralOffFinset T)).map (pr T)

theorem nu_inv (T : Finset (RamanujanSelberg.Pl K)) (μ : Measure (ι → RamanujanSelberg.Ad K)) [μ.IsAddLeftInvariant] :
    (nu T μ).IsAddLeftInvariant := by
  constructor
  intro y
  have hx : lift T y ∈ IntegralOffFinset T := lift_mem T y
  have hm : Measurable (fun x : ι → RamanujanSelberg.Ad K => lift T y + x) := (continuous_const.add continuous_id).measurable
  have hpre : (fun x : ι → RamanujanSelberg.Ad K => lift T y + x) ⁻¹' IntegralOffFinset T = IntegralOffFinset T := Set.ext fun x => At_add T hx
  have e1 : (μ.restrict (IntegralOffFinset T)).map (fun x : ι → RamanujanSelberg.Ad K => lift T y + x) = μ.restrict (IntegralOffFinset T) := by
    conv_lhs => rw [← hpre]
    rw [← Measure.restrict_map hm (At_open T).measurableSet, map_add_left_eq_self]
  have hy : Measurable (fun z : PartialAdelicVectors K ι T => y + z) := (continuous_const.add continuous_id).measurable
  show ((μ.restrict (IntegralOffFinset T)).map (pr T)).map (fun z => y + z) = (μ.restrict (IntegralOffFinset T)).map (pr T)
  rw [Measure.map_map hy (measurable_pr T)]
  have e2 : (fun z : PartialAdelicVectors K ι T => y + z) ∘ pr T = pr T ∘ (fun x : ι → RamanujanSelberg.Ad K => lift T y + x) := by
    funext x; simp only [Function.comp, partialProjection_add, partialProjection_lift]
  rw [e2, ← Measure.map_map (measurable_pr T) hm, e1]

theorem nu_box (T : Finset (RamanujanSelberg.Pl K)) (μ : Measure (ι → RamanujanSelberg.Ad K)) (K0 : Set (ι → InfiniteAdeleRing K))
    (hK0 : MeasurableSet K0) : nu T μ (K0 ×ˢ Set.univ.pi fun w : T => IntegralVectorsAt ι w.1) = μ (E0 K0) := by
  have hs : MeasurableSet (K0 ×ˢ Set.univ.pi fun w : T => IntegralVectorsAt ι w.1) :=
    hK0.prod (MeasurableSet.univ_pi fun w => (isClosed_Ob w.1).measurableSet)
  rw [nu, Measure.map_apply (measurable_pr T) hs, Measure.restrict_apply (measurable_pr T hs)]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, pr, IntegralOffFinset, E0, IntegralVectorsAt, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun w a => ?_⟩
    by_cases hw : w ∈ T
    · exact h2 ⟨w, hw⟩ a
    · exact h3 w hw a
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun w a => h2 w.1 a⟩, fun w _ a => h2 w a⟩

end ArtinGaloisProofs.AdelicFubiniFiniteComponents
