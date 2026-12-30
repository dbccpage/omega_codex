import Gln.ArtinConjecture.GaloisFields.Statements.Whittaker.Shalika
import Gln.ArtinConjecture.GaloisFields.Adeles.StandardCharacter.Trace
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.exists_cmTypeCharacter_power_values
variable {K : Type} [Field K] [NumberField K]
def eI : InfiniteAdeleRing K →+* LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K :=
  (RingHom.pi fun w : AutomorphicRepresentationsGL.RP K =>
      (InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2).comp (Pi.evalRingHom _ w.1)).prod
    (RingHom.pi fun w : AutomorphicRepresentationsGL.CP K =>
      (InfinitePlace.Completion.extensionEmbedding w.1).comp (Pi.evalRingHom _ w.1))
omit [NumberField K] in
theorem continuous_infiniteAdeleMap₂ : Continuous (eI : InfiniteAdeleRing K → LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) := by
  refine .prodMk (continuous_pi fun w => ?_) (continuous_pi fun w => ?_)
  · exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal w.2).continuous.comp (continuous_apply w.1)
  · exact (InfinitePlace.Completion.isometry_extensionEmbedding w.1).continuous.comp (continuous_apply w.1)
theorem infiniteAdeleMap_algebraMap₂ (k : K) : eI (algebraMap K (InfiniteAdeleRing K) k) = (LocalHarmonicAnalysis.FlathNumberField.φK K k).1 := by
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · exact InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe w.2 _
  · exact InfinitePlace.Completion.extensionEmbedding_coe _ _
variable (K) in
def Psi : AddChar (RamanujanSelberg.Ad K) Circle where
  toFun x := Circle.exp (2 * Real.pi * trI (eI x.1)) * finiteStandardCharacter x.2
  map_zero_eq_one' := by
    show Circle.exp (2 * Real.pi * trI (eI (0 : InfiniteAdeleRing K))) * finiteStandardCharacter (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ K) = 1
    rw [map_zero, AddChar.map_zero_eq_one]
    simp [trI]
  map_add_eq_mul' x y := by
    show Circle.exp (2 * Real.pi * trI (eI (x.1 + y.1))) * finiteStandardCharacter (x.2 + y.2) = _
    rw [map_add, infiniteTrace_add, mul_add, Circle.exp_add, AddChar.map_add_eq_mul]
    exact mul_mul_mul_comm _ _ _ _
theorem Psi_ap (x : RamanujanSelberg.Ad K) : Psi K x = Circle.exp (2 * Real.pi * trI (eI x.1)) * finiteStandardCharacter x.2 := rfl
theorem Psi_cont : Continuous (Psi K) := by
  have : Continuous (trI : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K → ℝ) := by unfold trI; fun_prop
  exact ((Circle.exp.continuous.comp (continuous_const.mul (this.comp (continuous_infiniteAdeleMap₂.comp continuous_fst)))).mul
    (continuous_finiteTraceChar.comp continuous_snd)).congr fun x => (Psi_ap x).symm
theorem Psi_rat (k : K) : Psi K (algebraMap K (RamanujanSelberg.Ad K) k) = 1 := by
  rw [Psi_ap, show (algebraMap K (RamanujanSelberg.Ad K) k).1 = algebraMap K (InfiniteAdeleRing K) k from rfl, infiniteAdeleMap_algebraMap₂, infiniteTrace_eq_algebraTrace,
    finiteTraceChar_eq_of_norm_sub_le (q := k) fun v => by
      rw [show (algebraMap K (RamanujanSelberg.Ad K) k).2 = algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) k from rfl, AutomorphicRepresentationsGL.ev_alg]; simp]
  show LocalHarmonicAnalysis.WeilRepresentationPresentation.eT k * LocalHarmonicAnalysis.WeilRepresentationPresentation.eT (-k) = 1
  rw [← AddChar.map_add_eq_mul]; simp
theorem loc_eq (w : RamanujanSelberg.Pl K) (x : w.adicCompletion K) :
    ArtinGalois.F3G.addCharLocalComponent (Psi K) w x = finiteStandardCharacter (AutomorphicRepresentationsGL.upd w 0 x) := by
  change Psi K (ArtinGalois.F3G.localToAdeleAddHom w x) = _
  have e : (ArtinGalois.F3G.localToAdeleAddHom w x).2 = AutomorphicRepresentationsGL.upd w 0 x := by
    refine AutomorphicRepresentationsGL.ext_ev fun v => ?_
    by_cases h : v = w
    · subst h
      rw [AutomorphicRepresentationsGL.ev_update_self]
      show Pi.single _ x _ = x
      exact Pi.single_eq_same _ _
    · rw [AutomorphicRepresentationsGL.ev_update_ne h, map_zero]
      show Pi.single w x v = 0
      exact Pi.single_eq_of_ne h _
  rw [Psi_ap, show (ArtinGalois.F3G.localToAdeleAddHom w x).1 = 0 from rfl, map_zero, e]
  simp [trI]
theorem loc_cont (w : RamanujanSelberg.Pl K) : Continuous (ArtinGalois.F3G.addCharLocalComponent (Psi K) w) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy
  have : y = x + (y - x) := by ring
  rw [this, AddChar.map_add_eq_mul, loc_eq w (y - x),
    finiteTraceChar_single_eq_one_of_norm_le w (y - x) (by simpa [dist_eq_norm] using hy), mul_one]
theorem loc_ne (w : RamanujanSelberg.Pl K) : ArtinGalois.F3G.addCharLocalComponent (Psi K) w ≠ 1 := fun h => by
  obtain ⟨x, hx⟩ := exists_finiteTraceChar_single_ne_one w
  exact hx ((loc_eq w x).symm.trans (DFunLike.congr_fun h x))
end ArtinGaloisProofs.exists_cmTypeCharacter_power_values
theorem ArtinGalois.F3G.psiW_holds : ArtinGalois.F3G.ExistsGlobalAddCharAtPlace := by
  intro K _ _ w
  exact ⟨ArtinGaloisProofs.exists_cmTypeCharacter_power_values.Psi K, ⟨ArtinGaloisProofs.exists_cmTypeCharacter_power_values.Psi_cont, ArtinGaloisProofs.exists_cmTypeCharacter_power_values.Psi_rat⟩, ArtinGaloisProofs.exists_cmTypeCharacter_power_values.loc_cont w, ArtinGaloisProofs.exists_cmTypeCharacter_power_values.loc_ne w⟩
