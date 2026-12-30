import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Extensions.InfiniteEmbedding

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicExtensionEmbedding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis HeightOneSpectrum

variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k']

theorem loc_maps : ∀ᶠ w : Pl k' in cofinite, Set.MapsTo (loc w (w.under (𝓞 k)) rfl)
    ((w.under (𝓞 k)).adicCompletionIntegers k) (w.adicCompletionIntegers k') :=
  Eventually.of_forall fun w x hx => by
    show Valued.v (loc w (w.under (𝓞 k)) rfl x) ≤ 1
    rw [loc_val]
    exact pow_le_one' hx _

variable (k k') in
def iF : FiniteAdeleRing (𝓞 k) k →+* FiniteAdeleRing (𝓞 k') k' :=
  RestrictedProduct.mapAlongRingHom (fun v : Pl k => v.adicCompletion k) (fun w : Pl k' => w.adicCompletion k')
    (fun w => w.under (𝓞 k)) under_tendsto (fun w => loc w (w.under (𝓞 k)) rfl) loc_maps

theorem continuous_finiteAdeleEmbedding : Continuous (iF k k') :=
  RestrictedProduct.mapAlong_continuous (fun v : Pl k => v.adicCompletion k) (fun w : Pl k' => w.adicCompletion k')
    (fun w => w.under (𝓞 k)) under_tendsto (fun w => loc w (w.under (𝓞 k)) rfl) loc_maps fun w => loc_cont w _ rfl

variable (k k') in
def iA : Ad k →+* Ad k' :=
  RingHom.prod ((InfiniteAdeleRing.ringEquiv_mixedSpace k').symm.toRingHom.comp ((iE k k').toRingHom.comp pinf))
    ((iF k k').comp (RingHom.snd _ _))

theorem pinf_iA_eq_iE_pinf (x : Ad k) : pinf (iA k k' x) = iE k k' (pinf x) :=
  (InfiniteAdeleRing.ringEquiv_mixedSpace k').apply_symm_apply _

theorem pv_iA_eq_loc_pv_under (w : Pl k') (x : Ad k) : pv w (iA k k' x) = loc w (w.under (𝓞 k)) rfl (pv (w.under (𝓞 k)) x) := rfl

theorem continuous_adeleEmbedding (h : AdeleComponentProperties k) (h' : AdeleComponentProperties k') : Continuous (iA k k') := by
  have c1 : Continuous fun x : Ad k => (infiniteInclusion (iE k k' (pinf x))).1 :=
    continuous_fst.comp (h'.cont.2.1.comp (continuous_mixedSpaceEmbedding.comp h.cont.1))
  exact c1.prodMk (continuous_finiteAdeleEmbedding.comp continuous_snd)

theorem main : St_bas → St_ext := fun hb k k' _ _ _ _ _ _ _ => ⟨
  { ι := iA k k'
    ιE := iE k k'
    loc := loc
    cont := continuous_adeleEmbedding (hb k) (hb k')
    alg := fun x => by
      refine (hb k').ext _ _ ?_ fun w => ?_
      · rw [pinf_iA_eq_iE_pinf, ((hb k).alg x).1, ((hb k').alg _).1, iE_mixedEmbedding_eq_mixedEmbedding_algebraMap]
      · rw [pv_iA_eq_loc_pv_under, ((hb k).alg x).2.1, ((hb k').alg _).2.1, loc_alg]
    inf := pinf_iA_eq_iE_pinf
    iso := norm_iE_eq_norm
    fin := fun w v h x => by subst h; rfl
    val := loc_val }⟩

end GeneralLinearForms.Proofs₂.AdelicExtensionEmbedding
