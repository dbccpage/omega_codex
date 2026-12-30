import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.SubfieldCoordinates
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter Topology
open ArtinSoluble.X.Katz ArtinSoluble.X.Katz.MatrixCoordinates₂
open scoped Classical
namespace ArtinAllFieldsLemmas.AdelicBaseChangeMap
variable (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

instance liesOver_under (w : HeightOneSpectrum (𝓞 K)) : w.asIdeal.LiesOver (w.under (𝓞 k)).asIdeal := ⟨rfl⟩

def loc (w : HeightOneSpectrum (𝓞 K)) : (w.under (𝓞 k)).adicCompletion k →+* w.adicCompletion K :=
  (adicCompletion.equiv K w).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom
      (algebraMap (WithVal ((w.under (𝓞 k)).valuation k)) (WithVal (w.valuation K)))
      (uniformContinuous_algebraMap_liesOver k K (w.under (𝓞 k)) w).continuous).comp
      (adicCompletion.equiv k (w.under (𝓞 k))).toRingHom)

theorem continuous_loc (w : HeightOneSpectrum (𝓞 K)) : Continuous (loc k K w) :=
  (adicCompletion.continuous_ofCompletion K w).comp (UniformSpace.Completion.continuous_map.comp
    (adicCompletion.isUniformInducing_toCompletion k _).isInducing.continuous)

theorem loc_algebraMap (w : HeightOneSpectrum (𝓞 K)) (x : k) :
    loc k K w (algebraMap k _ x) = algebraMap K _ (algebraMap k K x) := by
  apply adicCompletion.ext
  exact UniformSpace.Completion.map_coe
    (uniformContinuous_algebraMap_liesOver k K (w.under (𝓞 k)) w) _

theorem loc_mapsTo (w : HeightOneSpectrum (𝓞 K)) :
    Set.MapsTo (loc k K w) ((w.under (𝓞 k)).adicCompletionIntegers k) (w.adicCompletionIntegers K) := by
  refine fun x hx => ?_
  refine closure_minimal ?_ ((Valued.isClosed_valuationSubring _).preimage (continuous_loc k K w))
    ((HeightOneSpectrum.denseRange_algebraMap k (w.under (𝓞 k))).open_subset_closure_inter
      (Valued.isOpen_valuationSubring _) hx)
  rintro _ ⟨h, r, rfl⟩
  change Valued.v (loc k K w _) ≤ 1
  replace h : Valued.v (algebraMap k ((w.under (𝓞 k)).adicCompletion k) r) ≤ 1 := h
  rw [ArtinSoluble.Z.K.Ad.v_alg] at h
  rw [loc_algebraMap, ArtinSoluble.Z.K.Ad.v_alg, ← valuation_liesOver K (w.under (𝓞 k)) w]
  exact pow_le_one₀ zero_le h

theorem tendsto_under :
    Tendsto (fun w : HeightOneSpectrum (𝓞 K) => w.under (𝓞 k)) cofinite cofinite := by
  refine Tendsto.cofinite_of_finite_preimage_singleton fun v => ?_
  refine (Ideal.finite_factors (I := v.asIdeal.map (algebraMap (𝓞 k) (𝓞 K)))
    (Ideal.map_ne_bot_of_ne_bot v.ne_bot)).subset fun w hw => ?_
  obtain rfl : w.under (𝓞 k) = v := hw
  exact Ideal.dvd_iff_le.2 Ideal.map_comap_le

def upRing : FiniteAdeleRing (𝓞 k) k →+* FiniteAdeleRing (𝓞 K) K :=
  RestrictedProduct.mapAlongRingHom _ _ (fun w => w.under (𝓞 k)) (tendsto_under k K) (loc k K)
    (.of_forall (loc_mapsTo k K))

theorem continuous_upRing : Continuous (upRing k K) :=
  RestrictedProduct.mapAlong_continuous _ _ _ (tendsto_under k K) _
    (.of_forall (loc_mapsTo k K)) (continuous_loc k K)

theorem upRing_algebraMap (x : k) :
    upRing k K (algebraMap k _ x) = algebraMap K _ (algebraMap k K x) :=
  RestrictedProduct.ext _ _ fun w => loc_algebraMap k K w x

theorem up_eq (x : ArtinGalois.Z.FiniteAdeles₈ k) : up k K x = upRing k K x := by
  have h := Classical.epsilon_spec (p := fun f : ArtinGalois.Z.FiniteAdeles₈ k →+ ArtinGalois.Z.FiniteAdeles₈ K =>
      Continuous f ∧ ∀ x : k, f (algebraMap k _ x) = algebraMap K _ (algebraMap k K x))
    ⟨(upRing k K).toAddMonoidHom, continuous_upRing k K, upRing_algebraMap k K⟩
  exact congrFun (ArtinSoluble.Z.K.denseRange_algebraMap.equalizer h.1 (continuous_upRing k K)
    (funext fun y => (h.2 y).trans (upRing_algebraMap k K y).symm)) x

theorem upRing_idem (P : Set (RamanujanSelberg.Pl k)) :
    upRing k K (ArtinSoluble.Z.K.idem P) = ArtinSoluble.Z.K.idem (above K P) := by
  refine RestrictedProduct.ext _ _ fun w => ?_
  show loc k K w (if w.under (𝓞 k) ∈ P then 1 else 0) = if w ∈ above K P then 1 else 0
  rw [apply_ite (loc k K w), map_one, map_zero]
  exact if_congr Iff.rfl rfl rfl

end ArtinAllFieldsLemmas.AdelicBaseChangeMap

theorem ArtinAllFieldsProofs.Z.X.headUp_holds : ArtinAllFieldsProofs.Z.X.HeadUp := by
  unfold ArtinAllFieldsProofs.Z.X.HeadUp
  intro k K _ _ _ _ _
  have e : ⇑(up k K) = ⇑(ArtinAllFieldsLemmas.AdelicBaseChangeMap.upRing k K) := funext (ArtinAllFieldsLemmas.AdelicBaseChangeMap.up_eq k K)
  refine ⟨e ▸ ArtinAllFieldsLemmas.AdelicBaseChangeMap.continuous_upRing k K, fun x => ?_, fun x y => ?_, fun P => ?_⟩
  · rw [e]; exact ArtinAllFieldsLemmas.AdelicBaseChangeMap.upRing_algebraMap k K x
  · rw [e]; exact map_mul _ x y
  · rw [e]; exact ArtinAllFieldsLemmas.AdelicBaseChangeMap.upRing_idem k K P
