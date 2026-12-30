import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RankOneDeterminant.AdeleInclusionReal
set_option autoImplicit false
set_option maxHeartbeats 400000
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DeterminantRankOneFamily
open LocalCorrespondence (WD LF Ext Ms lf)
open ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs
open NumberField.InfinitePlace.Completion

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

def gz (w : InfinitePlace K) (hc : (w.comap (algebraMap F K)).IsComplex) (h : w.IsComplex) : ℂ →+* ℂ :=
  (ringEquivComplexOfIsComplex h).toRingHom.comp ((fm (F := F) w).comp (ringEquivComplexOfIsComplex hc).symm.toRingHom)

theorem gz_embedding_eq_embedding_algebraMap (w : InfinitePlace K) (hc : (w.comap (algebraMap F K)).IsComplex) (h : w.IsComplex) (y : F) :
    gz w hc h ((w.comap (algebraMap F K)).embedding y) = w.embedding (algebraMap F K y) := by
  have e1 : (ringEquivComplexOfIsComplex hc).symm ((w.comap (algebraMap F K)).embedding y) =
      algebraMap F _ y := by
    rw [RingEquiv.symm_apply_eq, ringEquivComplex_algebraMap_eq_embedding]
  simp only [gz, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [e1, fm_compatible_with_inclusion, ringEquivComplex_algebraMap_eq_embedding]

theorem gz_eq_id_or_conj (w : InfinitePlace K) (hc : (w.comap (algebraMap F K)).IsComplex) (h : w.IsComplex) :
    gz w hc h = if w.embedding.comp (algebraMap F K) = (w.comap (algebraMap F K)).embedding then RingHom.id ℂ
      else starRingEnd ℂ := by
  have hcont : Continuous (gz w hc h) := (E_cont w h).comp ((continuous_infinitePlaceMap w).comp (continuous_ringEquivComplex_symm _ hc))
  rcases Complex.ringHom_eq_id_or_conj_of_continuous hcont with h1 | h1
  · rw [if_pos, h1]
    ext y
    rw [RingHom.comp_apply, ← gz_embedding_eq_embedding_algebraMap w hc h y, h1, RingHom.id_apply]
  · rw [if_neg, h1]
    intro hE
    apply (InfinitePlace.not_isReal_iff_isComplex.2 hc)
    rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
    ext y
    have := gz_embedding_eq_embedding_algebraMap w hc h y
    rw [h1, ← RingHom.comp_apply w.embedding, hE] at this
    simpa using this

theorem comap_complex (w : InfinitePlace K) (v : InfinitePlace F) (hw : w.comap (algebraMap F K) = v)
    (hv : v.IsComplex) : w.IsComplex := by
  subst hw
  have : w.LiesOver (w.comap (algebraMap F K)) := ⟨rfl⟩
  exact InfinitePlace.LiesOver.isComplex_of_isComplex_under w hv

def IdeleOverComplexPlace (v : InfinitePlace F) (hv : v.IsComplex) (z : ℂˣ) (w : {w : InfinitePlace K // w.comap (algebraMap F K) = v}) :
    (RamanujanSelberg.Ad K)ˣ :=
  complexPlaceIdele w.1 (ringEquivComplexOfIsComplex (comap_complex w.1 v w.2 hv))
    (Units.map (gz w.1 (by rw [w.2]; exact hv) (comap_complex w.1 v w.2 hv)).toMonoidHom z)

theorem Jc_infinite_component_of_ne (v : InfinitePlace F) (hv : v.IsComplex) (z : ℂˣ)
    (w : {w : InfinitePlace K // w.comap (algebraMap F K) = v}) (p : InfinitePlace K) (h : p ≠ w.1) :
    ((IdeleOverComplexPlace v hv z w : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).1 p = 1 := by
  unfold IdeleOverComplexPlace; exact jC_infinite_component_of_ne _ _ h _ _

theorem map_complexIdele_eq_prod (hS : LocalCorrespondence.LocalDataNonempty) {ι : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad K} (hι : AdeleInclusionCompatible ι) (v : InfinitePlace F) (hv : v.IsComplex)
    (z : ℂˣ) : Units.map ι.toMonoidHom (complexPlaceIdele v (ringEquivComplexOfIsComplex hv) z) =
      ∏ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v}, IdeleOverComplexPlace v hv z w := by
  apply Units.ext
  rw [Units.coe_map, Units.coe_prod]
  refine Prod.ext (α := InfiniteAdeleRing K) (β := IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) ?_ ?_
  · funext p
    show (ι (complexPlaceIdele v (ringEquivComplexOfIsComplex hv) z : RamanujanSelberg.Ad F)).1 p =
      (∏ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v}, (IdeleOverComplexPlace v hv z w : RamanujanSelberg.Ad K)).1 p
    rw [prod_fst, hι.2 _ p (fm p) (continuous_infinitePlaceMap p) (fm_compatible_with_inclusion p)]
    by_cases hp : p.comap (algebraMap F K) = v
    · rw [Finset.prod_eq_single ⟨p, hp⟩ (fun w _ hw => Jc_infinite_component_of_ne v hv z w p (fun h => hw (Subtype.ext h.symm)))
        (fun h => absurd (Finset.mem_univ _) h)]
      subst hp
      rw [jC_infinite_component_self]
      unfold IdeleOverComplexPlace
      rw [jC_infinite_component_self]
      apply (ringEquivComplexOfIsComplex (comap_complex p _ rfl hv)).injective
      rw [RingEquiv.apply_symm_apply]
      rfl
    · rw [jC_infinite_component_of_ne _ _ hp]
      refine (map_one _).trans (Finset.prod_eq_one fun w _ => Jc_infinite_component_of_ne v hv z w p ?_).symm
      intro h; apply hp; rw [h]; exact w.2
  · apply RestrictedProduct.ext
    intro p
    show (ι (complexPlaceIdele v (ringEquivComplexOfIsComplex hv) z : RamanujanSelberg.Ad F)).2 p =
      (∏ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v}, (IdeleOverComplexPlace v hv z w : RamanujanSelberg.Ad K)).2 p
    rw [prod_snd, iota_fin_one hS hι _ p (by rw [complexIdele_snd]; rfl)]
    refine (Finset.prod_eq_one fun w _ => ?_).symm
    unfold IdeleOverComplexPlace
    rw [complexIdele_snd]; rfl

end ArtinGaloisProofs.DeterminantRankOneFamily
