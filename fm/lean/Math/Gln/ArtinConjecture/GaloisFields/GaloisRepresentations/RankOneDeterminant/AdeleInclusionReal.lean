import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RankOneDeterminant.FinitePlace
set_option autoImplicit false
set_option maxHeartbeats 400000
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DeterminantRankOneFamily
open LocalCorrespondence (WD LF Ext Ms lf)
open ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs
open NumberField.InfinitePlace.Completion

section one
variable {K : Type} [Field K] [NumberField K]
theorem ringEquivComplex_algebraMap_eq_embedding (w : InfinitePlace K) (h : w.IsComplex) (y : K) :
    ringEquivComplexOfIsComplex h (algebraMap K w.Completion y) = w.embedding y := by
  rw [ringEquivComplexOfIsComplex_apply]
  simp [extensionEmbedding_coe]
theorem E_cont (w : InfinitePlace K) (h : w.IsComplex) : Continuous (ringEquivComplexOfIsComplex h) := by
  have : ⇑(ringEquivComplexOfIsComplex h) = extensionEmbedding w := funext fun x => ringEquivComplexOfIsComplex_apply h x
  rw [this]; exact (isometry_extensionEmbedding w).continuous
theorem continuous_ringEquivReal_symm (w : InfinitePlace K) (h : w.IsReal) : Continuous (ringEquivRealOfIsReal h).symm :=
  (isometryEquivRealOfIsReal h).symm.continuous
theorem continuous_ringEquivComplex_symm (w : InfinitePlace K) (h : w.IsComplex) : Continuous (ringEquivComplexOfIsComplex h).symm :=
  (isometryEquivComplexOfIsComplex h).symm.continuous
end one

theorem real_to_complex (g : ℝ →+* ℂ) (hg : Continuous g) : g = Complex.ofRealHom := by
  have := Rat.denseRange_cast.equalizer hg Complex.continuous_ofReal (funext fun q => by simp)
  exact RingHom.ext (congrFun this)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

def fm (u : InfinitePlace K) : (u.comap (algebraMap F K)).Completion →+* u.Completion := (inf_map (F := F) u).choose
theorem continuous_infinitePlaceMap (u : InfinitePlace K) : Continuous (fm (F := F) u) := (inf_map (F := F) u).choose_spec.1
theorem fm_compatible_with_inclusion (u : InfinitePlace K) (y : F) : fm (F := F) u (algebraMap F _ y) = algebraMap K _ (algebraMap F K y) :=
  (inf_map (F := F) u).choose_spec.2 y

def IdeleOverRealPlace (y : ℝˣ) (w : InfinitePlace K) : (RamanujanSelberg.Ad K)ˣ := if h : w.IsReal then jR w h y else
  complexPlaceIdele w (ringEquivComplexOfIsComplex (InfinitePlace.not_isReal_iff_isComplex.1 h)) (Units.map Complex.ofRealHom.toMonoidHom y)

theorem Jr_infinite_component_of_ne (y : ℝˣ) (w p : InfinitePlace K) (h : p ≠ w) : ((IdeleOverRealPlace y w : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).1 p = 1 := by
  unfold IdeleOverRealPlace; split_ifs
  · exact jR_infinite_component_of_ne _ _ h _ _
  · exact jC_infinite_component_of_ne _ _ h _ _
theorem Jr_finite_component_eq_one (y : ℝˣ) (w : InfinitePlace K) : ((IdeleOverRealPlace y w : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).2 = 1 := by
  unfold IdeleOverRealPlace; split_ifs
  · exact realIdele_snd _ _ _
  · exact complexIdele_snd _ _ _

theorem map_realIdele_eq_prod (hS : LocalCorrespondence.LocalDataNonempty) {ι : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad K} (hι : AdeleInclusionCompatible ι) (v : InfinitePlace F) (hv : v.IsReal)
    (y : ℝˣ) : Units.map ι.toMonoidHom (jR v hv y) =
      ∏ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v}, IdeleOverRealPlace y w.1 := by
  apply Units.ext
  rw [Units.coe_map, Units.coe_prod]
  refine Prod.ext (α := InfiniteAdeleRing K) (β := IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) ?_ ?_
  · funext p
    show (ι (jR v hv y : RamanujanSelberg.Ad F)).1 p = (∏ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v},
      (IdeleOverRealPlace y w.1 : RamanujanSelberg.Ad K)).1 p
    rw [prod_fst, hι.2 _ p (fm p) (continuous_infinitePlaceMap p) (fm_compatible_with_inclusion p)]
    by_cases hp : p.comap (algebraMap F K) = v
    · rw [Finset.prod_eq_single ⟨p, hp⟩ (fun w _ hw => Jr_infinite_component_of_ne _ _ _ (fun h => hw (Subtype.ext h.symm)))
        (fun h => absurd (Finset.mem_univ _) h)]
      subst hp
      rw [jR_infinite_component_self]
      unfold IdeleOverRealPlace
      split_ifs with h
      · rw [jR_infinite_component_self]
        apply (ringEquivRealOfIsReal h).injective
        rw [RingEquiv.apply_symm_apply]
        have := Subsingleton.elim ((ringEquivRealOfIsReal h).toRingHom.comp
          ((fm p).comp (ringEquivRealOfIsReal hv).symm.toRingHom)) (RingHom.id ℝ)
        exact congrArg (fun g : ℝ →+* ℝ => g y) this
      · rw [jC_infinite_component_self]
        apply (ringEquivComplexOfIsComplex (InfinitePlace.not_isReal_iff_isComplex.1 h)).injective
        rw [RingEquiv.apply_symm_apply]
        have := real_to_complex ((ringEquivComplexOfIsComplex (InfinitePlace.not_isReal_iff_isComplex.1 h)).toRingHom.comp
          ((fm p).comp (ringEquivRealOfIsReal hv).symm.toRingHom))
          ((E_cont _ (InfinitePlace.not_isReal_iff_isComplex.1 h)).comp ((continuous_infinitePlaceMap p).comp (continuous_ringEquivReal_symm _ hv)))
        exact congrArg (fun g : ℝ →+* ℂ => g y) this
    · rw [jR_infinite_component_of_ne _ _ hp]
      refine (map_one _).trans (Finset.prod_eq_one fun w _ => Jr_infinite_component_of_ne _ _ _ ?_).symm
      intro h; apply hp; rw [h]; exact w.2
  · apply RestrictedProduct.ext
    intro p
    show (ι (jR v hv y : RamanujanSelberg.Ad F)).2 p = (∏ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v},
      (IdeleOverRealPlace y w.1 : RamanujanSelberg.Ad K)).2 p
    rw [prod_snd, iota_fin_one hS hι _ p (by rw [realIdele_snd]; rfl)]
    refine (Finset.prod_eq_one fun w _ => ?_).symm
    rw [Jr_finite_component_eq_one]; rfl

end ArtinGaloisProofs.DeterminantRankOneFamily
