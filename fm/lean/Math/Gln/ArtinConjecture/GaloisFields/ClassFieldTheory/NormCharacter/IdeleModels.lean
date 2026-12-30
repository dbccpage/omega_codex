import Gln.ArtinConjecture.GaloisFields.Statements.WeilRepresentation.SplittingCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.IdeleNorm

open NumberField IsDedekindDomain ArtinGalois.AutZ
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace ArtinGaloisProofs.CharacterNormComposite

variable {K : Type} [Field K] [NumberField K]

def pI (v : InfinitePlace K) : RamanujanSelberg.Ad K →+* v.Completion where
  toFun z := z.1 v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def pF : RamanujanSelberg.Ad K →+* FiniteAdeles₇ K where
  toFun z := z.2
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem continuous_infinitePlaceProjection (v : InfinitePlace K) : Continuous (pI (K := K) v) :=
  (continuous_apply v).comp continuous_fst

theorem continuous_finiteProjection₂ : Continuous (pF (K := K)) := continuous_snd

def toI (K : Type) [Field K] [NumberField K] : (RamanujanSelberg.Ad K)ˣ →* AutomorphicRepresentationsGL.IdeleGroup₃ K :=
  ((MonoidHom.pi fun w : AutomorphicRepresentationsGL.RP K => Units.map
      ((InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2).comp (pI w.1)).toMonoidHom).prod
    (MonoidHom.pi fun w : AutomorphicRepresentationsGL.CP K => Units.map
      ((InfinitePlace.Completion.extensionEmbedding w.1).comp (pI w.1)).toMonoidHom)).prod
    (Units.map (pF (K := K)).toMonoidHom)

theorem continuous_toIdeleModel : Continuous (toI K) := by
  refine Continuous.prodMk (Continuous.prodMk (continuous_pi fun w => Continuous.units_map _ ?_)
    (continuous_pi fun w => Continuous.units_map _ ?_)) (Continuous.units_map _ continuous_finiteProjection₂)
  · exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal w.2).continuous.comp (continuous_infinitePlaceProjection w.1)
  · exact (InfinitePlace.Completion.isometry_extensionEmbedding w.1).continuous.comp (continuous_infinitePlaceProjection w.1)

def ideleModelToAdele (K : Type) [Field K] [NumberField K] : AutomorphicRepresentationsGL.IdeleGroup₃ K →* RamanujanSelberg.Ad K where
  toFun x := ((fun v : InfinitePlace K => if h : v.IsReal then
      (InfinitePlace.Completion.isometryEquivRealOfIsReal h).symm (x.1.1 ⟨v, h⟩ : ℝ)
    else (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (InfinitePlace.not_isReal_iff_isComplex.1 h)).symm
      (x.1.2 ⟨v, InfinitePlace.not_isReal_iff_isComplex.1 h⟩ : ℂ)), x.2.val)
  map_one' := by
    refine Prod.ext (funext fun v => ?_) rfl
    show dite _ _ _ = _
    split_ifs with h
    · exact map_one (InfinitePlace.Completion.ringEquivRealOfIsReal h).symm
    · exact map_one (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (InfinitePlace.not_isReal_iff_isComplex.1 h)).symm
  map_mul' x y := by
    refine Prod.ext (funext fun v => ?_) rfl
    show dite v.IsReal _ _ = (dite v.IsReal _ _ : v.Completion) * (dite v.IsReal _ _ : v.Completion)
    split_ifs with h
    · exact map_mul (InfinitePlace.Completion.ringEquivRealOfIsReal h).symm _ _
    · exact map_mul (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (InfinitePlace.not_isReal_iff_isComplex.1 h)).symm _ _

def ofI (K : Type) [Field K] [NumberField K] : AutomorphicRepresentationsGL.IdeleGroup₃ K →* (RamanujanSelberg.Ad K)ˣ := (ideleModelToAdele K).toHomUnits

theorem continuous_ideleModelToAdele : Continuous (ideleModelToAdele K) := by
  refine Continuous.prodMk (continuous_pi fun v => ?_) (Units.continuous_val.comp continuous_snd)
  by_cases h : v.IsReal
  · simp only [dif_pos h]
    exact (InfinitePlace.Completion.isometryEquivRealOfIsReal h).symm.continuous.comp
      (Units.continuous_val.comp ((continuous_apply _).comp continuous_fst.fst))
  · simp only [dif_neg h]
    exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (InfinitePlace.not_isReal_iff_isComplex.1 h)).symm.continuous.comp
      (Units.continuous_val.comp ((continuous_apply _).comp continuous_fst.snd))

theorem continuous_ofIdeleModel : Continuous (ofI K) :=
  Units.continuous_iff.2 ⟨continuous_ideleModelToAdele, continuous_ideleModelToAdele.comp continuous_inv⟩

theorem ofIdeleModel_toIdeleModel (z : (RamanujanSelberg.Ad K)ˣ) : ofI K (toI K z) = z := by
  refine Units.ext (Prod.ext (funext fun v => ?_) rfl)
  show dite _ _ _ = _
  split_ifs with h
  · exact (InfinitePlace.Completion.ringEquivRealOfIsReal h).symm_apply_apply _
  · exact (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (InfinitePlace.not_isReal_iff_isComplex.1 h)).symm_apply_apply _

theorem toIdeleModel_ofIdeleModel (x : AutomorphicRepresentationsGL.IdeleGroup₃ K) : toI K (ofI K x) = x := by
  refine Prod.ext (Prod.ext (funext fun w => Units.ext ?_) (funext fun w => Units.ext ?_)) (Units.ext rfl)
  · show InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 ((ideleModelToAdele K x).1 w.1) = _
    rw [show (ideleModelToAdele K x).1 w.1 = dite _ _ _ from rfl, dif_pos w.2]
    exact (InfinitePlace.Completion.ringEquivRealOfIsReal w.2).apply_symm_apply _
  · show InfinitePlace.Completion.extensionEmbedding w.1 ((ideleModelToAdele K x).1 w.1) = _
    rw [show (ideleModelToAdele K x).1 w.1 = dite _ _ _ from rfl, dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 w.2)]
    exact (InfinitePlace.Completion.ringEquivComplexOfIsComplex w.2).apply_symm_apply _

theorem toIdeleModel_injective : Function.Injective (toI K) := Function.LeftInverse.injective ofIdeleModel_toIdeleModel

theorem toIdeleModel_algebraMap (a : Kˣ) :
    toI K (Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom a) = AutomorphicRepresentationsGL.principalIdele₂ K a := by
  refine Prod.ext (Prod.ext (funext fun w => Units.ext ?_) (funext fun w => Units.ext ?_)) (Units.ext rfl)
  · show InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 _ = _
    exact (InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe w.2 _).trans rfl
  · show InfinitePlace.Completion.extensionEmbedding w.1 _ = _
    exact (InfinitePlace.Completion.extensionEmbedding_coe _ _).trans rfl

theorem toIdeleModel_ofInfinite_snd (u : (InfiniteAdeles₂ K)ˣ) : (toI K (ofInf u)).2 = 1 := Units.ext rfl

theorem exists_ofIdeleModel_eq_ofInfinite (x : AutomorphicRepresentationsGL.IdeleGroup₃ K) (h : x.2 = 1) : ∃ u : (InfiniteAdeles₂ K)ˣ, ofI K x = ofInf u := by
  refine ⟨Units.map (MonoidHom.fst (InfiniteAdeles₂ K) (FiniteAdeles₇ K)) (ofI K x), Units.ext (Prod.ext rfl ?_)⟩
  show (ideleModelToAdele K x).2 = 1
  exact congrArg Units.val h

def evA (v : InfinitePlace K) : InfiniteAdeles₂ K →+* v.Completion where
  toFun z := z v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def infiniteAdeleEmbedding (σ : Emb K) : InfiniteAdeles₂ K →+* ℂ :=
  (if σ = (InfinitePlace.mk σ).embedding then RingHom.id ℂ else starRingEnd ℂ).comp
    ((InfinitePlace.Completion.extensionEmbedding (InfinitePlace.mk σ)).comp
      (evA (InfinitePlace.mk σ)))

theorem infiniteAdeleEmbedding_apply_of_mk_eq (σ : Emb K) (v : InfinitePlace K) (h : InfinitePlace.mk σ = v) (a : InfiniteAdeles₂ K) :
    infiniteAdeleEmbedding σ a = (if σ = v.embedding then RingHom.id ℂ else starRingEnd ℂ)
      (InfinitePlace.Completion.extensionEmbedding v (a v)) := by
  subst h; rfl

theorem continuous_infiniteAdeleEmbedding (σ : Emb K) : Continuous (infiniteAdeleEmbedding σ) := by
  have h := (InfinitePlace.Completion.isometry_extensionEmbedding (InfinitePlace.mk σ)).continuous.comp
    (continuous_apply (A := fun v : InfinitePlace K => v.Completion) (InfinitePlace.mk σ))
  by_cases e : σ = (InfinitePlace.mk σ).embedding
  · simp only [infiniteAdeleEmbedding, if_pos e]; exact h
  · simp only [infiniteAdeleEmbedding, if_neg e]; exact Complex.continuous_conj.comp h

theorem infiniteAdeleEmbedding_algebraMap (σ : Emb K) (x : K) : infiniteAdeleEmbedding σ (algebraMap K (InfiniteAdeles₂ K) x) = σ x := by
  have hx : InfinitePlace.Completion.extensionEmbedding (InfinitePlace.mk σ)
      (algebraMap K (InfiniteAdeles₂ K) x (InfinitePlace.mk σ)) = (InfinitePlace.mk σ).embedding x :=
    (InfinitePlace.Completion.extensionEmbedding_coe _ _).trans rfl
  by_cases e : σ = (InfinitePlace.mk σ).embedding
  · simp only [infiniteAdeleEmbedding, if_pos e]
    exact hx.trans (RingHom.congr_fun e.symm x)
  · simp only [infiniteAdeleEmbedding, if_neg e]
    have e' : ComplexEmbedding.conjugate σ = (InfinitePlace.mk σ).embedding :=
      (InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding (InfinitePlace.mk σ))).elim
        (fun h => absurd h.symm e) fun h => RingHom.ext fun a => by
          have := congrArg (starRingEnd ℂ) (RingHom.congr_fun h a)
          rw [ComplexEmbedding.conjugate_coe_eq, Complex.conj_conj] at this
          rw [ComplexEmbedding.conjugate_coe_eq, this]
    show starRingEnd ℂ (InfinitePlace.Completion.extensionEmbedding (InfinitePlace.mk σ)
      (algebraMap K (InfiniteAdeles₂ K) x (InfinitePlace.mk σ))) = σ x
    rw [hx, ← e', ComplexEmbedding.conjugate_coe_eq, Complex.conj_conj]

theorem infiniteExtension_infiniteAdeleEmbedding : InfExt (infiniteAdeleEmbedding (K := K)) := fun σ => ⟨continuous_infiniteAdeleEmbedding σ, infiniteAdeleEmbedding_algebraMap σ⟩

theorem infExt_eq {e : Emb K → InfiniteAdeles₂ K →+* ℂ} (he : InfExt e) (σ : Emb K) : e σ = infiniteAdeleEmbedding σ :=
  RingHom.ext fun z => (congrFun ((InfiniteAdeleRing.denseRange_algebraMap K).equalizer (he σ).1
    (continuous_infiniteAdeleEmbedding σ) (funext fun x => ((he σ).2 x).trans (infiniteAdeleEmbedding_algebraMap σ x).symm)) z)

theorem embeddingComponent_toIdeleModel (z : (RamanujanSelberg.Ad K)ˣ) (σ : Emb K) : (AutomorphicRepresentationsGL.embeddingComponent (toI K z) σ : ℂ) = infiniteAdeleEmbedding σ (z : RamanujanSelberg.Ad K).1 := by
  rcases AutomorphicRepresentationsGL.emb_tri σ with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [AutomorphicRepresentationsGL.embeddingComponent_real, infiniteAdeleEmbedding_apply_of_mk_eq _ w.1 (InfinitePlace.mk_embedding _), if_pos rfl]
    exact InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply w.2 _
  · rw [AutomorphicRepresentationsGL.embeddingComponent_complex, infiniteAdeleEmbedding_apply_of_mk_eq _ w.1 (InfinitePlace.mk_embedding _), if_pos rfl]
    rfl
  · rw [AutomorphicRepresentationsGL.embeddingComponent_complex_conj, infiniteAdeleEmbedding_apply_of_mk_eq _ w.1 ((AutomorphicRepresentationsGL.mk_embeddingConj _).trans (InfinitePlace.mk_embedding _)), if_neg (AutomorphicRepresentationsGL.embeddingConj_complex_ne w)]
    rfl

theorem embeddingComponent_ofInfinite {e : Emb K → InfiniteAdeles₂ K →+* ℂ} (he : InfExt e) (u : (InfiniteAdeles₂ K)ˣ) (σ : Emb K) :
    e σ u = (AutomorphicRepresentationsGL.embeddingComponent (toI K (ofInf u)) σ : ℂ) := by
  rw [embeddingComponent_toIdeleModel, infExt_eq he]; rfl

theorem toIdeleModel_localIdele (w : RamanujanSelberg.Pl K) (y : (w.adicCompletion K)ˣ) : toI K (locId w y) = AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y := by
  let z0 : RamanujanSelberg.Ad K := ((0 : InfiniteAdeles₂ K), RestrictedProduct.single
      (fun u : RamanujanSelberg.Pl K => u.adicCompletionIntegers K) w ((y : w.adicCompletion K) - 1))
  have hv : ((locId w y : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K) = 1 + z0 := by
    unfold ArtinGalois.AutZ.locId
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]
    simp [RamanujanSelberg.finitePlaceEmbedding, RamanujanSelberg.emb, RamanujanSelberg.blockScalarDiagonal, z0]
    show ((0 : InfiniteAdeles₂ K), RestrictedProduct.single _ w _) - ((0 : InfiniteAdeles₂ K), RestrictedProduct.single _ w _) = _
    exact Prod.ext (sub_self _) (RestrictedProduct.single_sub _ _ _ _).symm
  refine Prod.ext ?_ (Units.ext (AutomorphicRepresentationsGL.ext_ev fun v => ?_))
  · refine Prod.ext (funext fun u => Units.ext ?_) (funext fun u => Units.ext ?_)
    · show InfinitePlace.Completion.extensionEmbeddingOfIsReal u.2
        (pI u.1 ((locId w y : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K)) = 1
      rw [hv, map_add, map_one]
      simp [pI]
      rfl
    · show InfinitePlace.Completion.extensionEmbedding u.1
        (pI u.1 ((locId w y : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K)) = 1
      rw [hv, map_add, map_one]
      simp [pI]
      rfl
  · show AutomorphicRepresentationsGL.ev v (pF ((locId w y : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K)) = AutomorphicRepresentationsGL.ev v (AutomorphicRepresentationsGL.upd w 1 y.val)
    rw [hv, map_add, map_one, map_add, map_one]
    by_cases h : v = w
    · subst h
      rw [AutomorphicRepresentationsGL.ev_update_self]
      show 1 + RestrictedProduct.single (fun u : RamanujanSelberg.Pl K => u.adicCompletionIntegers K) v _ v = _
      rw [RestrictedProduct.single_eq_same]
      ring
    · rw [AutomorphicRepresentationsGL.ev_update_ne h]
      show 1 + RestrictedProduct.single (fun u : RamanujanSelberg.Pl K => u.adicCompletionIntegers K) w _ v = _
      rw [RestrictedProduct.single_eq_of_ne _ _ h, add_zero]
      rfl

end ArtinGaloisProofs.CharacterNormComposite
