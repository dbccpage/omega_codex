import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.Statement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.IdeleNorms.LocalIdeleNorm
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.IdeleCharacters.LocalNorm
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.EmbeddingLemmas
noncomputable section
open scoped Classical Pointwise Topology
namespace ArtinAllFields.RankOneForms.ArtinReciprocity₂
open NumberField Function Filter WeilDeligneTheory.F
open WeilDeligneTheory (IdeleGroup₄ evI)
open ArtinAllFields.Cx (below locMap finiteAdeleEmbeddingMap ideleMap)
open ArtinAllFieldsProofs.Z (FinitePlaceType FiniteAdeles₆ locNorm)
variable {K K₁ F : Type} [Field K] [NumberField K] [Field K₁] [NumberField K₁] [Algebra K K₁] [Field F] [NumberField F]

def sg (w : FinitePlaceType K) : (w.adicCompletion K)ˣ →* (FiniteAdeles₆ K)ˣ := (MonoidHom.snd _ _).comp (atI w)
def co (w : FinitePlaceType K) (y : (FiniteAdeles₆ K)ˣ) : (w.adicCompletion K)ˣ := evI w (1, y)
theorem singleIdele_val_same (w : FinitePlaceType K) (b) : (sg w b).val w = b.1 := (isLocalIdeleAtFinitePlace_localIdele w b).2.1
theorem singleIdele_val_of_ne (w : FinitePlaceType K) (b) (w') (h : w' ≠ w) : (sg w b).val w' = 1 := (isLocalIdeleAtFinitePlace_localIdele w b).2.2 w' h
theorem sg_co_eq_self_of_supported_at {w : FinitePlaceType K} {y : (FiniteAdeles₆ K)ˣ} (h : ∀ w', w' ≠ w → y.val w' = 1) : sg w (co w y) = y :=
  congrArg Prod.snd (isLocalIdeleAtFinitePlace_unique (isLocalIdeleAtFinitePlace_localIdele w (co w y)) (a' := (1, y)) ⟨rfl, rfl, h⟩)

theorem mem_of_local {Z : Subgroup (FiniteAdeles₆ K)ˣ} (c : IsClosed (Z : Set (FiniteAdeles₆ K)ˣ)) {y} (h : ∀ w, sg w (co w y) ∈ Z) : y ∈ Z :=
  c.mem_of_tendsto (tends_prod ((1, y) : IdeleGroup₄ K)).snd_nhds (.of_forall fun _ => by rw [Prod.snd_prod]; exact prod_mem fun w _ => h w)

section
variable (e : K ≃+* F) (v : FinitePlaceType F)
abbrev dn : FinitePlaceType K := below e.toRingHom v
def lm : ((dn e v).adicCompletion K)ˣ →* (v.adicCompletion F)ˣ := Units.map (locMap e.toRingHom v)
def up : (FiniteAdeles₆ K)ˣ →* IdeleGroup₄ F := (MonoidHom.inr _ _).comp (ideleMap e.toRingHom)
theorem ev_up (y) : evI v (up e y) = lm e v (co _ y) := Units.ext rfl

theorem dn_bij : Bijective (dn e) := ⟨LeftInverse.injective (g := dn e.symm) fun v => congrArg (below · v) e.toRingHom_comp_symm_toRingHom, Cx.FieldEmbedding.exists_above _⟩

theorem up_surj (a : (FiniteAdeles₆ F)ˣ) : ∃ y, up e y = (1, a) := ⟨ideleMap e.symm.toRingHom a, Prod.ext rfl <| Units.ext <|
  congr($((Cx.finiteAdeleEmbeddingMap_comp e.symm.toRingHom e.toRingHom).symm.trans ((congrArg (fun i : F →+* F => finiteAdeleEmbeddingMap i) e.toRingHom_comp_symm_toRingHom).trans Cx.finiteAdeleEmbeddingMap_id)) a.1)⟩

theorem up_singleIdele (b) : up e (sg (dn e v) b) = atI v (lm e v b) := by
  refine isLocalIdeleAtFinitePlace_unique ⟨rfl, ?_, fun u n => ?_⟩ (isLocalIdeleAtFinitePlace_localIdele _ _)
  · exact congrArg (locMap e.toRingHom v) (singleIdele_val_same _ b)
  · exact (congrArg (locMap e.toRingHom u) (singleIdele_val_of_ne _ b _ ((dn_bij e).1.ne n))).trans (map_one _)

theorem lm_surj : Surjective (lm e v) := fun b =>
  let ⟨y, h⟩ := up_surj e (sg v b)
  ⟨co _ y, by rw [← ev_up, h]; exact Units.ext (singleIdele_val_same v b)⟩

theorem od_lm_eq_od (b) : od (lm e v b) = od b := by
  obtain ⟨m, -, h⟩ := Cx.FieldEmbedding.val_finiteAdeleEmbeddingMap e.toRingHom v
  have I (b) : od (lm e v b) = m * od b := by
    have : Valued.v (locMap e.toRingHom v ((sg _ b).val (dn e v))) = Valued.v ((sg _ b).val (dn e v)) ^ m := h (sg _ b).val
    rw [singleIdele_val_same, completion_valued_eq_exp_neg_ord₂ b, ← WithZero.exp_nsmul] at this
    exact completion_ord_eq_iff.2 (this.trans (congrArg _ (by simp)))
  obtain ⟨π, hπ⟩ := (lm_surj e v).exists.1 (ex_pi v)
  rw [I, Int.eq_one_of_mul_eq_one_right m.cast_nonneg ((I π).symm.trans hπ), one_mul]
end

variable {k L : CharactersWithLocalConditions.Fld} [NumberField k] [NumberField L] {e : K ≃+* k} {e₁ : K₁ ≃+* L} (hc : ∀ x, (e₁ (algebraMap K K₁ x)).1 = (e x).1)
include hc

theorem le_of : k ≤ L := fun x m => by simpa [hc] using (e₁ (algebraMap K K₁ (e.symm ⟨x, m⟩))).2

open WeilDeligneTheory (ptV placesOver₅ principalIdele₄) in
open ClassFieldsTheory.B in
theorem lm_norm {v : FinitePlaceType k} {u : FinitePlaceType L} (ov : u ∈ placesOver₅ (le_of hc) v) (o : ArtinAllFieldsProofs.Z.Over K K₁ (dn e₁ u) (dn e v)) (b : ((dn e₁ u).adicCompletion K₁)ˣ) :
    locMap e.toRingHom v (locNorm K K₁ (dn e₁ u) (dn e v) b.1) = (localNormAtPlace (le_of hc) v u (lm e₁ u b)).1 := by
  have h := le_of hc
  let 𝓕 := comap (algebraMap K₁ (FiniteAdeles₆ K₁)) (𝓝 (sg _ b).val)
  have : 𝓕.NeBot := comap_neBot fun _ m => DenseRange.mem_nhds ArtinSoluble.Z.K.Ad.denseRange_algebraMap m
  have T (Q : FinitePlaceType K₁) : Tendsto (algebraMap K₁ (Q.adicCompletion K₁)) 𝓕 (𝓝 ((sg _ b).val Q)) := ((ArtinSoluble.Z.K.Ad.continuous_ev Q).tendsto _).comp tendsto_comap
  have cl : Continuous (locMap e.toRingHom v) := by
    let _ := e.toRingHom.toAlgebra
    exact IsDedekindDomain.HeightOneSpectrum.Extension.adicCompletionSemialgHom_continuous K k (⟨v, rfl⟩ : (dn e v).Extension (𝓞 k))
  refine tendsto_nhds_unique (l := 𝓕) ((cl.tendsto _).comp ((ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs.headLocNorm_holds K K₁ _ _ o b.1).mono_left
    (le_inf (singleIdele_val_same _ b ▸ T (dn e₁ u)).le_comap (le_iInf₂ fun Q n => le_iInf fun _ => (singleIdele_val_of_ne _ b Q n ▸ T Q).le_comap)))) ?_
  rw [show (localNormAtPlace h v u (lm e₁ u b)).1 = (evI v (nI h (up e₁ (sg _ b)))).1 by rw [up_singleIdele, ideleNormMap_localIdele ov]; exact (singleIdele_val_same _ _).symm, finiteComponent_ideleNormMap, Units.coe_prod]
  let ν (u : FinitePlaceType L) : u.adicCompletion L → v.adicCompletion k := (ptV k v).nm (ptV L u)
  have hν {u} (m : u ∈ placesOver₅ h v) (x) : (localNormAtPlace h v u x).1 = ν u x.1 := coe_localUnitNorm m x
  refine (tendsto_finset_prod (f := fun u y => ν u (algebraMap L _ (e₁ y))) _ fun u m => ?_).congr' ?_
  · have c (x : (u.adicCompletion L)ˣ) : ContinuousAt (ν u) x.1 :=
      Units.isOpenEmbedding_val.continuousAt_iff.1 ((Units.continuous_val.comp continuous_localUnitNorm).congr (hν m)).continuousAt
    rw [hν m]
    exact (c _).tendsto.comp (((((ArtinSoluble.Z.K.Ad.continuous_ev u).comp (Cx.continuous_finiteAdeleEmbeddingMap e₁.toRingHom)).tendsto (sg _ b).val).comp tendsto_comap).congr
      fun y => congrArg (fun a : FiniteAdeles₆ L => a u) (Cx.finiteAdeleEmbeddingMap_algebraMap e₁.toRingHom y))
  filter_upwards [(T (dn e₁ u)).eventually_ne ((singleIdele_val_same _ b).trans_ne b.ne_zero)] with y ne
  have y0 := ne_zero_of_map ne
  have := (ideleNormMap_principal (h := h) (.mk0 (e₁ y) (by simpa)) (.mk0 (e (Algebra.norm K y)) (by simpa)) (by
    let _ := (IntermediateField.inclusion h).toRingHom.toAlgebra
    exact e.eq_symm_apply.1 (Algebra.norm_eq_of_equiv_equiv e e₁ (RingHom.ext fun x => Subtype.ext (hc x).symm) y))).1
  replace : (evI v (nI h (principalIdele₄ L (.mk0 (e₁ y) (by simpa))))).1 = algebraMap k _ (e (Algebra.norm K y)) := congrArg (fun a : (FiniteAdeles₆ k)ˣ => a.val v) (mul_inv_eq_one.1 this)
  rw [finiteComponent_ideleNormMap, Units.coe_prod, Finset.prod_congr rfl fun u m => hν m _] at this
  exact this.trans (congrArg (fun a : FiniteAdeles₆ k => a v) (Cx.finiteAdeleEmbeddingMap_algebraMap e.toRingHom _)).symm

theorem exists_res [IsGalois K K₁] : ∃ χ : CharactersWithLocalConditions.Gal k →* (K₁ ≃ₐ[K] K₁), Surjective χ ∧ ∀ g x, (e₁ (χ g x)).1 = g.1 (e₁ x).1 := by
  let _ := (L.val.toRingHom.comp e₁.toRingHom).toAlgebra
  let _ := (k.val.toRingHom.comp e.toRingHom).toAlgebra
  have : IsScalarTower K K₁ CharactersWithLocalConditions.Qb := .of_algebraMap_eq fun x => (hc x).symm
  have : Normal K CharactersWithLocalConditions.Qb := .tower_top_of_normal ℚ _ _
  let r : CharactersWithLocalConditions.Gal k →* (CharactersWithLocalConditions.Qb ≃ₐ[K] CharactersWithLocalConditions.Qb) := .mk' (fun g => .ofRingEquiv (f := g.1.toRingEquiv) fun x => CharactersWithLocalConditions.mem_Gal.1 g.2 _ (e x).2) fun _ _ => rfl
  exact ⟨(AlgEquiv.restrictNormalHom K₁).comp r, (AlgEquiv.restrictNormalHom_surjective CharactersWithLocalConditions.Qb).comp fun g =>
    ⟨⟨g.restrictScalars ℚ, CharactersWithLocalConditions.mem_Gal.2 (Subtype.forall'.2 (e.surjective.forall.2 g.commutes))⟩, rfl⟩, fun g => (r g).restrictNormal_commutes K₁⟩

end ArtinAllFields.RankOneForms.ArtinReciprocity₂
