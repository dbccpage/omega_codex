import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Descent.PullbackTrans
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.BaseChangeSquare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.GeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.MonomialSplitCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderBaseChangeStable
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReductionSteps
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.SmoothLevelSquare
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLoopBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialRelabel
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialSpecLocal
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialSplit
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialSplitFlat
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ComponentsAlongSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqLevels
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

abbrev fieldExtProj (T : MarkedTriple.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.baseChange L f).scheme ⟶ T.scheme :=
  pullback.fst T.structMap (specMapField T.base L f)

abbrev fieldExtStructMap (T : MarkedTriple.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.baseChange L f).scheme ⟶ Spec (CommRingCat.of L) :=
  pullback.snd T.structMap (specMapField T.base L f)

private theorem comap_inv_hom {A B : Scheme.{u}} (e : A ≅ B) (D : A.IdealSheafData) :
    (D.comap e.inv).comap e.hom = D := by
  rw [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id]
  simp

private theorem nonMonomialPart_eq {X : Scheme.{u}} {E : List X.IdealSheafData}
    {I M N : X.IdealSheafData} (hs : IsMonomialSplitting E I M N)
    (hu : ∀ M' N' : X.IdealSheafData, IsMonomialSplitting E I M' N' → M = M' ∧ N = N') :
    nonMonomialPart E I = N := by
  have hex : ∃ q : X.IdealSheafData × X.IdealSheafData, IsMonomialSplitting E I q.1 q.2 :=
    ⟨(M, N), hs⟩
  have hch : IsMonomialSplitting E I hex.choose.1 hex.choose.2 := hex.choose_spec
  have hNN := (hu _ _ hch).2
  unfold nonMonomialPart splitPair
  rw [dif_pos hex]
  exact hNN.symm

private theorem markedTriple_ext {k : Type u} [Field k] {A : Scheme.{u}}
    {p q : A ⟶ Spec (CommRingCat.of k)} {I J : A.IdealSheafData} {m n : ℕ}
    {E F : List A.IdealSheafData} (hp : p = q) (hI : I = J) (hm : m = n) (hE : E = F) :
    MarkedTriple.mk k A p I m E = MarkedTriple.mk k A q J n F := by
  subst hp; subst hI; subst hm; subst hE; rfl

private theorem isPullbackSeq_congr_triple (F : Principalization.{u}) (B : MarkedTriple.{u})
    {W U : MarkedTriple.{u}} (h : W = U) (g : W.scheme ⟶ B.scheme) (g' : U.scheme ⟶ B.scheme)
    (hg : HEq g g')
    (hh : IsPullbackSeq g (F W).toBlowupSeq (F B).toBlowupSeq) :
    IsPullbackSeq g' (F U).toBlowupSeq (F B).toBlowupSeq := by
  subst h
  have hgg := eq_of_heq hg
  subst hgg
  exact hh

theorem schemeDim_congr_iso {A B : Scheme.{u}} (e : A ≅ B) : schemeDim A = schemeDim B := by
  have hh := (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).isHomeomorph
  rw [schemeDim_eq, schemeDim_eq]
  congr 1
  exact hh.topologicalKrullDim_eq

theorem valid_of_iso_comap {k : Type u} [Field k] {A B : Scheme.{u}} (e : A ≅ B)
    (s : B ⟶ Spec (CommRingCat.of k)) (J : B.IdealSheafData) (m : ℕ)
    (E : List B.IdealSheafData)
    (h : (MarkedTriple.mk k B s J m E).Valid) :
    (MarkedTriple.mk k A (e.hom ≫ s) (J.comap e.hom) m
      (E.map (fun D : B.IdealSheafData => D.comap e.hom))).Valid := by
  have hsm : AlgebraicGeometry.Smooth s := h.smooth
  have hqc : AlgebraicGeometry.QuasiCompact s := h.quasiCompact
  exact
    { charZero := h.charZero
      locallyOfFiniteType := inferInstance
      nonzeroOnComponents := nonzeroOnComponents_comap_of_iso e J h.nonzeroOnComponents
      one_le_mult := h.one_le_mult
      quasiCompact := inferInstance
      smooth := inferInstance
      snc := seq_lemma10 s e E h.snc }

theorem orderBaseChangeStable_levelSquare {T : MarkedTriple.{u}} (hT : T.Valid)
    {Y : Scheme.{u}} {g : Y ⟶ T.scheme} (hg : OrderBaseChangeStable T g)
    (S : LevelSquare T g) :
    OrderBaseChangeStable S.triple S.left := by
  intro B b pB IB EB hvalid hbp Q a b' hpb A y
  refine hg B (b ≫ S.bottom) pB IB EB ?_ ?_ Q a (b' ≫ S.top) ?_ A y
  · exact
      { charZero := hvalid.charZero
        locallyOfFiniteType := hvalid.locallyOfFiniteType
        nonzeroOnComponents := hvalid.nonzeroOnComponents
        one_le_mult := hT.one_le_mult
        quasiCompact := hvalid.quasiCompact
        smooth := hvalid.smooth
        snc := hvalid.snc }
  · rw [Category.assoc, S.bottom_structMap]
    exact hbp
  · exact hpb.paste_vert S.isPullback

theorem nonMonomialBaseChange_of_flat (hG : GeomInputs.{u}) (T : MarkedTriple.{u})
    {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g] (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) :
    NonMonomialBaseChange T g k' q := by
  intro S E hE hV
  have : AlgebraicGeometry.Flat S.left := S.flat_left
  obtain ⟨M, N, hMN⟩ := hG.splitting_exists S.triple S.valid
  have hu1 : ∀ M' N' : S.baseScheme.IdealSheafData,
      IsMonomialSplitting S.boundary S.ideal M' N' → M = M' ∧ N = N' :=
    fun M' N' h' => hG.splitting_unique S.triple S.valid M N M' N' hMN h'
  have h1 := isMonomialSplitting_comap_of_flat S.left hMN
  have hMNcomap : IsMonomialSplitting E (S.ideal.comap S.left) (M.comap S.left)
      (N.comap S.left) := (isMonomialSplitting_congr hE _ _ _).1 h1
  have hu2 : ∀ M' N' : S.topScheme.IdealSheafData,
      IsMonomialSplitting E (S.ideal.comap S.left) M' N' →
        M.comap S.left = M' ∧ N.comap S.left = N' :=
    fun M' N' h' => hG.splitting_unique (S.upTriple k' q E) hV (M.comap S.left)
      (N.comap S.left) M' N' hMNcomap h'
  rw [nonMonomialPart_eq hMNcomap hu2, nonMonomialPart_eq hMN hu1]

theorem monomialBodyBaseChange_of_flat (hG : GeomInputs.{u}) (τ : IsoInvariance.{u})
    (T : MarkedTriple.{u}) (hT : T.Valid) {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    [AlgebraicGeometry.Flat g] (hg : OrderBaseChangeStable T g) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) :
    MonomialBodyBaseChange τ T g k' q := by
  intro S hSm E hE hSm'
  have : AlgebraicGeometry.Flat S.left := S.flat_left
  exact monomialPrincipalization_isPullbackSeq_of_flat hG.monomialInputs τ S.triple S.topScheme k'
    (S.top ≫ q) S.left E hSm hE.symm hSm'
    (fun B b pB hbp IB EB hv Q a b' hpb A z =>
      orderBaseChangeStable_levelSquare hT hg S B b pB IB EB hv hbp Q a b' hpb A z)

namespace LevelSquare

theorem isPullback_outer_fieldExt {T : MarkedTriple.{u}} {L : Type u} [Field L]
    {f : T.base →+* L} (S : LevelSquare T (fieldExtProj T L f)) :
    IsPullback S.left (S.top ≫ fieldExtStructMap T L f) S.structMap (specMapField T.base L f) := by
  have h := S.isPullback.paste_vert
    (IsPullback.of_hasPullback T.structMap (specMapField T.base L f))
  rw [S.bottom_structMap] at h
  exact h

end LevelSquare

theorem ruleBaseChange_of_fieldExt (hG : GeomInputs.{u}) (n : ℕ)
    (F Faux : Principalization.{u}) (hF : IsOrderRedSpec (fun d => d ≤ n) F Faux)
    (T : MarkedTriple.{u}) (hT : T.Valid) (hdim : T.dim ≤ n) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) :
    RuleBaseChange F n T (fieldExtProj T L f) L (fieldExtStructMap T L f) := by
  intro S hord E hE hV hd
  have hgstable : OrderBaseChangeStable T (fieldExtProj T L f) :=
    orderBaseChangeStable_baseChange hG T hT L f
  have hsq : IsPullback S.left (S.top ≫ fieldExtStructMap T L f) S.structMap
      (specMapField T.base L f) := LevelSquare.isPullback_outer_fieldExt S
  obtain ⟨e, hfst, hsnd⟩ :
      ∃ e : S.topScheme ≅ pullback S.structMap (specMapField T.base L f),
        e.hom ≫ pullback.fst S.structMap (specMapField T.base L f) = S.left ∧
          e.hom ≫ pullback.snd S.structMap (specMapField T.base L f) =
            S.top ≫ fieldExtStructMap T L f :=
    ⟨hsq.isoPullback, hsq.isoPullback_hom_fst, hsq.isoPullback_hom_snd⟩
  have hinvfst : e.inv ≫ S.left = pullback.fst S.structMap (specMapField T.base L f) := by
    rw [← hfst, Iso.inv_hom_id_assoc]
  have hinvsnd : e.inv ≫ (S.top ≫ fieldExtStructMap T L f) =
      pullback.snd S.structMap (specMapField T.base L f) := by
    rw [← hsnd, Iso.inv_hom_id_assoc]
  have h2gen : ∀ A : S.baseScheme.IdealSheafData,
      (A.comap S.left).comap e.inv =
        A.comap (pullback.fst S.structMap (specMapField T.base L f)) := by
    intro A
    have h : (A.comap S.left).comap e.inv = A.comap (e.inv ≫ S.left) := by simp
    rw [h, hinvfst]
  have hideal : (S.ideal.comap (pullback.fst S.structMap (specMapField T.base L f))).comap e.hom
      = S.ideal.comap S.left := by
    have h : (S.ideal.comap (pullback.fst S.structMap (specMapField T.base L f))).comap e.hom
        = S.ideal.comap (e.hom ≫ pullback.fst S.structMap (specMapField T.base L f)) := by simp
    rw [h, hfst]
  have hmapinv : ∀ l : List S.baseScheme.IdealSheafData,
      List.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv)
          (List.map (fun D : S.baseScheme.IdealSheafData => D.comap S.left) l)
        = List.map (fun D : S.baseScheme.IdealSheafData =>
            D.comap (pullback.fst S.structMap (specMapField T.base L f))) l := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, ih, h2gen a]
  have hmapback : ∀ l : List S.topScheme.IdealSheafData,
      List.map (fun D : (pullback S.structMap (specMapField T.base L f)).IdealSheafData =>
          D.comap e.hom) (List.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv) l)
        = l := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, ih, comap_inv_hom e a]
  have hdimS : S.triple.dim ≤ n := le_trans S.dim_le hdim
  have hOBS : S.triple.OrderBounded := (MarkedTriple.orderBounded_iff _).mpr hord
  have hBE : MarkedTriple.BoundaryEquiv (S.triple.baseChange L f).boundary
      (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv)) := by
    have h := MarkedTriple.BoundaryEquiv.map (fun D => D.comap e.inv) (by simp) hE
    rw [hmapinv] at h
    exact h
  have h0 := valid_of_iso_comap (k := L) e.symm (S.top ≫ fieldExtStructMap T L f)
    (S.ideal.comap S.left) S.mult E hV
  simp only [Iso.symm_hom] at h0
  rw [hinvsnd, h2gen S.ideal] at h0
  have hval' : ((S.triple.baseChange L f).withBoundary
      (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv))).Valid := h0
  have hdim' : ((S.triple.baseChange L f).withBoundary
      (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv))).dim ≤ n := by
    have hde : schemeDim S.topScheme = schemeDim (pullback S.structMap (specMapField T.base L f)) :=
      schemeDim_congr_iso e
    show schemeDim (pullback S.structMap (specMapField T.base L f)) ≤ n
    rw [← hde]
    exact hd
  have hOB'fun : ∀ y : ↥(pullback S.structMap (specMapField T.base L f)),
      orderAt (S.ideal.comap (pullback.fst S.structMap (specMapField T.base L f))) y
        ≤ (S.mult : ℕ∞) := by
    intro y
    have hy := S.orderAt_comap_left_le hT hgstable hord (e.inv y)
    have h3 : orderAt ((S.ideal.comap S.left).comap e.symm.hom) y
        = orderAt (S.ideal.comap S.left) (e.symm.hom y) :=
      orderAt_comap_of_isOpenImmersion e.symm.hom _ y
    simp only [Iso.symm_hom] at h3
    rw [h2gen S.ideal] at h3
    rw [h3]
    exact hy
  have hOB' : ((S.triple.baseChange L f).withBoundary
      (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv))).OrderBounded :=
    (MarkedTriple.orderBounded_iff _).mpr hOB'fun
  have hpull := hF.base_change S.triple S.valid hdimS hOBS L f
    (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv)) hBE hval' hdim' hOB'
  have htri : ((((S.triple.baseChange L f).withBoundary
        (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv))).pullbackAlong
        S.topScheme (S.top ≫ fieldExtStructMap T L f) e.hom).withBoundary E)
      = S.upTriple L (fieldExtStructMap T L f) E :=
    markedTriple_ext rfl hideal rfl rfl
  have hBE2 : MarkedTriple.BoundaryEquiv
      ((((S.triple.baseChange L f).withBoundary
        (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv))).pullbackAlong
        S.topScheme (S.top ≫ fieldExtStructMap T L f) e.hom)).boundary E := by
    show MarkedTriple.BoundaryEquiv
      (List.map (fun D : (pullback S.structMap (specMapField T.base L f)).IdealSheafData =>
        D.comap e.hom) (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv))) E
    rw [hmapback]
    exact MarkedTriple.BoundaryEquiv.refl E
  have hval2 : (((((S.triple.baseChange L f).withBoundary
        (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv))).pullbackAlong
        S.topScheme (S.top ≫ fieldExtStructMap T L f) e.hom)).withBoundary E).Valid := by
    rw [htri]
    exact hV
  have hdim2 : (((((S.triple.baseChange L f).withBoundary
        (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv))).pullbackAlong
        S.topScheme (S.top ≫ fieldExtStructMap T L f) e.hom)).withBoundary E).dim ≤ n := hd
  have hOB2 : (((((S.triple.baseChange L f).withBoundary
        (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv))).pullbackAlong
        S.topScheme (S.top ≫ fieldExtStructMap T L f) e.hom)).withBoundary E).OrderBounded := by
    rw [htri]
    exact (MarkedTriple.orderBounded_iff _).mpr
      (fun y => S.orderAt_comap_left_le hT hgstable hord y)
  have hsmE : AlgebraicGeometry.Smooth e.hom := inferInstance
  have hsjE : AlgebraicGeometry.Surjective e.hom := inferInstance
  have hstrict := @IsOrderRedSpec.smooth_pullback_strict (fun d => d ≤ n) F Faux hF
    ((S.triple.baseChange L f).withBoundary
      (E.map (fun D : S.topScheme.IdealSheafData => D.comap e.inv)))
    hval' hdim' hOB' S.topScheme (S.top ≫ fieldExtStructMap T L f) e.hom hsmE hsjE hsnd E hBE2
    hval2 hdim2 hOB2
  have hres := hpull.comp_strictPullback hstrict
  rw [hfst] at hres
  exact isPullbackSeq_congr_triple F S.triple htri S.left S.left HEq.rfl hres

theorem baseChangeHyp_of_fieldExt (hG : GeomInputs.{u}) (τ : IsoInvariance.{u}) (n : ℕ)
    (F Faux : Principalization.{u}) (hF : IsOrderRedSpec (fun d => d ≤ n) F Faux)
    (T : MarkedTriple.{u}) (hT : T.Valid) (hdim : T.dim ≤ n) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) :
    BaseChangeHyp τ F n T (fieldExtProj T L f) L (fieldExtStructMap T L f) := by
  have hflat : AlgebraicGeometry.Flat (fieldExtProj T L f) :=
    inferInstanceAs
      (AlgebraicGeometry.Flat (pullback.fst T.structMap (specMapField T.base L f)))
  exact ⟨ruleBaseChange_of_fieldExt hG n F Faux hF T hT hdim L f, hflat,
    monomialBodyBaseChange_of_flat hG τ T hT (fieldExtProj T L f)
      (orderBaseChangeStable_baseChange hG T hT L f) L (fieldExtStructMap T L f),
    nonMonomialBaseChange_of_flat hG T (fieldExtProj T L f) L (fieldExtStructMap T L f),
    orderBaseChangeStable_baseChange hG T hT L f⟩

end Hironaka

end
