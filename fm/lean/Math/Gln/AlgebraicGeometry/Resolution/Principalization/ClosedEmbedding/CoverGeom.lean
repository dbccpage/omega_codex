import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.StrictTransform
import Gln.AlgebraicGeometry.Resolution.Coordinates.ChartGeom
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.ForMathlib.OpensCoprod
import Gln.AlgebraicGeometry.Resolution.ForMathlib.SchemeLemmas
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace MaxContactBody

namespace CoverData

variable {T : MarkedTriple.{u}}

abbrev piece (D : CoverData T) (i : D.idx) : Scheme.{u} := (D.opens i).toScheme

abbrev summandι (D : CoverData T) (i : D.idx) : D.piece i ⟶ D.total :=
  Sigma.ι (fun j : D.idx => (D.opens j).toScheme) i

theorem isOpenImmersion_summandι (D : CoverData T) (i : D.idx) :
    IsOpenImmersion (D.summandι i) := by
  show IsOpenImmersion (Sigma.ι (fun j : D.idx => (D.opens j).toScheme) i)
  infer_instance

instance instIsOpenImmersionSummandι (D : CoverData T) (i : D.idx) :
    IsOpenImmersion (D.summandι i) :=
  isOpenImmersion_summandι D i

theorem isClosedImmersion_summandι (D : CoverData T) (i : D.idx) :
    IsClosedImmersion (D.summandι i) := by
  show IsClosedImmersion (Sigma.ι (fun j : D.idx => (D.opens j).toScheme) i)
  infer_instance

instance instIsClosedImmersionSummandι (D : CoverData T) (i : D.idx) :
    IsClosedImmersion (D.summandι i) :=
  isClosedImmersion_summandι D i

theorem quasiCompact_summandι (D : CoverData T) (i : D.idx) :
    QuasiCompact (D.summandι i) := by
  show QuasiCompact (Sigma.ι (fun j : D.idx => (D.opens j).toScheme) i)
  infer_instance

instance instQuasiCompactSummandι (D : CoverData T) (i : D.idx) :
    QuasiCompact (D.summandι i) :=
  quasiCompact_summandι D i

theorem summandι_comp_totalMap (D : CoverData T) (i : D.idx) :
    D.summandι i ≫ D.totalMap = (D.opens i).ι := by
  exact sigmaι_opensCoprodDesc T.scheme D.opens i

theorem summandι_comp_totalMap_assoc (D : CoverData T) (i : D.idx) {Z : Scheme.{u}}
    (h : T.scheme ⟶ Z) :
    D.summandι i ≫ D.totalMap ≫ h = (D.opens i).ι ≫ h := by
  exact sigmaι_opensCoprodDesc_assoc T.scheme D.opens i h

theorem totalMap_summandι_mem (D : CoverData T) (i : D.idx) (y : D.piece i) :
    D.totalMap.base ((D.summandι i).base y) ∈ D.opens i := by
  have hmem : D.totalMap.base ((D.summandι i).base y) ∈ Set.range (D.opens i).ι.base := by
    rw [← summandι_comp_totalMap D i]
    exact ⟨y, rfl⟩
  rw [Scheme.Opens.range_ι] at hmem
  exact hmem

private theorem comap_imageIdeal_summandι (D : CoverData T) (i : D.idx) :
    (imageIdeal (D.summandι i) (D.localIdeal i)).comap (D.summandι i) = D.localIdeal i :=
  Hironaka.comap_ker_subschemeι_comp (D.localIdeal i) (D.summandι i)

private theorem imageIdeal_eq_ker {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    (I : X.IdealSheafData) : imageIdeal f I = Scheme.Hom.ker (I.subschemeι ≫ f) := rfl

private theorem subsingleton_sections_bot (Z : Scheme.{u}) :
    Subsingleton ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens))) := by
  have ht : CategoryTheory.Limits.IsTerminal (Z.presheaf.obj (Opposite.op (⊥ : Z.Opens))) :=
    TopCat.Sheaf.isTerminalOfEmpty Z.sheaf
  refine ⟨fun a b => ?_⟩
  have h := ht.hom_ext
    (CommRingCat.ofHom (RingHom.fst ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))
      ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))))
    (CommRingCat.ofHom (RingHom.snd ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))
      ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))))
  exact congrArg (fun m => (CommRingCat.Hom.hom m) (a, b)) h

private theorem ideal_ker_eq_top_of_disjoint {Y Z : Scheme.{u}} (g : Z ⟶ Y) [QuasiCompact g]
    (U : Y.affineOpens) (hdisj : ∀ z : ↥Z, g.base z ∉ (U.1 : Set ↥Y)) :
    (Scheme.Hom.ker g).ideal U = ⊤ := by
  have hempty : g ⁻¹ᵁ U.1 = ⊥ := by
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_bot]
    refine Set.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    exact hdisj z hz
  have hsub : Subsingleton ↥(Z.presheaf.obj (Opposite.op (g ⁻¹ᵁ U.1))) := by
    rw [hempty]
    exact subsingleton_sections_bot Z
  rw [Scheme.Hom.ker_apply]
  refine (Ideal.eq_top_iff_one _).mpr ?_
  rw [RingHom.mem_ker, map_one]
  exact Subsingleton.elim _ _

private theorem ideal_imageIdeal_eq_top_of_ne (D : CoverData T) {i j : D.idx} (hij : j ≠ i)
    (W : D.total.Opens) (hW : IsAffineOpen W)
    (hsub : ∀ y ∈ (W : Set ↥D.total), y ∈ Set.range (D.summandι i).base) :
    (imageIdeal (D.summandι j) (D.localIdeal j)).ideal ⟨W, hW⟩ = ⊤ := by
  rw [imageIdeal_eq_ker]
  refine ideal_ker_eq_top_of_disjoint ((D.localIdeal j).subschemeι ≫ D.summandι j) ⟨W, hW⟩ ?_
  intro z hz
  obtain ⟨v, hv⟩ := hsub _ hz
  have hcomp : ((D.localIdeal j).subschemeι ≫ D.summandι j).base z
      = (D.summandι j).base ((D.localIdeal j).subschemeι.base z) := rfl
  exact sigmaι_base_ne (fun t : D.idx => (D.opens t).toScheme) hij
    ((D.localIdeal j).subschemeι.base z) v (hcomp.symm.trans hv.symm)

theorem comap_glueIdeal_summandι (D : CoverData T) (i : D.idx) :
    D.glueIdeal.comap (D.summandι i) = D.localIdeal i := by
  have hglue : D.glueIdeal
      = ⨅ j : D.idx, imageIdeal (D.summandι j) (D.localIdeal j) := rfl
  refine le_antisymm ?_ ?_
  · rw [hglue]
    exact le_trans (Scheme.IdealSheafData.comap_mono (D.summandι i) (iInf_le _ i))
      (le_of_eq (comap_imageIdeal_summandι D i))
  · rw [Scheme.IdealSheafData.le_def]
    intro V
    have hW : IsAffineOpen ((D.summandι i) ''ᵁ V.1) :=
      V.2.image_of_isOpenImmersion (D.summandι i)
    have hle : V.1 ≤ (D.summandι i) ⁻¹ᵁ ((D.summandι i) ''ᵁ V.1) := fun x hx => ⟨x, hx, rfl⟩
    have hsub : ∀ y ∈ ((((D.summandι i) ''ᵁ V.1) : D.total.Opens) : Set ↥D.total),
        y ∈ Set.range (D.summandι i).base := by
      rintro y ⟨v, hv, rfl⟩
      exact ⟨v, rfl⟩
    have h1 := Scheme.IdealSheafData.comap_ideal_eq_map_appLE D.glueIdeal (D.summandι i)
      ⟨_, hW⟩ V hle
    have h2 := Scheme.IdealSheafData.comap_ideal_eq_map_appLE
      (imageIdeal (D.summandι i) (D.localIdeal i)) (D.summandι i) ⟨_, hW⟩ V hle
    have h3 : D.glueIdeal.ideal ⟨_, hW⟩
        = (imageIdeal (D.summandι i) (D.localIdeal i)).ideal ⟨_, hW⟩ := by
      rw [hglue]
      simp only [Scheme.IdealSheafData.ideal_iInf, iInf_apply]
      refine le_antisymm (iInf_le _ i) (le_iInf fun j => ?_)
      by_cases hj : j = i
      · rw [hj]
      · rw [ideal_imageIdeal_eq_top_of_ne D hj _ hW hsub]
        exact le_top
    have h4 : (D.glueIdeal.comap (D.summandι i)).ideal V = (D.localIdeal i).ideal V := by
      rw [h1, h3, ← h2, comap_imageIdeal_summandι D i]
    exact le_of_eq h4.symm

abbrev summandOpen (D : CoverData T) (i : D.idx) : D.total.Opens :=
  (D.summandι i).opensRange

theorem range_summandι (D : CoverData T) (i : D.idx) :
    Set.range (D.summandι i).base = Set.range (D.summandOpen i).ι.base :=
  (Scheme.Opens.range_ι (D.summandOpen i)).symm

abbrev summandIso (D : CoverData T) (i : D.idx) :
    D.piece i ≅ (D.summandOpen i).toScheme :=
  IsOpenImmersion.isoOfRangeEq (D.summandι i) (D.summandOpen i).ι (range_summandι D i)

theorem summandIso_hom_ι (D : CoverData T) (i : D.idx) :
    (D.summandIso i).hom ≫ (D.summandOpen i).ι = D.summandι i := by
  show (IsOpenImmersion.isoOfRangeEq (D.summandι i) (D.summandOpen i).ι
      (range_summandι D i)).hom ≫ (D.summandOpen i).ι = D.summandι i
  simp

theorem summandOpen_ι_comp_totalMap (D : CoverData T) (i : D.idx) :
    (D.summandOpen i).ι ≫ D.totalMap = (D.summandIso i).inv ≫ (D.opens i).ι := by
  have h : (D.summandIso i).inv ≫ D.summandι i = (D.summandOpen i).ι := by
    simp [CoverData.summandIso]
  rw [← h, Category.assoc, summandι_comp_totalMap]

theorem exists_summandι_base_eq (D : CoverData T) (x : ↥D.total) :
    ∃ (i : D.idx) (y : D.piece i), (D.summandι i).base y = x := by
  obtain ⟨⟨i, y⟩, hx⟩ := (sigmaMk fun j : D.idx => (D.opens j).toScheme).surjective x
  refine ⟨i, y, ?_⟩
  show (Sigma.ι (fun j : D.idx => (D.opens j).toScheme) i).base y = x
  simpa using hx

theorem exists_mem_summandOpen (D : CoverData T) (x : ↥D.total) :
    ∃ i : D.idx, x ∈ D.summandOpen i := by
  have hsurj : Function.Surjective ⇑(sigmaMk fun j : D.idx => (D.opens j).toScheme) :=
    (sigmaMk fun j : D.idx => (D.opens j).toScheme).surjective
  obtain ⟨⟨i, y⟩, hx⟩ := hsurj x
  have hx' : (Sigma.ι (fun j : D.idx => (D.opens j).toScheme) i).base y = x := by
    simpa using hx
  refine ⟨i, ?_⟩
  have hmem : x ∈ Set.range (D.summandι i).base := ⟨y, hx'⟩
  exact hmem

theorem isAffineOpen_summandOpen (D : CoverData T) (i : D.idx) (h : IsAffineOpen (D.opens i)) :
    IsAffineOpen (D.summandOpen i) := by
  have hA : IsAffine ((D.opens i).toScheme) := h
  have hO : IsOpenImmersion (D.summandι i) := isOpenImmersion_summandι D i
  exact isAffineOpen_opensRange (D.summandι i)

theorem restrictIdeal_summandOpen (D : CoverData T) (i : D.idx) (J : D.total.IdealSheafData) :
    restrictIdeal J (D.summandOpen i) = (J.comap (D.summandι i)).comap (D.summandIso i).inv := by
  have h : (D.summandIso i).inv ≫ D.summandι i = (D.summandOpen i).ι := by
    simp [CoverData.summandIso]
  rw [restrictIdeal_eq, ← Scheme.IdealSheafData.comap_comp, h]

theorem restrictIdeal_glueIdeal_summandOpen (D : CoverData T) (i : D.idx) :
    restrictIdeal D.glueIdeal (D.summandOpen i) =
      (D.localIdeal i).comap (D.summandIso i).inv := by
  rw [restrictIdeal_summandOpen D i D.glueIdeal, comap_glueIdeal_summandι D i]

theorem glueIdeal_eq_iInf (D : CoverData T) :
    D.glueIdeal = ⨅ i : D.idx, imageIdeal (D.summandι i) (D.localIdeal i) :=
  rfl

theorem glueIdeal_le_imageIdeal_summandι (D : CoverData T) (i : D.idx) :
    D.glueIdeal ≤ imageIdeal (D.summandι i) (D.localIdeal i) := by
  rw [glueIdeal_eq_iInf]
  exact iInf_le _ i

theorem isOpenImmersionAtSource_totalMap (D : CoverData T) :
    MaxContactFunctor.IsOpenImmersionAtSource D.totalMap := by
  intro x
  obtain ⟨i, hi⟩ := D.exists_mem_summandOpen x
  refine ⟨D.summandOpen i, hi, ?_⟩
  rw [summandOpen_ι_comp_totalMap D i]
  infer_instance

theorem restrictIdeal_comap_totalMap_summandOpen (D : CoverData T) (i : D.idx)
    (J : T.scheme.IdealSheafData) :
    restrictIdeal (J.comap D.totalMap) (D.summandOpen i) =
      (restrictIdeal J (D.opens i)).comap (D.summandIso i).inv := by
  rw [restrictIdeal_eq, restrictIdeal_eq, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, summandOpen_ι_comp_totalMap]

private theorem summandChart_comp_struct (D : CoverData T) (i : D.idx) {n : ℕ}
    (c : EtaleChart T.structMap (D.opens i) n) :
    ((D.summandIso i).inv ≫ c.map) ≫ affineSpaceStruct T.base n =
      (D.summandOpen i).ι ≫ (D.totalMap ≫ T.structMap) := by
  rw [Category.assoc, c.comp_struct, ← Category.assoc, ← summandOpen_ι_comp_totalMap,
    Category.assoc]

private theorem summandChart_isEtale (D : CoverData T) (i : D.idx) {n : ℕ}
    (c : EtaleChart T.structMap (D.opens i) n) :
    Etale ((D.summandIso i).inv ≫ c.map) := by
  have h1 : Etale c.map := c.isEtale
  have h2 : IsIso ((D.summandIso i).inv) := inferInstance
  have h3 : IsOpenImmersion ((D.summandIso i).inv) := inferInstance
  have h4 : Etale ((D.summandIso i).inv) := inferInstance
  infer_instance

def summandChart (D : CoverData T) (i : D.idx) {n : ℕ}
    (c : EtaleChart T.structMap (D.opens i) n) :
    EtaleChart (D.totalMap ≫ T.structMap) (D.summandOpen i) n where
  map := (D.summandIso i).inv ≫ c.map
  comp_struct := summandChart_comp_struct D i c
  isEtale := summandChart_isEtale D i c

theorem summandChart_map (D : CoverData T) (i : D.idx) {n : ℕ}
    (c : EtaleChart T.structMap (D.opens i) n) :
    (D.summandChart i c).map = (D.summandIso i).inv ≫ c.map := rfl

theorem summandChart_coordIdeal (D : CoverData T) (i : D.idx) {n : ℕ}
    (c : EtaleChart T.structMap (D.opens i) n) (S : Finset (Fin n)) :
    (D.summandChart i c).coordIdeal S = (c.coordIdeal S).comap (D.summandIso i).inv := by
  rw [EtaleChart.coordIdeal_eq, EtaleChart.coordIdeal_eq, summandChart_map,
    ← Scheme.IdealSheafData.comap_comp]

private theorem eq_of_map_eq_of_bijective {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hinj : Function.Injective φ) (hsurj : Function.Surjective φ)
    {I I' : Ideal A} (h : Ideal.map φ I = Ideal.map φ I') : I = I' := by
  ext x
  constructor
  · intro hx
    have hmem : φ x ∈ Ideal.map φ I' := by
      rw [← h]
      exact Ideal.mem_map_of_mem φ hx
    obtain ⟨a, ha, hax⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp hmem
    have hax' : a = x := hinj hax
    rw [hax'] at ha
    exact ha
  · intro hx
    have hmem : φ x ∈ Ideal.map φ I := by
      rw [h]
      exact Ideal.mem_map_of_mem φ hx
    obtain ⟨a, ha, hax⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp hmem
    have hax' : a = x := hinj hax
    rw [hax'] at ha
    exact ha

private theorem top_le_preimage_opens {X : Scheme.{u}} (V : X.Opens) :
    (⊤ : V.toScheme.Opens) ≤ (TopologicalSpace.Opens.map V.ι.base).obj V := by
  intro y _
  exact y.2

private theorem appLE_ι_eq_topIso_inv {X : Scheme.{u}} (V : X.Opens) :
    V.ι.appLE V ⊤ (top_le_preimage_opens V) = V.topIso.inv := by
  simp
  rfl

private theorem ideal_eq_of_comap_ι_eq {X : Scheme.{u}} {I J : X.IdealSheafData}
    (V : X.Opens) (hV : IsAffineOpen V) (h : I.comap V.ι = J.comap V.ι) :
    I.ideal ⟨V, hV⟩ = J.ideal ⟨V, hV⟩ := by
  have : IsAffine V.toScheme := hV
  have key1 := Scheme.IdealSheafData.comap_ideal_eq_map_appLE I V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ (top_le_preimage_opens V)
  have key2 := Scheme.IdealSheafData.comap_ideal_eq_map_appLE J V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ (top_le_preimage_opens V)
  rw [h] at key1
  have hinj : Function.Injective
      (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (top_le_preimage_opens V))) := by
    rw [appLE_ι_eq_topIso_inv V]
    exact V.topIso.symm.commRingCatIsoToRingEquiv.injective
  have hsurj : Function.Surjective
      (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (top_le_preimage_opens V))) := by
    rw [appLE_ι_eq_topIso_inv V]
    exact V.topIso.symm.commRingCatIsoToRingEquiv.surjective
  exact eq_of_map_eq_of_bijective _ hinj hsurj (key1.symm.trans key2)

private theorem ext_of_comap_ι_eq_of_iSup_eq_top {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
    (hU : iSup U = ⊤) {I J : X.IdealSheafData}
    (h : ∀ i : ι, I.comap (U i).ι = J.comap (U i).ι) : I = J := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (ι := {W : X.affineOpens // ∃ i : ι, (W.1 : X.Opens) ≤ U i})
    (fun W => W.1) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    have hx : x ∈ iSup U := by
      rw [hU]
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨V, hV, hxV, hVU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hi
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, i, hVU⟩, hxV⟩
  · rintro ⟨⟨W, hW⟩, i, hWU⟩
    refine ideal_eq_of_comap_ι_eq W hW ?_
    have e1 : I.comap W.ι = (I.comap (U i).ι).comap (X.homOfLE hWU) := by
      rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
    have e2 : J.comap W.ι = (J.comap (U i).ι).comap (X.homOfLE hWU) := by
      rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
    rw [e1, e2, h i]

theorem ext_of_comap_summandι (D : CoverData T) {J J' : D.total.IdealSheafData}
    (h : ∀ i : D.idx, J.comap (D.summandι i) = J'.comap (D.summandι i)) : J = J' := by
  refine ext_of_comap_ι_eq_of_iSup_eq_top (fun i : D.idx => D.summandOpen i) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨i, hi⟩ := D.exists_mem_summandOpen x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  · intro i
    have h1 := restrictIdeal_summandOpen D i J
    have h2 := restrictIdeal_summandOpen D i J'
    rw [h i] at h1
    exact h1.trans h2.symm

private theorem ideal_le_of_map_le_of_bijective {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hinj : Function.Injective φ) (hsurj : Function.Surjective φ)
    {I I' : Ideal A} (h : Ideal.map φ I ≤ Ideal.map φ I') : I ≤ I' := by
  intro a ha
  have h1 : φ a ∈ Ideal.map φ I' := h (Ideal.mem_map_of_mem φ ha)
  obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp h1
  have hba' : b = a := hinj hba
  rwa [hba'] at hb

private theorem ideal_le_of_comap_ι_le {Y : Scheme.{u}} {J J' : Y.IdealSheafData}
    (V : Y.Opens) (hV : IsAffineOpen V) (h : J.comap V.ι ≤ J'.comap V.ι) :
    J.ideal ⟨V, hV⟩ ≤ J'.ideal ⟨V, hV⟩ := by
  have : IsAffine V.toScheme := hV
  have k1 := Scheme.IdealSheafData.comap_ideal_eq_map_appLE J V.ι ⟨V, hV⟩
    ⟨⊤, isAffineOpen_top V.toScheme⟩ (top_le_preimage_opens V)
  have k2 := Scheme.IdealSheafData.comap_ideal_eq_map_appLE J' V.ι ⟨V, hV⟩
    ⟨⊤, isAffineOpen_top V.toScheme⟩ (top_le_preimage_opens V)
  have hle := Scheme.IdealSheafData.le_def.mp h ⟨⊤, isAffineOpen_top V.toScheme⟩
  rw [k1, k2, appLE_ι_eq_topIso_inv V] at hle
  have hinj : Function.Injective (CommRingCat.Hom.hom V.topIso.inv) :=
    V.topIso.symm.commRingCatIsoToRingEquiv.injective
  have hsurj : Function.Surjective (CommRingCat.Hom.hom V.topIso.inv) :=
    V.topIso.symm.commRingCatIsoToRingEquiv.surjective
  exact ideal_le_of_map_le_of_bijective _ hinj hsurj hle

private theorem le_of_ideal_le_locally {Y : Scheme.{u}} {J J' : Y.IdealSheafData}
    (V : ↥Y → Y.Opens) (hmem : ∀ y : ↥Y, y ∈ V y)
    (hloc : ∀ (y : ↥Y) (W : Y.Opens) (hW : IsAffineOpen W), W ≤ V y →
      J.ideal ⟨W, hW⟩ ≤ J'.ideal ⟨W, hW⟩) :
    J ≤ J' := by
  have key : J ⊓ J' = J := by
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top
      (ι := {W : Y.affineOpens // ∃ y : ↥Y, (W.1 : Y.Opens) ≤ V y})
      (fun W => W.1) ?_ ?_
    · rw [eq_top_iff]
      intro x _
      obtain ⟨W, hW, hxW, hWV⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens (hmem x)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, x, hWV⟩, hxW⟩
    · rintro ⟨⟨W, hW⟩, y, hWV⟩
      show (J ⊓ J').ideal ⟨W, hW⟩ = J.ideal ⟨W, hW⟩
      simp only [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply, inf_eq_left]
      exact hloc y W hW hWV
  exact inf_eq_left.mp key

theorem le_of_comap_summandι_le (D : CoverData T) {J J' : D.total.IdealSheafData}
    (h : ∀ i : D.idx, J.comap (D.summandι i) ≤ J'.comap (D.summandι i)) : J ≤ J' := by
  classical
  choose idxf hidxf using D.exists_mem_summandOpen
  refine le_of_ideal_le_locally (fun y => D.summandOpen (idxf y)) hidxf ?_
  intro y W hW hWle
  refine ideal_le_of_comap_ι_le W hW ?_
  have hrange : Set.range W.ι.base ⊆ Set.range (D.summandι (idxf y)).base := by
    rw [Scheme.Opens.range_ι, range_summandι D (idxf y), Scheme.Opens.range_ι]
    exact hWle
  have hg : IsOpenImmersion.lift (D.summandι (idxf y)) W.ι hrange ≫ D.summandι (idxf y)
      = W.ι :=
    IsOpenImmersion.lift_fac (D.summandι (idxf y)) W.ι hrange
  have e1 : J.comap W.ι
      = (J.comap (D.summandι (idxf y))).comap
        (IsOpenImmersion.lift (D.summandι (idxf y)) W.ι hrange) := by
    rw [← Scheme.IdealSheafData.comap_comp, hg]
  have e2 : J'.comap W.ι
      = (J'.comap (D.summandι (idxf y))).comap
        (IsOpenImmersion.lift (D.summandι (idxf y)) W.ι hrange) := by
    rw [← Scheme.IdealSheafData.comap_comp, hg]
  rw [e1, e2]
  exact Scheme.IdealSheafData.comap_mono _ (h (idxf y))

theorem etale_totalMap (D : CoverData T) : Etale D.totalMap := by
  exact etale_opensCoprodDesc T.scheme D.opens

instance instEtaleTotalMap (D : CoverData T) : Etale D.totalMap :=
  etale_totalMap D

theorem smooth_totalMap (D : CoverData T) : Smooth D.totalMap := by
  have het : Etale D.totalMap := etale_totalMap D
  infer_instance

instance instSmoothTotalMap (D : CoverData T) : Smooth D.totalMap :=
  smooth_totalMap D

theorem flat_totalMap (D : CoverData T) : Flat D.totalMap := by
  have he : Etale D.totalMap := etale_totalMap D
  have hs : Smooth D.totalMap := inferInstance
  infer_instance

theorem locallyOfFiniteType_totalMap (D : CoverData T) : LocallyOfFiniteType D.totalMap := by
  exact locallyOfFiniteType_opensCoprodDesc T.scheme D.opens

instance instLocallyOfFiniteTypeTotalMap (D : CoverData T) : LocallyOfFiniteType D.totalMap :=
  locallyOfFiniteType_totalMap D

theorem surjective_totalMap (D : CoverData T) (h : iSup D.opens = ⊤) :
    Surjective D.totalMap := by
  exact surjective_opensCoprodDesc T.scheme D.opens h

theorem isAffine_total (D : CoverData T) (h : ∀ i : D.idx, IsAffineOpen (D.opens i)) :
    IsAffine D.total := by
  exact isAffine_opensCoprod T.scheme D.opens h

private theorem subsingleton_spec (k : Type u) [Field k] :
    Subsingleton ↥(Spec (CommRingCat.of k)) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum k))

theorem quasiCompact_totalMap_comp (D : CoverData T)
    (h : ∀ i : D.idx, IsAffineOpen (D.opens i)) :
    QuasiCompact (D.totalMap ≫ T.structMap) := by
  have isAffineOpen_coverInter : IsAffine D.total := isAffine_total D h
  have hcs : CompactSpace ↥D.total := inferInstance
  have hsub : Subsingleton ↥(Spec (CommRingCat.of T.base)) := subsingleton_spec T.base
  exact AlgebraicGeometry.quasiCompact_of_compactSpace_of_subsingleton
    (D.totalMap ≫ T.structMap)

theorem isSmoothDivisor_glueIdeal_of_charts (D : CoverData T)
    (h : ∀ i : D.idx, ∃ (n : ℕ) (c : EtaleChart T.structMap (D.opens i) n),
      D.localIdeal i = ⊤ ∨ ∃ j : Fin n, D.localIdeal i = c.coordIdeal {j}) :
    IsSmoothDivisor (D.totalMap ≫ T.structMap) D.glueIdeal := by
  refine Hironaka.isSmoothDivisor_of_chartAt D.glueIdeal ?_
  intro x
  obtain ⟨i, hi⟩ := D.exists_mem_summandOpen x
  obtain ⟨n, c, hc⟩ := h i
  refine ⟨D.summandOpen i, hi, n, D.summandChart i c, ?_⟩
  rcases hc with htop | ⟨j, hj⟩
  · left
    rw [restrictIdeal_glueIdeal_summandOpen D i, htop]
    simp
  · right
    refine ⟨j, ?_⟩
    rw [restrictIdeal_glueIdeal_summandOpen D i, hj]
    exact (summandChart_coordIdeal D i c {j}).symm

theorem isSmoothDivisor_glueIdeal (D : CoverData T)
    (halt : ∀ i : D.idx, D.localIdeal i = ⊤ ∨
      ∃ (n : ℕ) (c : EtaleChart T.structMap (D.opens i) n) (j : Fin n),
        D.localIdeal i = c.coordIdeal {j})
    (comp_eq_chart : ∀ i : D.idx, ∃ n : ℕ, Nonempty (EtaleChart T.structMap (D.opens i) n)) :
    IsSmoothDivisor (D.totalMap ≫ T.structMap) D.glueIdeal := by
  refine isSmoothDivisor_glueIdeal_of_charts D ?_
  intro i
  rcases halt i with htop | ⟨n, c, j, hj⟩
  · obtain ⟨m, ⟨c⟩⟩ := comp_eq_chart i
    exact ⟨m, c, Or.inl htop⟩
  · exact ⟨n, c, Or.inr ⟨j, hj⟩⟩

private theorem injective_base_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : Function.Injective ⇑f.base := H.base_open.injective

private theorem isOpenMap_base_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : IsOpenMap ⇑f.base := H.base_open.isOpenMap

private theorem isOpen_range_base_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : IsOpen (Set.range ⇑f.base) := H.base_open.isOpen_range

private theorem closure_image_inter_range_subset {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hinj : Function.Injective f) (hopen : IsOpenMap f)
    {A : Set α} (hA : IsClosed A) : closure (f '' A) ∩ Set.range f ⊆ f '' A := by
  rintro x ⟨hxc, y, rfl⟩
  by_contra hx
  have hyA : y ∈ Aᶜ := fun hy => hx ⟨y, hy, rfl⟩
  obtain ⟨w, ⟨a, ha, hfa⟩, ⟨b, hb, hfb⟩⟩ :=
    mem_closure_iff.mp hxc (f '' Aᶜ) (hopen _ hA.isOpen_compl) ⟨y, hyA, rfl⟩
  have hab : a = b := hinj (hfa.trans hfb.symm)
  rw [hab] at ha
  exact ha hb

private theorem image_subset_image_of_closure_subset {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hinj : Function.Injective f) (hopen : IsOpenMap f)
    {A B : Set α} (hB : IsClosed B) (h : closure (f '' A) ⊆ closure (f '' B)) :
    f '' A ⊆ f '' B := by
  rintro p ⟨a, ha, rfl⟩
  exact closure_image_inter_range_subset hinj hopen hB ⟨h (subset_closure ⟨a, ha, rfl⟩), a, rfl⟩

private theorem eq_of_closure_image_eq {Y X P : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [TopologicalSpace P] {g : Y → X} {φ : P → Y} {ψ : P → X}
    (hcomp : ∀ x, g (φ x) = ψ x) (hφclosed : IsClosed (Set.range φ))
    (hφopen : IsOpen (Set.range φ)) (hφcont : Continuous φ)
    (hψinj : Function.Injective ψ) (hψopen : IsOpenMap ψ)
    {Z Z' : Set Y} (hZ : IsClosed Z) (hZ' : IsClosed Z') (hirr : IsIrreducible Z')
    {z : Y} (hzZ' : z ∈ Z') (hzP : z ∈ Set.range φ)
    (hsub : Z ⊆ Z') (heq : closure (g '' Z) = closure (g '' Z')) : Z = Z' := by
  have hZ'P : Z' ⊆ Set.range φ := by
    by_contra hcon
    obtain ⟨w, hwZ', hwP⟩ := Set.not_subset.mp hcon
    obtain ⟨q, -, hq1, hq2⟩ := hirr.isPreirreducible (Set.range φ) (Set.range φ)ᶜ hφopen
      hφclosed.isOpen_compl ⟨z, hzZ', hzP⟩ ⟨w, hwZ', hwP⟩
    exact hq2 hq1
  have hZP : Z ⊆ Set.range φ := hsub.trans hZ'P
  have himA : φ '' (φ ⁻¹' Z) = Z := Set.image_preimage_eq_of_subset hZP
  have himA' : φ '' (φ ⁻¹' Z') = Z' := Set.image_preimage_eq_of_subset hZ'P
  have himg : ∀ S : Set P, g '' (φ '' S) = ψ '' S := by
    intro S
    rw [← Set.image_comp]
    exact Set.image_congr fun a _ => hcomp a
  have h1 : closure (ψ '' (φ ⁻¹' Z)) = closure (ψ '' (φ ⁻¹' Z')) := by
    rw [← himg (φ ⁻¹' Z), ← himg (φ ⁻¹' Z'), himA, himA']
    exact heq
  have hkey : ψ '' (φ ⁻¹' Z) = ψ '' (φ ⁻¹' Z') :=
    Set.Subset.antisymm
      (image_subset_image_of_closure_subset hψinj hψopen (hZ'.preimage hφcont) h1.le)
      (image_subset_image_of_closure_subset hψinj hψopen (hZ.preimage hφcont) h1.ge)
  have hAA' : φ ⁻¹' Z = φ ⁻¹' Z' := Set.image_injective.mpr hψinj hkey
  rw [← himA, ← himA', hAA']

private theorem dimShift_mono {a b : WithBot ℕ∞} (hab : a ≤ b) (hb : b < ⊤) :
    dimShift a ≤ dimShift b := by
  rcases eq_or_ne a ⊥ with ha | ha
  · rw [ha, dimShift_bot]
    exact Nat.zero_le _
  · obtain ⟨n, rfl⟩ := WithBot.ne_bot_iff_exists.mp ha
    have hbne : b ≠ ⊥ := by
      intro hb0
      rw [hb0, le_bot_iff] at hab
      exact ha hab
    obtain ⟨m, rfl⟩ := WithBot.ne_bot_iff_exists.mp hbne
    have hmn : n ≤ m := WithBot.coe_le_coe.mp hab
    have hmtop : m ≠ ⊤ := by
      intro hm
      rw [hm] at hb
      simp at hb
    rw [dimShift_coe, dimShift_coe]
    exact Nat.add_le_add_right (ENat.toNat_le_toNat hmn hmtop) 1

theorem schemeDim_total_le (D : CoverData T) (h : topologicalKrullDim ↥T.scheme < ⊤) :
    schemeDim D.total ≤ schemeDim T.scheme := by
  have hkd : topologicalKrullDim ↥D.total ≤ topologicalKrullDim ↥T.scheme := by
    show Order.krullDim (TopologicalSpace.IrreducibleCloseds ↥D.total) ≤
      Order.krullDim (TopologicalSpace.IrreducibleCloseds ↥T.scheme)
    refine Order.krullDim_le_of_strictMono
      (fun Z => ⟨closure (⇑D.totalMap.base '' (Z : Set ↥D.total)),
        IsIrreducible.closure
          (Z.2.image ⇑D.totalMap.base
            (TopCat.Hom.hom D.totalMap.base).continuous.continuousOn),
        isClosed_closure⟩) ?_
    intro Z Z' hlt
    have hsub : (Z : Set ↥D.total) ⊆ (Z' : Set ↥D.total) := SetLike.coe_subset_coe.mpr hlt.le
    have himsub : ⇑D.totalMap.base '' (Z : Set ↥D.total) ⊆
        ⇑D.totalMap.base '' (Z' : Set ↥D.total) := by
      rintro p ⟨a, ha, rfl⟩
      exact ⟨a, hsub ha, rfl⟩
    refine lt_of_le_of_ne (SetLike.coe_subset_coe.mp (closure_mono himsub)) (fun hEq => ?_)
    have hcl : closure (⇑D.totalMap.base '' (Z : Set ↥D.total))
        = closure (⇑D.totalMap.base '' (Z' : Set ↥D.total)) :=
      congrArg (fun W : TopologicalSpace.IrreducibleCloseds ↥T.scheme =>
        (W : Set ↥T.scheme)) hEq
    have hirrZ' : IsIrreducible (Z' : Set ↥D.total) := Z'.2
    obtain ⟨z, hzZ'⟩ := hirrZ'.nonempty
    obtain ⟨i, y, hy⟩ := D.exists_summandι_base_eq z
    have hclosed : IsClosed (Set.range ⇑(D.summandι i).base) :=
      Hironaka.isClosed_range_sigmaι ..
    have hcomp : ∀ x : ↥(D.piece i),
        ⇑D.totalMap.base (⇑(D.summandι i).base x) = ⇑(D.opens i).ι.base x := fun x =>
      congrArg (fun f : D.piece i ⟶ T.scheme => ⇑f.base x) (summandι_comp_totalMap D i)
    have hZZ' : (Z : Set ↥D.total) = (Z' : Set ↥D.total) :=
      eq_of_closure_image_eq (g := ⇑D.totalMap.base) (φ := ⇑(D.summandι i).base)
        (ψ := ⇑(D.opens i).ι.base) hcomp hclosed
        (isOpen_range_base_of_isOpenImmersion (D.summandι i))
        (TopCat.Hom.hom (D.summandι i).base).continuous
        (injective_base_of_isOpenImmersion (D.opens i).ι)
        (isOpenMap_base_of_isOpenImmersion (D.opens i).ι)
        Z.3 Z'.3 hirrZ' hzZ' ⟨y, hy⟩ hsub hcl
    exact hlt.ne (SetLike.coe_injective hZZ')
  rw [schemeDim_eq, schemeDim_eq]
  exact dimShift_mono hkd h

end CoverData

end MaxContactBody

end Hironaka

end
