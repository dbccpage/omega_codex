import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Blowup.StrictTransform
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedRestrict
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedShape
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepRules
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpTransport
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpTwisted
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.PushedKernel
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.AmbientTower
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqBookkeeping
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace DivisorRedStep

private theorem toMarkedSeq_structMap_eq_proj {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (d : BlowupData X) (h : d.IsMarked p I m E) (n : ℕ) :
    ((d.toMarkedData p I m E h).toMarkedSeq).structMap n = d.proj n :=
  BlowupData.toSeq_structMap d n

private theorem ambientEmb_comp_proj {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (d : BlowupData S) (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u})
    (descentField1 : ∀ i < d.length, ∀ W ∈ irreducibleComponents ↥(d.obj i), ¬W ⊆ ↑(d.center i).support)
    (n : ℕ) :
    ambientEmb ι d hres hno descentField1 n ≫ (ambientTower ι d hres hno descentField1).proj n =
      d.proj n ≫ ι := by
  induction n with
  | zero =>
    have hiso : (ambientTower ι d hres hno descentField1).isoZero.hom = 𝟙 X :=
      congrArg (fun e => Iso.hom e) (ambientTower_isoZero ι d hres hno descentField1)
    rw [BlowupData.proj_zero, BlowupData.proj_zero, ambientEmb_zero, hiso]
    exact Category.comp_id _
  | succ m ih =>
    rw [BlowupData.proj_succ, BlowupData.proj_succ, ← Category.assoc,
      ambientEmb_comp_map ι d hres hno descentField1 m, Category.assoc, ih, ← Category.assoc]

theorem pushedEmb_comp_proj_eq_proj_comp_subschemeι
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) (t : ℕ) :
    pushedEmb hres hno T j hj I₀ E₀ s hpr t ≫
        (pushed hres hno T j hj I₀ E₀ s hpr).proj t =
      (MarkedBlowupData.ofMarkedSeq s).proj t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι := by
  have h := ambientEmb_comp_proj (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr t
  have hconv : (MarkedBlowupData.ofMarkedSeq s).proj t
      = (MarkedBlowupData.ofMarkedSeq s).toBlowupData.proj t :=
    MarkedBlowupData.proj_eq_toBlowupData_proj (MarkedBlowupData.ofMarkedSeq s) t
  rw [hconv]
  exact h

theorem stageMap_eq_top (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (lowerTop T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).IsMarked
      T.structMap T.ideal T.mult T.boundary) (t : ℕ) :
    MarkedBlowupSeq.stageMap s t =
      pushedEmb hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr t ≫
        MarkedBlowupSeq.stageMap (seqTop hres hno T j hj s hpr hmk) t := by
  have h6 := pushedEmb_comp_proj_eq_proj_comp_subschemeι hres hno T j hj
    (lowerIdealTop T) (lowerBdryTop T) s hpr t
  rw [MarkedBlowupData.ofMarkedSeq_proj] at h6
  have hB : (seqTop hres hno T j hj s hpr hmk).structMap t =
      (pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).proj t :=
    toMarkedSeq_structMap_eq_proj _ hmk t
  have hstruct : MarkedBlowupSeq.stageMap (seqTop hres hno T j hj s hpr hmk) t =
      (pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).proj t ≫ T.structMap := by
    rw [MarkedBlowupSeq.stageMap_eq]
    exact congrArg (fun f => f ≫ T.structMap) hB
  have e1 : pushedEmb hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr t ≫
        ((pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).proj t ≫ T.structMap)
      = (pushedEmb hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr t ≫
          (pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).proj t) ≫
            T.structMap := (Category.assoc _ _ _).symm
  have e2 : (pushedEmb hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr t ≫
          (pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).proj t) ≫ T.structMap
      = (s.structMap t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.structMap :=
    congrArg (fun f => f ≫ T.structMap) h6
  have e3 : (s.structMap t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.structMap
      = s.structMap t ≫ ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap) :=
    Category.assoc _ _ _
  rw [hstruct, MarkedBlowupSeq.stageMap_eq]
  exact ((e1.trans e2).trans e3).symm

theorem stageMap_eq_pre (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).IsMarked
      T.structMap T.ideal T.mult T.boundary) (t : ℕ) :
    MarkedBlowupSeq.stageMap s t =
      pushedEmb hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr t ≫
        MarkedBlowupSeq.stageMap (seqPre hres hno T j hj hb s hpr hmk) (t + 1) := by
  have h6 := pushedEmb_comp_proj_eq_proj_comp_subschemeι hres hno T j hj
    (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr t
  rw [MarkedBlowupData.ofMarkedSeq_proj] at h6
  have hA : (seqPre hres hno T j hj hb s hpr hmk).structMap (t + 1) =
      (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj)
          (lowerBdryPre T j hj) s hpr)).proj (t + 1) :=
    toMarkedSeq_structMap_eq_proj _ hmk (t + 1)
  have hB : (seqPre hres hno T j hj hb s hpr hmk).structMap (t + 1) =
      (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).proj t :=
    hA.trans (BlowupData.proj_prepend_succ (preIdeal T j hj) hb
      (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr) t)
  have hstruct : MarkedBlowupSeq.stageMap (seqPre hres hno T j hj hb s hpr hmk) (t + 1) =
      (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).proj t ≫
        T.structMap := by
    rw [MarkedBlowupSeq.stageMap_eq]
    exact congrArg (fun f => f ≫ T.structMap) hB
  have e1 : pushedEmb hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr t ≫
        ((pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).proj t ≫
          T.structMap)
      = (pushedEmb hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr t ≫
          (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).proj t) ≫
            T.structMap := (Category.assoc _ _ _).symm
  have e2 : (pushedEmb hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr t ≫
          (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).proj t) ≫
            T.structMap
      = (s.structMap t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.structMap :=
    congrArg (fun f => f ≫ T.structMap) h6
  have e3 : (s.structMap t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.structMap
      = s.structMap t ≫ ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap) :=
    Category.assoc _ _ _
  rw [hstruct, MarkedBlowupSeq.stageMap_eq]
  exact ((e1.trans e2).trans e3).symm

private def otherLocusOfList {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j : ℕ) : Set ↥Y :=
  ⋃ i : Fin L.length, ⋃ (_ : (i : ℕ) ≠ j), ((L.get i).support : Set ↥Y)

private theorem subset_othLocList {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j i : ℕ)
    (hi : i < L.length) (hij : i ≠ j) :
    ((L[i].support : Set ↥Y)) ⊆ otherLocusOfList L j := by
  intro x hx
  exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, Set.mem_iUnion.2 ⟨hij, hx⟩⟩

private theorem exists_of_mem_othLocList {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j : ℕ)
    {x : ↥Y} (hx : x ∈ otherLocusOfList L j) :
    ∃ i : ℕ, ∃ h : i < L.length, i ≠ j ∧ x ∈ ((L[i].support : Set ↥Y)) := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
  obtain ⟨h1, h2⟩ := Set.mem_iUnion.1 hi
  exact ⟨i.1, i.2, h1, h2⟩

private theorem isClosed_iUnion_prop {α : Type u} [TopologicalSpace α] {p : Prop} {A : Set α}
    (h : IsClosed A) : IsClosed (⋃ _ : p, A) :=
  isClosed_iUnion_of_finite fun _ => h

private theorem isClosed_othLocList {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j : ℕ) :
    IsClosed (otherLocusOfList L j) := by
  refine isClosed_iUnion_of_finite ?_
  intro i
  exact isClosed_iUnion_prop ((L.get i).support).2

private theorem apply_eq_apply_of_comp_eq {A B C D : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (f' : A ⟶ D) (g' : D ⟶ C) (e : f ≫ g = f' ≫ g') (x : ↥A) : ⇑g (⇑f x) = ⇑g' (⇑f' x) :=
  congrArg (fun m : A ⟶ C => ⇑m x) e

private theorem mem_boundaryLocus {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSeq p I m E) (t : ℕ) (x : ↥(s.obj t)) :
    x ∈ MarkedBlowupSeq.boundaryLocus s t ↔
      ∃ D ∈ s.boundary t, x ∈ ((D.support : Set ↥(s.obj t))) := by
  constructor
  · intro hx
    unfold MarkedBlowupSeq.boundaryLocus at hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨D, hD, hxD⟩
  · rintro ⟨D, hD, hxD⟩
    unfold MarkedBlowupSeq.boundaryLocus
    exact Set.mem_iUnion₂.2 ⟨D, hD, hxD⟩

private theorem otherBoundaryLocus_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : MarkedBlowupSeq p I m E) (j t : ℕ) :
    MarkedBlowupSeq.otherBoundaryLocus S j t = otherLocusOfList (S.boundary t) j := rfl

private theorem subset_othLocList_append_left {Y : Scheme.{u}} (L M : List Y.IdealSheafData)
    (j i : ℕ) (hi : i < L.length) (hij : i ≠ j) :
    ((L[i].support : Set ↥Y)) ⊆ otherLocusOfList (L ++ M) j := by
  have h1 : i < (L ++ M).length := by
    rw [List.length_append]
    omega
  have h2 := subset_othLocList (L ++ M) j i h1 hij
  rwa [List.getElem_append_left hi] at h2

private theorem subset_othLocList_append_right {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (e : Y.IdealSheafData) (j : ℕ) (hj : j < L.length) :
    ((e.support : Set ↥Y)) ⊆ otherLocusOfList (L ++ [e]) j := by
  have h1 : L.length < (L ++ [e]).length := by
    rw [List.length_append]
    simp
  have h2 := subset_othLocList (L ++ [e]) j L.length h1 (by omega)
  have h3 : (L ++ [e])[L.length]'h1 = e := by simp
  rwa [h3] at h2

private theorem pushed_isoZero (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) :
    (pushed hres hno T j hj I₀ E₀ s hpr).isoZero = Iso.refl T.scheme :=
  ambientTower_isoZero (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr

private theorem pushedEmb_zero_comp_isoZero (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) :
    pushedEmb hres hno T j hj I₀ E₀ s hpr 0 ≫
        (pushed hres hno T j hj I₀ E₀ s hpr).isoZero.hom =
      s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι := by
  have h := pushedEmb_comp_proj_eq_proj_comp_subschemeι hres hno T j hj I₀ E₀ s hpr 0
  rw [MarkedBlowupData.ofMarkedSeq_proj, MarkedBlowupSeq.structMap_zero,
    BlowupData.proj_zero] at h
  exact h

private theorem comap_pushed_center (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) (t : ℕ) :
    ((pushed hres hno T j hj I₀ E₀ s hpr).center t).comap
        (pushedEmb hres hno T j hj I₀ E₀ s hpr t) = s.center t := by
  have := instIsClosedImmersionPushedEmb hres hno T j hj I₀ E₀ s hpr t
  rw [pushed_center_eq_imageIdeal_pushedEmb]
  exact comap_markedImageIdeal (pushedEmb hres hno T j hj I₀ E₀ s hpr t) (s.center t)

private theorem preimage_support_pushed_center (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) (t : ℕ) :
    ⇑(pushedEmb hres hno T j hj I₀ E₀ s hpr t) ⁻¹'
        ((((pushed hres hno T j hj I₀ E₀ s hpr).center t).support : Set _)) =
      (((s.center t).support : Set ↥(s.obj t))) := by
  ext x
  have h : x ∈ (((pushed hres hno T j hj I₀ E₀ s hpr).center t).comap
        (pushedEmb hres hno T j hj I₀ E₀ s hpr t)).support ↔
      ⇑(pushedEmb hres hno T j hj I₀ E₀ s hpr t) x ∈
        ((((pushed hres hno T j hj I₀ E₀ s hpr).center t).support) : Set _) :=
    Scheme.IdealSheafData.mem_support_comap ..
  rw [comap_pushed_center] at h
  exact h.symm

private theorem isNoetherian_lowerScheme (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length) :
    AlgebraicGeometry.IsNoetherian (T.boundary.get ⟨j, hj⟩).subscheme := by
  have : AlgebraicGeometry.LocallyOfFiniteType (T.boundary.get ⟨j, hj⟩).subschemeι :=
    inferInstance
  have : AlgebraicGeometry.QuasiCompact (T.boundary.get ⟨j, hj⟩).subschemeι := inferInstance
  exact isNoetherian_of_locallyOfFiniteType (T.boundary.get ⟨j, hj⟩).subschemeι

private theorem isNoetherian_lower_obj (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq) (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.IsNoetherian (s.obj i) :=
  @isNoetherian_blowupSeq_obj _ s.toBlowupSeq (isNoetherian_lowerScheme T j hj) i hi

private theorem boundaryLocus_subset_bdry (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hjE : j < E₀.length) :
    ∀ t, t ≤ s.length →
      MarkedBlowupSeq.boundaryLocus s t ⊆
        ⇑(pushedEmb hres hno T j hj I₀ E₀ s hpr t) ⁻¹'
          otherLocusOfList ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t) j := by
  intro t
  induction t with
  | zero =>
      intro _ x hx
      obtain ⟨D, hD, hxD⟩ := (mem_boundaryLocus s 0 x).1 hx
      rw [MarkedBlowupSeq.boundary_zero] at hD
      obtain ⟨D₀, hD₀, rfl⟩ := List.mem_map.1 hD
      have hD₀' : D₀ ∈ List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (List.take (T.boundary.length - 1) (E₀.eraseIdx j)) := hD₀
      obtain ⟨D₁, hD₁, rfl⟩ := List.mem_map.1 hD₀'
      have hD₁' : D₁ ∈ E₀.eraseIdx j := List.mem_of_mem_take hD₁
      obtain ⟨i, hi, hij, hget⟩ := List.mem_eraseIdx_iff_getElem.1 hD₁'
      subst hget
      have hlen0 : i < ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ 0).length := by
        rw [BlowupData.bdry_length]
        omega
      have hentry0 : ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ 0)[i]'hlen0
          = (E₀[i]'hi).comap (pushed hres hno T j hj I₀ E₀ s hpr).isoZero.hom := by
        simp [BlowupData.bdry_zero]
      have hmem0 : x ∈ ((((E₀[i]'hi).comap (T.boundary.get ⟨j, hj⟩).subschemeι).comap
          s.isoZero.hom).support : Set _) := hxD
      have hmem1 := Scheme.IdealSheafData.mem_support_comap.mp hmem0
      have hmem2 := Scheme.IdealSheafData.mem_support_comap.mp hmem1
      have hkey := apply_eq_apply_of_comp_eq (pushedEmb hres hno T j hj I₀ E₀ s hpr 0)
        (pushed hres hno T j hj I₀ E₀ s hpr).isoZero.hom s.isoZero.hom
        (T.boundary.get ⟨j, hj⟩).subschemeι
        (pushedEmb_zero_comp_isoZero hres hno T j hj I₀ E₀ s hpr) x
      have hmem3 : ⇑(pushed hres hno T j hj I₀ E₀ s hpr).isoZero.hom
          (⇑(pushedEmb hres hno T j hj I₀ E₀ s hpr 0) x) ∈ (E₀[i]'hi).support := by
        rw [hkey]
        exact hmem2
      show ⇑(pushedEmb hres hno T j hj I₀ E₀ s hpr 0) x ∈
        otherLocusOfList ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ 0) j
      refine subset_othLocList _ j i hlen0 hij ?_
      rw [hentry0]
      exact Scheme.IdealSheafData.mem_support_comap.mpr hmem3
  | succ n ih =>
      intro ht x hx
      have hn : n < s.length := ht
      have ihn := ih (Nat.le_of_lt hn)
      have : AlgebraicGeometry.IsNoetherian (s.obj (n + 1)) :=
        isNoetherian_lower_obj T j hj I₀ E₀ s (n + 1) hn
      have : AlgebraicGeometry.IsNoetherian
          ((pushed hres hno T j hj I₀ E₀ s hpr).obj (n + 1)) :=
        isNoetherian_pushed_obj hres hno T j hj I₀ E₀ s hpr (n + 1) hn
      have hmapeq : ∀ y : ↥(s.obj (n + 1)),
          ⇑((pushed hres hno T j hj I₀ E₀ s hpr).map n)
              (⇑(pushedEmb hres hno T j hj I₀ E₀ s hpr (n + 1)) y)
            = ⇑(pushedEmb hres hno T j hj I₀ E₀ s hpr n) (⇑(s.blowupMap n) y) := by
        intro y
        exact apply_eq_apply_of_comp_eq _ _ _ _
          (pushedEmb_comp_map hres hno T j hj I₀ E₀ s hpr n) y
      have hcenter := preimage_support_pushed_center hres hno T j hj I₀ E₀ s hpr n
      obtain ⟨D, hD, hxD⟩ := (mem_boundaryLocus s (n + 1) x).1 hx
      rw [MarkedBlowupSeq.boundary_succ s n hn] at hD
      rcases List.mem_append.1 hD with hD' | hD'
      · obtain ⟨D₀, hD₀, rfl⟩ := List.mem_map.1 hD'
        have hCclosed : IsClosed (⇑(pushedEmb hres hno T j hj I₀ E₀ s hpr (n + 1)) ⁻¹'
            otherLocusOfList ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ (n + 1)) j) :=
          (isClosed_othLocList _ _).preimage
            (pushedEmb hres hno T j hj I₀ E₀ s hpr (n + 1)).continuous
        rw [support_strictTransform_comap (s.blowupMap n) (s.center n) D₀] at hxD
        refine hCclosed.closure_subset_iff.2 ?_ hxD
        intro y hy
        have hy1 : ⇑(s.blowupMap n) y ∈ (D₀.support : Set _) :=
          (Scheme.IdealSheafData.mem_support_comap ..).1 hy.1
        have hy2 : ⇑(s.blowupMap n) y ∉ (((s.center n).support) : Set _) := fun hcon =>
          hy.2 ((Scheme.IdealSheafData.mem_support_comap ..).2 hcon)
        have hIH0 := ihn ((mem_boundaryLocus s n _).2 ⟨D₀, hD₀, hy1⟩)
        have hIH : ⇑(pushedEmb hres hno T j hj I₀ E₀ s hpr n) (⇑(s.blowupMap n) y)
            ∈ otherLocusOfList ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ n) j := hIH0
        obtain ⟨i, hi, hij, hmem⟩ :=
          exists_of_mem_othLocList ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ n) j hIH
        have hnotZ : ⇑(pushedEmb hres hno T j hj I₀ E₀ s hpr n) (⇑(s.blowupMap n) y)
            ∉ ((((pushed hres hno T j hj I₀ E₀ s hpr).center n).support : Set _)) := by
          intro hcon
          exact hy2 ((Set.ext_iff.1 hcenter (⇑(s.blowupMap n) y)).1 hcon)
        have hstep : ⇑(pushedEmb hres hno T j hj I₀ E₀ s hpr (n + 1)) y ∈
            ((strictTransform ((pushed hres hno T j hj I₀ E₀ s hpr).map n)
                ((pushed hres hno T j hj I₀ E₀ s hpr).center n)
                (((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ n)[i]'hi)).support : Set _) := by
          rw [support_strictTransform_comap]
          refine subset_closure ?_
          refine ⟨?_, ?_⟩
          · refine (Scheme.IdealSheafData.mem_support_comap ..).2 ?_
            rw [hmapeq y]
            exact hmem
          · intro hcon
            have hcon' := (Scheme.IdealSheafData.mem_support_comap ..).1 hcon
            rw [hmapeq y] at hcon'
            exact hnotZ hcon'
        have hlen : i < (List.map
            (strictTransform ((pushed hres hno T j hj I₀ E₀ s hpr).map n)
              ((pushed hres hno T j hj I₀ E₀ s hpr).center n))
            ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ n)).length := by
          rw [List.length_map]
          exact hi
        have hentry : (List.map
              (strictTransform ((pushed hres hno T j hj I₀ E₀ s hpr).map n)
                ((pushed hres hno T j hj I₀ E₀ s hpr).center n))
              ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ n))[i]'hlen
            = strictTransform ((pushed hres hno T j hj I₀ E₀ s hpr).map n)
                ((pushed hres hno T j hj I₀ E₀ s hpr).center n)
                (((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ n)[i]'hi) := by
          simp
        have hfin := subset_othLocList_append_left
          (List.map (strictTransform ((pushed hres hno T j hj I₀ E₀ s hpr).map n)
            ((pushed hres hno T j hj I₀ E₀ s hpr).center n))
            ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ n))
          [exceptionalIdeal ((pushed hres hno T j hj I₀ E₀ s hpr).map n)
            ((pushed hres hno T j hj I₀ E₀ s hpr).center n)] j i hlen hij
        rw [hentry] at hfin
        show ⇑(pushedEmb hres hno T j hj I₀ E₀ s hpr (n + 1)) y ∈
          otherLocusOfList ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ (n + 1)) j
        rw [BlowupData.bdry_succ]
        exact hfin hstep
      · have hDe : D = exceptionalIdeal (s.blowupMap n) (s.center n) := by
          simpa using hD'
        subst hDe
        rw [exceptionalIdeal_eq] at hxD
        have hxD' : ⇑(s.blowupMap n) x ∈ (((s.center n).support) : Set _) :=
          (Scheme.IdealSheafData.mem_support_comap ..).1 hxD
        have hjlen : j < (List.map
            (strictTransform ((pushed hres hno T j hj I₀ E₀ s hpr).map n)
              ((pushed hres hno T j hj I₀ E₀ s hpr).center n))
            ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ n)).length := by
          rw [List.length_map, BlowupData.bdry_length]
          omega
        have hmem : ⇑(pushedEmb hres hno T j hj I₀ E₀ s hpr (n + 1)) x ∈
            ((exceptionalIdeal ((pushed hres hno T j hj I₀ E₀ s hpr).map n)
              ((pushed hres hno T j hj I₀ E₀ s hpr).center n)).support : Set _) := by
          rw [exceptionalIdeal_eq]
          refine (Scheme.IdealSheafData.mem_support_comap ..).2 ?_
          rw [hmapeq x]
          exact (Set.ext_iff.1 hcenter (⇑(s.blowupMap n) x)).2 hxD'
        show ⇑(pushedEmb hres hno T j hj I₀ E₀ s hpr (n + 1)) x ∈
          otherLocusOfList ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ (n + 1)) j
        rw [BlowupData.bdry_succ]
        exact subset_othLocList_append_right _ _ j hjlen hmem

private theorem seqTop_boundary (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (lowerTop T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).IsMarked
      T.structMap T.ideal T.mult T.boundary) (t : ℕ) :
    (seqTop hres hno T j hj s hpr hmk).boundary t =
      (pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).bdry T.boundary t :=
  BlowupData.toMarkedData_boundary _ _ _ _ _ hmk t

private theorem seqPre_boundary (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).IsMarked
      T.structMap T.ideal T.mult T.boundary) (t : ℕ) :
    (seqPre hres hno T j hj hb s hpr hmk).boundary t =
      (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj)
          (lowerBdryPre T j hj) s hpr)).bdry T.boundary t :=
  BlowupData.toMarkedData_boundary _ _ _ _ _ hmk t

private theorem bdry_prepend_eq (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) (t : ℕ) :
    (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj)
          (lowerBdryPre T j hj) s hpr)).bdry T.boundary (t + 1) =
      (pushed hres hno T j hj (lowerIdealPre T j hj)
        (lowerBdryPre T j hj) s hpr).bdry (lowerBdryPre T j hj) t := by
  induction t with
  | zero =>
      rw [bdry_prepend_pushedPre_one, BlowupData.bdry_zero]
  | succ m ih =>
      rw [BlowupData.bdry_succ, ih, BlowupData.bdry_succ, BlowupData.prepend_map_succ,
        BlowupData.prepend_center_succ]
      rfl

theorem boundaryLocus_subset_top (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (lowerTop T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).IsMarked
      T.structMap T.ideal T.mult T.boundary) (t : ℕ) (ht : t < s.length) :
    MarkedBlowupSeq.boundaryLocus s t ⊆
      ⇑(pushedEmb hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr t) ⁻¹'
        MarkedBlowupSeq.otherBoundaryLocus (seqTop hres hno T j hj s hpr hmk) j t := by
  have hLB : lowerBdryTop T = T.boundary := by simp [lowerBdryTop_eq]
  have hjE : j < (lowerBdryTop T).length := by
    rw [hLB]
    exact hj
  have hmain := boundaryLocus_subset_bdry hres hno T j hj (lowerIdealTop T) (lowerBdryTop T)
    s hpr hjE t (le_of_lt ht)
  have h1 : (seqTop hres hno T j hj s hpr hmk).boundary t =
      (pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).bdry
        (lowerBdryTop T) t := by
    rw [seqTop_boundary]
    exact congrArg
      (fun E => (pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).bdry E t)
      hLB.symm
  have hset : MarkedBlowupSeq.otherBoundaryLocus (seqTop hres hno T j hj s hpr hmk) j t
      = otherLocusOfList ((pushed hres hno T j hj (lowerIdealTop T) (lowerBdryTop T) s hpr).bdry
          (lowerBdryTop T) t) j :=
    (otherBoundaryLocus_eq _ j t).trans (congrArg (fun L => otherLocusOfList L j) h1)
  rw [hset]
  exact hmain

theorem boundaryLocus_subset_pre (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).IsMarked
      T.structMap T.ideal T.mult T.boundary) (t : ℕ) (ht : t < s.length) :
    MarkedBlowupSeq.boundaryLocus s t ⊆
      ⇑(pushedEmb hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr t) ⁻¹'
        MarkedBlowupSeq.otherBoundaryLocus (seqPre hres hno T j hj hb s hpr hmk) j (t + 1) := by
  have hjE : j < (lowerBdryPre T j hj).length := by
    show j < (List.map (strictTransform (𝟙 T.scheme) (preIdeal T j hj))
      (List.map (fun D => D.comap (𝟙 T.scheme)) T.boundary) ++
      [exceptionalIdeal (𝟙 T.scheme) (preIdeal T j hj)]).length
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  have hmain := boundaryLocus_subset_bdry hres hno T j hj (lowerIdealPre T j hj)
    (lowerBdryPre T j hj) s hpr hjE t (le_of_lt ht)
  have h1 : (seqPre hres hno T j hj hb s hpr hmk).boundary (t + 1) =
      (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).bdry
        (lowerBdryPre T j hj) t := by
    rw [seqPre_boundary, bdry_prepend_eq]
  have hset : MarkedBlowupSeq.otherBoundaryLocus (seqPre hres hno T j hj hb s hpr hmk) j (t + 1)
      = otherLocusOfList ((pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj)
          s hpr).bdry (lowerBdryPre T j hj) t) j :=
    (otherBoundaryLocus_eq _ j (t + 1)).trans (congrArg (fun L => otherLocusOfList L j) h1)
  rw [hset]
  exact hmain

end DivisorRedStep

end Hironaka

end
