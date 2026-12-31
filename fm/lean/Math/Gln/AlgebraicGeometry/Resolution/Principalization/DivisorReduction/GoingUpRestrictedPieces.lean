import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupChartRules
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SmoothBaseChangeSNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.ClopenGoingUp
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedRestrict
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpBasics
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.AmbientTower
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ComponentsAlongSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqLevels
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

namespace DivisorRedStep

variable (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)

def piece (U₀ : (s.toBlowupSeq.obj 0).Opens) :
    (t : ℕ) → (s.toBlowupSeq.obj t).Opens
  | 0 => U₀
  | t + 1 => s.toBlowupSeq.blowupMap t ⁻¹ᵁ piece U₀ t

@[simp]
theorem piece_zero (U₀ : (s.toBlowupSeq.obj 0).Opens) :
    piece T j hj I₀ E₀ s U₀ 0 = U₀ := rfl

theorem piece_succ (U₀ : (s.toBlowupSeq.obj 0).Opens) (t : ℕ) :
    piece T j hj I₀ E₀ s U₀ (t + 1) =
      s.toBlowupSeq.blowupMap t ⁻¹ᵁ piece T j hj I₀ E₀ s U₀ t := rfl

def restrictedMap (U₀ : (s.toBlowupSeq.obj 0).Opens) (t : ℕ) :
    (↑(piece T j hj I₀ E₀ s U₀ (t + 1)) : Scheme.{u}) ⟶
      (↑(piece T j hj I₀ E₀ s U₀ t) : Scheme.{u}) :=
  s.toBlowupSeq.blowupMap t ∣_ piece T j hj I₀ E₀ s U₀ t

theorem restrictedMap_comp_ι (U₀ : (s.toBlowupSeq.obj 0).Opens) (t : ℕ) :
    restrictedMap T j hj I₀ E₀ s U₀ t ≫ (piece T j hj I₀ E₀ s U₀ t).ι =
      (piece T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ s.toBlowupSeq.blowupMap t :=
  AlgebraicGeometry.morphismRestrict_ι (s.toBlowupSeq.blowupMap t)
    (piece T j hj I₀ E₀ s U₀ t)

theorem isClosed_piece (U₀ : (s.toBlowupSeq.obj 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSeq.obj 0)))) (t : ℕ) :
    IsClosed ((piece T j hj I₀ E₀ s U₀ t : Set ↥(s.toBlowupSeq.obj t))) := by
  induction t with
  | zero => exact hU
  | succ n ih =>
      have hV : IsOpen ((piece T j hj I₀ E₀ s U₀ n : Set ↥(s.toBlowupSeq.obj n))ᶜ) :=
        ih.isOpen_compl
      have h2 : IsOpen
          (((s.toBlowupSeq.blowupMap n ⁻¹ᵁ
              (⟨(piece T j hj I₀ E₀ s U₀ n : Set ↥(s.toBlowupSeq.obj n))ᶜ, hV⟩ :
                (s.toBlowupSeq.obj n).Opens)) : (s.toBlowupSeq.obj (n + 1)).Opens) :
            Set ↥(s.toBlowupSeq.obj (n + 1))) :=
        TopologicalSpace.Opens.isOpen _
      have hop : IsOpen ((piece T j hj I₀ E₀ s U₀ (n + 1) :
          Set ↥(s.toBlowupSeq.obj (n + 1)))ᶜ) := h2
      exact isOpen_compl_iff.mp hop

theorem smooth_piece_structMap (U₀ : (s.toBlowupSeq.obj 0).Opens)
    (hV : (lowerTriple T j hj I₀ E₀).Valid) (t : ℕ) (ht : t ≤ s.toBlowupSeq.length) :
    AlgebraicGeometry.Smooth ((piece T j hj I₀ E₀ s U₀ t).ι ≫ s.stageMap t) := by
  have : AlgebraicGeometry.Smooth (s.stageMap t) :=
    MarkedBlowupSeq.smooth_stageMap effectiveCartierNoComponent hV s t ht
  infer_instance

theorem support_center_comap_piece_subset_coSupport (U₀ : (s.toBlowupSeq.obj 0).Opens)
    (_hV : (lowerTriple T j hj I₀ E₀).Valid) (t : ℕ) (ht : t < s.toBlowupSeq.length) :
    (((s.toBlowupSeq.center t).comap (piece T j hj I₀ E₀ s U₀ t).ι).support : Set _) ⊆
      coSupport ((s.ideal t).comap (piece T j hj I₀ E₀ s U₀ t).ι) T.mult := by
  intro y hy
  have hy0 : y ∈ ((s.toBlowupSeq.center t).comap (piece T j hj I₀ E₀ s U₀ t).ι).support := hy
  have hy1 : (piece T j hj I₀ E₀ s U₀ t).ι.base y ∈ (s.toBlowupSeq.center t).support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at hy0
    exact hy0
  have hy2 : (piece T j hj I₀ E₀ s U₀ t).ι.base y ∈
      ((s.toBlowupSeq.center t).support : Set ↥(s.toBlowupSeq.obj t)) := hy1
  have hc : (piece T j hj I₀ E₀ s U₀ t).ι.base y ∈ coSupport (s.ideal t) T.mult :=
    s.center_order t ht hy2
  have hord : (T.mult : ℕ∞) ≤
      orderAt (s.ideal t) ((piece T j hj I₀ E₀ s U₀ t).ι.base y) :=
    (mem_coSupport_iff _ _ _).1 hc
  refine (mem_coSupport_iff _ _ _).2 ?_
  rw [orderAt_comap_of_isOpenImmersion]
  exact hord

theorem divisorReduction_lemma13 (U₀ : (s.toBlowupSeq.obj 0).Opens)
    (hV : (lowerTriple T j hj I₀ E₀).Valid) (t : ℕ) (ht : t < s.toBlowupSeq.length) :
    CoordinatesDef1 ((piece T j hj I₀ E₀ s U₀ t).ι ≫ s.stageMap t)
      ((s.toBlowupSeq.center t).comap (piece T j hj I₀ E₀ s U₀ t).ι)
      (List.map (fun D => D.comap (piece T j hj I₀ E₀ s U₀ t).ι) (s.boundary t)) := by
  have : AlgebraicGeometry.Smooth (s.stageMap t) :=
    MarkedBlowupSeq.smooth_stageMap effectiveCartierNoComponent hV s t (le_of_lt ht)
  have hZE : CoordinatesDef1 (s.stageMap t) (s.toBlowupSeq.center t) (s.boundary t) := by
    rw [MarkedBlowupSeq.stageMap_eq]
    exact s.markedOrderReductionField1 t ht
  exact coordinates_lemma4 (s.stageMap t) (piece T j hj I₀ E₀ s U₀ t).ι
    (s.toBlowupSeq.center t) (s.boundary t) hZE

theorem boundary_comap_piece_succ (U₀ : (s.toBlowupSeq.obj 0).Opens)
    (hV : (lowerTriple T j hj I₀ E₀).Valid) (t : ℕ) (ht : t < s.toBlowupSeq.length) :
    List.map (fun D => D.comap (piece T j hj I₀ E₀ s U₀ (t + 1)).ι) (s.boundary (t + 1)) =
      List.map
          (strictTransform (restrictedMap T j hj I₀ E₀ s U₀ t)
            ((s.toBlowupSeq.center t).comap (piece T j hj I₀ E₀ s U₀ t).ι))
          (List.map (fun D => D.comap (piece T j hj I₀ E₀ s U₀ t).ι) (s.boundary t)) ++
        [exceptionalIdeal (restrictedMap T j hj I₀ E₀ s U₀ t)
            ((s.toBlowupSeq.center t).comap (piece T j hj I₀ E₀ s U₀ t).ι)] := by
  have : AlgebraicGeometry.IsNoetherian (s.toBlowupSeq.obj (t + 1)) :=
    MarkedBlowupSeq.isNoetherian_obj effectiveCartierNoComponent hV s (t + 1) ht
  have : AlgebraicGeometry.IsLocallyNoetherian (s.toBlowupSeq.obj (t + 1)) := inferInstance
  have hex : (exceptionalIdeal (s.toBlowupSeq.blowupMap t) (s.toBlowupSeq.center t)).comap
        (piece T j hj I₀ E₀ s U₀ (t + 1)).ι =
      exceptionalIdeal (restrictedMap T j hj I₀ E₀ s U₀ t)
        ((s.toBlowupSeq.center t).comap (piece T j hj I₀ E₀ s U₀ t).ι) :=
    restrictIdeal_exceptionalIdeal (s.toBlowupSeq.blowupMap t) (s.toBlowupSeq.center t)
      (piece T j hj I₀ E₀ s U₀ t)
  have hst : ∀ D : (s.toBlowupSeq.obj t).IdealSheafData,
      (strictTransform (s.toBlowupSeq.blowupMap t) (s.toBlowupSeq.center t) D).comap
          (piece T j hj I₀ E₀ s U₀ (t + 1)).ι =
        strictTransform (restrictedMap T j hj I₀ E₀ s U₀ t)
          ((s.toBlowupSeq.center t).comap (piece T j hj I₀ E₀ s U₀ t).ι)
          (D.comap (piece T j hj I₀ E₀ s U₀ t).ι) := fun D =>
    restrictIdeal_strictTransform_base (s.toBlowupSeq.blowupMap t) (s.toBlowupSeq.center t) D
      (piece T j hj I₀ E₀ s U₀ t)
  rw [s.boundary_succ t ht]
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, hex]
  congr 1
  exact List.map_congr_left fun D _ => hst D

section Pushed

variable (hres : BlowupRestrictsToClosedSubscheme.{u}) (hno : BlowupOfNoetherianIsNoetherian.{u})

def restrictedEmb [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (U₀ : (s.toBlowupSeq.obj 0).Opens) (t : ℕ) :
    (↑(piece T j hj I₀ E₀ s U₀ t) : Scheme.{u}) ⟶ (pushed hres hno T j hj I₀ E₀ s hpr).obj t :=
  (piece T j hj I₀ E₀ s U₀ t).ι ≫ pushedEmb hres hno T j hj I₀ E₀ s hpr t

theorem restrictedEmb_def [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (U₀ : (s.toBlowupSeq.obj 0).Opens) (t : ℕ) :
    restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t =
      (piece T j hj I₀ E₀ s U₀ t).ι ≫ pushedEmb hres hno T j hj I₀ E₀ s hpr t := rfl

theorem isClosedImmersion_restrictedEmb [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (U₀ : (s.toBlowupSeq.obj 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSeq.obj 0)))) (t : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t) := by
  have hι : AlgebraicGeometry.IsClosedImmersion (piece T j hj I₀ E₀ s U₀ t).ι :=
    Scheme.Opens.isClosedImmersion_ι_of_isClosed (piece T j hj I₀ E₀ s U₀ t)
      (isClosed_piece T j hj I₀ E₀ s U₀ hU t)
  have hemb : AlgebraicGeometry.IsClosedImmersion (pushedEmb hres hno T j hj I₀ E₀ s hpr t) :=
    isClosedImmersion_pushedEmb_of_properCenters hres hno T j hj I₀ E₀ s hpr t
  rw [restrictedEmb_def]
  exact @IsClosedImmersion.comp _ _ _ _ _ hι hemb

theorem restrictedEmb_comp_pushedMap [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (U₀ : (s.toBlowupSeq.obj 0).Opens) (t : ℕ) :
    restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ (t + 1) ≫
        (pushed hres hno T j hj I₀ E₀ s hpr).map t =
      restrictedMap T j hj I₀ E₀ s U₀ t ≫ restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t := by
  have h1 := pushedEmb_comp_map hres hno T j hj I₀ E₀ s hpr t
  have h2 := restrictedMap_comp_ι T j hj I₀ E₀ s U₀ t
  have e1 : restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ (t + 1) ≫
        (pushed hres hno T j hj I₀ E₀ s hpr).map t =
      (piece T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (pushedEmb hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (pushed hres hno T j hj I₀ E₀ s hpr).map t) := by
    rw [restrictedEmb_def]
    exact Category.assoc _ _ _
  have e2 : (piece T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (pushedEmb hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (pushed hres hno T j hj I₀ E₀ s hpr).map t) =
      (piece T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (s.toBlowupSeq.blowupMap t ≫ pushedEmb hres hno T j hj I₀ E₀ s hpr t) :=
    congrArg (fun g => (piece T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ g) h1
  have e3 : (piece T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (s.toBlowupSeq.blowupMap t ≫ pushedEmb hres hno T j hj I₀ E₀ s hpr t) =
      ((piece T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ s.toBlowupSeq.blowupMap t) ≫
        pushedEmb hres hno T j hj I₀ E₀ s hpr t := (Category.assoc _ _ _).symm
  have e4 : ((piece T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ s.toBlowupSeq.blowupMap t) ≫
        pushedEmb hres hno T j hj I₀ E₀ s hpr t =
      (restrictedMap T j hj I₀ E₀ s U₀ t ≫ (piece T j hj I₀ E₀ s U₀ t).ι) ≫
        pushedEmb hres hno T j hj I₀ E₀ s hpr t :=
    congrArg (fun f => f ≫ pushedEmb hres hno T j hj I₀ E₀ s hpr t) h2.symm
  have e5 : (restrictedMap T j hj I₀ E₀ s U₀ t ≫ (piece T j hj I₀ E₀ s U₀ t).ι) ≫
        pushedEmb hres hno T j hj I₀ E₀ s hpr t =
      restrictedMap T j hj I₀ E₀ s U₀ t ≫ restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t := by
    rw [restrictedEmb_def]
    exact Category.assoc _ _ _
  exact e1.trans (e2.trans (e3.trans (e4.trans e5)))

theorem restrictedEmb_comp_pushedStructMap [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (U₀ : (s.toBlowupSeq.obj 0).Opens) (t : ℕ) :
    restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        pushedStructMap hres hno T j hj I₀ E₀ s hpr t =
      (piece T j hj I₀ E₀ s U₀ t).ι ≫ s.stageMap t := by
  have h1 : pushedEmb hres hno T j hj I₀ E₀ s hpr t ≫
      (pushed hres hno T j hj I₀ E₀ s hpr).proj t =
      s.toBlowupSeq.structMap t ≫ divEmb T j hj I₀ E₀ :=
    pushedEmb_comp_proj hres hno T j hj I₀ E₀ s hpr t
  have h2 : (s.toBlowupSeq.structMap t ≫ divEmb T j hj I₀ E₀) ≫ T.structMap = s.stageMap t :=
    (Category.assoc (s.toBlowupSeq.structMap t) (divEmb T j hj I₀ E₀) T.structMap).trans
      (MarkedBlowupSeq.stageMap_eq s t).symm
  have h3 : (pushedEmb hres hno T j hj I₀ E₀ s hpr t ≫
      (pushed hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.structMap = s.stageMap t := by
    rw [h1]
    exact h2
  have key : pushedEmb hres hno T j hj I₀ E₀ s hpr t ≫
      pushedStructMap hres hno T j hj I₀ E₀ s hpr t = s.stageMap t :=
    (Category.assoc (pushedEmb hres hno T j hj I₀ E₀ s hpr t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).proj t) T.structMap).symm.trans h3
  have e1 : restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        pushedStructMap hres hno T j hj I₀ E₀ s hpr t =
      (piece T j hj I₀ E₀ s U₀ t).ι ≫
        (pushedEmb hres hno T j hj I₀ E₀ s hpr t ≫
          pushedStructMap hres hno T j hj I₀ E₀ s hpr t) := by
    rw [restrictedEmb_def]
    exact Category.assoc _ _ _
  exact e1.trans (congrArg (fun g => (piece T j hj I₀ E₀ s U₀ t).ι ≫ g) key)

theorem ker_restrictedEmb_succ [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (U₀ : (s.toBlowupSeq.obj 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSeq.obj 0)))) (t : ℕ)
    (ht : t < s.toBlowupSeq.length) :
    Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ (t + 1)) =
      strictTransform ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
        ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t)) := by
  have hlen : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.length = s.toBlowupSeq.length := by
    rw [MarkedBlowupData.ofMarkedSeq_toBlowupData, BlowupData.ofSeq_length]
  have htlt : t < (MarkedBlowupData.ofMarkedSeq s).toBlowupData.length := by
    rw [hlen]; exact ht
  have htle : t + 1 ≤ (MarkedBlowupData.ofMarkedSeq s).toBlowupData.length := htlt
  have : AlgebraicGeometry.IsNoetherian
      ((pushed hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
    isNoetherian_ambientTower_obj (T.boundary.get ⟨j, hj⟩).subschemeι
      (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr (t + 1) htle
  have : AlgebraicGeometry.IsLocallyNoetherian
      ((pushed hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) := inferInstance
  have hker : Scheme.Hom.ker (pushedEmb hres hno T j hj I₀ E₀ s hpr (t + 1)) =
      strictTransform ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
        ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (pushedEmb hres hno T j hj I₀ E₀ s hpr t)) :=
    ker_ambientEmb_succ (T.boundary.get ⟨j, hj⟩).subschemeι
      (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr t htlt
  have h := ker_clopen_eq_strictTransform
      (pushedEmb hres hno T j hj I₀ E₀ s hpr t)
      (pushedEmb hres hno T j hj I₀ E₀ s hpr (t + 1))
      (s.toBlowupSeq.blowupMap t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
      (pushedEmb_comp_map hres hno T j hj I₀ E₀ s hpr t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
      (piece T j hj I₀ E₀ s U₀ t) (isClosed_piece T j hj I₀ E₀ s U₀ hU t) hker
  rw [restrictedEmb_def, restrictedEmb_def, piece_succ]
  exact h

private theorem support_ideal_subset_piece (U₀ : (s.toBlowupSeq.obj 0).Opens)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSeq.obj 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSeq.obj 0))) :
    ∀ t : ℕ, t ≤ s.toBlowupSeq.length →
      (((s.ideal t).support : Set ↥(s.toBlowupSeq.obj t))) ⊆
        ((piece T j hj I₀ E₀ s U₀ t : Set ↥(s.toBlowupSeq.obj t))) := by
  intro t
  induction t with
  | zero =>
      intro _
      exact hsupp
  | succ n ih =>
      intro hn
      have hn' : n < s.toBlowupSeq.length := hn
      have h1 := s.support_ideal_succ_subset n hn'
      have h2 := ih (le_of_lt hn')
      intro x hx
      have hx1 : (s.toBlowupSeq.blowupMap n).base x ∈
          (((s.ideal n).support : Set ↥(s.toBlowupSeq.obj n))) := h1 hx
      exact h2 hx1

private theorem support_center_subset_piece (U₀ : (s.toBlowupSeq.obj 0).Opens) (hm : 1 ≤ T.mult)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSeq.obj 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSeq.obj 0)))
    (t : ℕ) (ht : t < s.toBlowupSeq.length) :
    (((s.toBlowupSeq.center t).support : Set ↥(s.toBlowupSeq.obj t))) ⊆
      ((piece T j hj I₀ E₀ s U₀ t : Set ↥(s.toBlowupSeq.obj t))) := by
  intro x hx
  have h1 : x ∈ coSupport (s.ideal t) T.mult := s.center_order t ht hx
  have h2 : x ∈ coSupport (s.ideal t) 1 :=
    coSupport_subset_coSupport_of_le (s.ideal t) hm h1
  have h3 : x ∈ (s.ideal t).support := (mem_coSupport_one_iff _ _).1 h2
  have h4 : x ∈ (((s.ideal t).support : Set ↥(s.toBlowupSeq.obj t))) := h3
  exact support_ideal_subset_piece T j hj I₀ E₀ s U₀ hsupp t (le_of_lt ht) h4

private theorem imageIdeal_comp_of_eq {S X P : Scheme.{u}} (ι : S ⟶ X) (emb : X ⟶ P)
    (J : S.IdealSheafData) (Z : X.IdealSheafData) (hJ : imageIdeal ι J = Z) :
    imageIdeal (ι ≫ emb) J = imageIdeal emb Z := by
  subst hJ
  exact Scheme.IdealSheafData.map_comp J ι emb

theorem pushed_center_eq_imageIdeal_restricted [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (U₀ : (s.toBlowupSeq.obj 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSeq.obj 0)))) (hm : 1 ≤ T.mult)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSeq.obj 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSeq.obj 0)))
    (t : ℕ) (ht : t < s.toBlowupSeq.length) :
    (pushed hres hno T j hj I₀ E₀ s hpr).center t =
      imageIdeal (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t)
        ((s.toBlowupSeq.center t).comap (piece T j hj I₀ E₀ s U₀ t).ι) := by
  have hcl : IsClosed ((piece T j hj I₀ E₀ s U₀ t : Set ↥(s.toBlowupSeq.obj t))) :=
    isClosed_piece T j hj I₀ E₀ s U₀ hU t
  have : AlgebraicGeometry.IsClosedImmersion (piece T j hj I₀ E₀ s U₀ t).ι :=
    Scheme.Opens.isClosedImmersion_ι_of_isClosed _ hcl
  have hsub : (((s.toBlowupSeq.center t).support : Set ↥(s.toBlowupSeq.obj t))) ⊆
      ((piece T j hj I₀ E₀ s U₀ t : Set ↥(s.toBlowupSeq.obj t))) :=
    support_center_subset_piece T j hj I₀ E₀ s U₀ hm hsupp t ht
  have h1 : imageIdeal (piece T j hj I₀ E₀ s U₀ t).ι
        ((s.toBlowupSeq.center t).comap (piece T j hj I₀ E₀ s U₀ t).ι)
      = s.toBlowupSeq.center t :=
    imageIdeal_restrictIdeal_eq_self (s.toBlowupSeq.center t)
      (piece T j hj I₀ E₀ s U₀ t) hcl hsub
  rw [pushed_center_eq_imageIdeal_pushedEmb, restrictedEmb_def]
  exact (imageIdeal_comp_of_eq (piece T j hj I₀ E₀ s U₀ t).ι
    (pushedEmb hres hno T j hj I₀ E₀ s hpr t)
    ((s.toBlowupSeq.center t).comap (piece T j hj I₀ E₀ s U₀ t).ι)
    (s.toBlowupSeq.center t) h1).symm

end Pushed

end DivisorRedStep

end Hironaka

end
