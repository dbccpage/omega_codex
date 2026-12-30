import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SmoothBaseChangeSNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderArithmetic
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedCenterFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedShape
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepRules
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpTransport
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.PushedKernel
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderCompareSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.AmbientTower
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ComponentsAlongSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.OneStep
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqLevels
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.TransportedDivisor
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

private theorem not_coe_add_one_le (n : ℕ) : ¬ ((n : ℕ∞) + 1 ≤ (n : ℕ∞)) := by
  rw [ENat.add_one_le_iff (ENat.natCast_ne_top n)]
  exact lt_irrefl _

private def strictTransformIter {X : Scheme.{u}} (d : BlowupData X)
    (A0 : (d.obj 0).IdealSheafData) (t : ℕ) : (d.obj t).IdealSheafData :=
  Nat.rec (motive := fun n => (d.obj n).IdealSheafData) A0
    (fun n ih => strictTransform (d.map n) (d.center n) ih) t

private theorem strictTransformIter_succ {X : Scheme.{u}} (d : BlowupData X)
    (A0 : (d.obj 0).IdealSheafData) (t : ℕ) :
    strictTransformIter d A0 (t + 1) =
      strictTransform (d.map t) (d.center t) (strictTransformIter d A0 t) := rfl

private theorem length_le_length_boundary {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : MarkedBlowupSeq p I m E) (n : ℕ) :
    n ≤ S.length → E.length ≤ (S.boundary n).length := by
  induction n with
  | zero =>
    intro _
    simp [S.boundary_zero]
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 : (S.boundary (n + 1)).length = (S.boundary n).length + 1 := by
      rw [S.boundary_succ n (by omega)]
      simp
    omega

private theorem boundary_zero_get {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : MarkedBlowupSeq p I m E) (j : ℕ) (hj : j < E.length)
    (h : j < (S.boundary 0).length) :
    (S.boundary 0).get ⟨j, h⟩ = (E.get ⟨j, hj⟩).comap S.isoZero.hom := by
  have hb := S.boundary_zero
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_of_eq hb h, List.getElem_map]

private theorem boundary_succ_get {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : MarkedBlowupSeq p I m E) (j n : ℕ) (hn : n < S.length)
    (hjn : j < (S.boundary n).length) (h : j < (S.boundary (n + 1)).length) :
    (S.boundary (n + 1)).get ⟨j, h⟩ =
      strictTransform (S.blowupMap n) (S.center n) ((S.boundary n).get ⟨j, hjn⟩) := by
  have hb := S.boundary_succ n hn
  have hlen : j < (List.map (strictTransform (S.blowupMap n) (S.center n))
      (S.boundary n)).length := by
    rw [List.length_map]
    exact hjn
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_of_eq hb h]
  simp [List.getElem_append_left hlen]

private theorem pow_preIdeal_mul_lowerIdealPre (T : MarkedTriple.{u}) (hV : T.Valid) (j : ℕ)
    (hj : j < T.boundary.length) :
    DivisorRedStep.preIdeal T j hj ^ T.mult * DivisorRedStep.lowerIdealPre T j hj = T.ideal := by
  obtain ⟨J, hJ⟩ := exists_mul_pow_preIdeal_eq_ideal T hV j hj
  have hex : exceptionalIdeal (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj)
      = DivisorRedStep.preIdeal T j hj := by
    rw [exceptionalIdeal_eq, Scheme.IdealSheafData.comap_id]
  have hA : (T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme) = T.ideal := by
    rw [Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id]
  have h1 : ∃ B, exceptionalIdeal (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj) ^ T.mult * B
      = (T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme) := by
    refine ⟨J, ?_⟩
    rw [hex, hA]
    exact hJ
  have h2 := pow_mul_twist ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
    (exceptionalIdeal (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj)) T.mult h1
  rw [hex, hA] at h2
  unfold DivisorRedStep.lowerIdealPre
  rw [hex, hA]
  exact h2

theorem support_pushforward_eq_image_support {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (Z : S.IdealSheafData) :
    (↑(imageIdeal ι Z).support : Set ↥X) = ⇑ι '' (↑Z.support : Set ↥S) :=
  support_imageIdeal_eq_image_support ι Z

namespace TransportedDivisor

theorem support_transported {X : Scheme.{u}} (d : BlowupData X) (B : (d.obj 0).IdealSheafData)
    (t : ℕ) :
    (↑(transported d B t).support : Set ↥(d.obj t)) =
      ⇑(d.proj t ≫ d.isoZero.inv) ⁻¹' (↑B.support : Set ↥(d.obj 0)) := by
  induction t with
  | zero =>
    have h0 : d.proj 0 ≫ d.isoZero.inv = 𝟙 (d.obj 0) := by
      rw [BlowupData.proj_zero]
      exact d.isoZero.hom_inv_id
    rw [transported_zero, h0]
    ext x
    simp only [Set.mem_preimage, Scheme.Hom.id_base, TopCat.id_app]
  | succ t ih =>
    have hcomp : d.proj (t + 1) ≫ d.isoZero.inv
        = d.map t ≫ (d.proj t ≫ d.isoZero.inv) := by
      rw [BlowupData.proj_succ, Category.assoc]
    ext x
    rw [transported_succ]
    have hmem : x ∈ (↑((transported d B t).comap (d.map t)).support :
          Set ↥(d.obj (t + 1))) ↔
        d.map t x ∈ (↑(transported d B t).support : Set ↥(d.obj t)) :=
      Scheme.IdealSheafData.mem_support_comap
    rw [hmem, ih, hcomp]
    simp only [Set.mem_preimage, Scheme.Hom.comp_apply]

end TransportedDivisor

namespace DivisorRedStep

theorem disjoint_support_lowerIdealPre_preIdeal (T : MarkedTriple.{u}) (hV : T.Valid)
    (hord : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) :
    Disjoint ((lowerIdealPre T j hj).support : Set ↥T.scheme)
      ((preIdeal T j hj).support : Set ↥T.scheme) := by
  have := hV.charZero
  have := hV.smooth
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hkey := pow_preIdeal_mul_lowerIdealPre T hV j hj
  have ha : 1 ≤ orderAt (preIdeal T j hj) x :=
    (one_le_orderAt_iff_mem_support _ _).2 hx2
  have hbb : 1 ≤ orderAt (lowerIdealPre T j hj) x :=
    (one_le_orderAt_iff_mem_support _ _).2 hx1
  have h3 : orderAt T.ideal x
      = (T.mult : ℕ∞) * orderAt (preIdeal T j hj) x
        + orderAt (lowerIdealPre T j hj) x := by
    rw [← hkey, orderAt_mul T.base T.structMap, orderAt_pow T.base T.structMap]
  have hm : (T.mult : ℕ∞) ≤ (T.mult : ℕ∞) * orderAt (preIdeal T j hj) x := by
    calc (T.mult : ℕ∞) = (T.mult : ℕ∞) * 1 := (mul_one _).symm
      _ ≤ (T.mult : ℕ∞) * orderAt (preIdeal T j hj) x := by gcongr
  have hfinal : (T.mult : ℕ∞) + 1 ≤ orderAt T.ideal x := by
    rw [h3]
    exact add_le_add hm hbb
  exact not_coe_add_one_le T.mult (le_trans hfinal (hord x))

private theorem pushed_isoZero_hom (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) :
    (pushed hres hno T j hj I₀ E₀ s hpr).isoZero.hom = 𝟙 T.scheme :=
  congrArg Iso.hom (ambientTower_isoZero (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr)

private theorem pushed_isoZero_inv (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) :
    (pushed hres hno T j hj I₀ E₀ s hpr).isoZero.inv = 𝟙 T.scheme :=
  congrArg Iso.inv (ambientTower_isoZero (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr)

private theorem pushed_proj_zero_comp_structMap (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) :
    (pushed hres hno T j hj I₀ E₀ s hpr).proj 0 ≫ T.structMap = T.structMap := by
  have h1 : (pushed hres hno T j hj I₀ E₀ s hpr).proj 0 = 𝟙 T.scheme :=
    (BlowupData.proj_zero _).trans (pushed_isoZero_hom hres hno T j hj I₀ E₀ s hpr)
  rw [h1]
  exact Category.id_comp T.structMap

private theorem pushed_proj_comp_isoZero_inv (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) (n : ℕ) :
    (pushed hres hno T j hj I₀ E₀ s hpr).proj n ≫
        (pushed hres hno T j hj I₀ E₀ s hpr).isoZero.inv
      = (pushed hres hno T j hj I₀ E₀ s hpr).proj n := by
  rw [pushed_isoZero_inv hres hno T j hj I₀ E₀ s hpr]
  exact Category.comp_id ((pushed hres hno T j hj I₀ E₀ s hpr).proj n)

private theorem seqPre_length_eq_succ (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).IsMarked
      T.structMap T.ideal T.mult T.boundary) :
    (seqPre hres hno T j hj hb s hpr hmk).length = s.length + 1 := by
  have h1 : (BlowupData.prepend (preIdeal T j hj) hb
      (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).length
      = s.length + 1 := by
    rw [BlowupData.prepend_length,
      pushed_length hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr]
  exact h1

private theorem seqPre_blowupMap_eq (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).IsMarked
      T.structMap T.ideal T.mult T.boundary) (n : ℕ) :
    (seqPre hres hno T j hj hb s hpr hmk).blowupMap n =
      (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).map n :=
  MarkedBlowupData.toMarkedSeq_blowupMap
    ((BlowupData.prepend (preIdeal T j hj) hb
      (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).toMarkedData
      T.structMap T.ideal T.mult T.boundary hmk) n

private theorem seqPre_center_eq (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).IsMarked
      T.structMap T.ideal T.mult T.boundary) (n : ℕ) :
    (seqPre hres hno T j hj hb s hpr hmk).center n =
      (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).center n :=
  MarkedBlowupData.toMarkedSeq_center
    ((BlowupData.prepend (preIdeal T j hj) hb
      (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).toMarkedData
      T.structMap T.ideal T.mult T.boundary hmk) n

private theorem seqPre_blowupMap_zero (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).IsMarked
      T.structMap T.ideal T.mult T.boundary) :
    (seqPre hres hno T j hj hb s hpr hmk).blowupMap 0 = 𝟙 T.scheme := by
  rw [seqPre_blowupMap_eq hres hno T j hj hb s hpr hmk 0, BlowupData.prepend_map_zero]
  exact pushed_isoZero_hom hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr

private theorem seqPre_blowupMap_succ (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).IsMarked
      T.structMap T.ideal T.mult T.boundary) (n : ℕ) :
    (seqPre hres hno T j hj hb s hpr hmk).blowupMap (n + 1) =
      (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).map n :=
  (seqPre_blowupMap_eq hres hno T j hj hb s hpr hmk (n + 1)).trans
    (BlowupData.prepend_map_succ (preIdeal T j hj) hb
      (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr) n)

private theorem seqPre_center_zero (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).IsMarked
      T.structMap T.ideal T.mult T.boundary) :
    (seqPre hres hno T j hj hb s hpr hmk).center 0 = preIdeal T j hj :=
  (seqPre_center_eq hres hno T j hj hb s hpr hmk 0).trans
    (BlowupData.prepend_center_zero (preIdeal T j hj) hb
      (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr))

private theorem seqPre_center_succ (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).IsMarked
      T.structMap T.ideal T.mult T.boundary) (n : ℕ) :
    (seqPre hres hno T j hj hb s hpr hmk).center (n + 1) =
      (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).center n :=
  (seqPre_center_eq hres hno T j hj hb s hpr hmk (n + 1)).trans
    (BlowupData.prepend_center_succ (preIdeal T j hj) hb
      (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr) n)

private theorem seqPre_isoZero_hom (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).IsMarked
      T.structMap T.ideal T.mult T.boundary) :
    (seqPre hres hno T j hj hb s hpr hmk).isoZero.hom = 𝟙 T.scheme :=
  congrArg Iso.hom (BlowupData.prepend_isoZero (preIdeal T j hj) hb
    (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr))

private theorem seqPre_stageMap_succ (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).IsMarked
      T.structMap T.ideal T.mult T.boundary) (n : ℕ) :
    (seqPre hres hno T j hj hb s hpr hmk).stageMap (n + 1) =
      (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).proj n ≫
        T.structMap := by
  have h1 := MarkedBlowupData.toMarkedSeq_stageMap
    ((BlowupData.prepend (preIdeal T j hj) hb
      (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).toMarkedData
      T.structMap T.ideal T.mult T.boundary hmk) (n + 1)
  have h2 := BlowupData.proj_prepend_succ (preIdeal T j hj) hb
    (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr) n
  exact h1.trans (congrArg (fun f => f ≫ T.structMap) h2)

private theorem ker_pushedEmb_zero_eq_boundary_get (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).IsMarked
      T.structMap T.ideal T.mult T.boundary) :
    AlgebraicGeometry.Scheme.Hom.ker
        (pushedEmb hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr 0)
      = T.boundary.get ⟨j, hj⟩ := by
  have h2 := ker_pushedEmb_zero_pre hres hno T j hj hb s hpr hmk
  rw [seqPre_isoZero_hom hres hno T j hj hb s hpr hmk,
    seqPre_blowupMap_zero hres hno T j hj hb s hpr hmk] at h2
  have h3 : ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme)).comap (𝟙 T.scheme)
      = T.boundary.get ⟨j, hj⟩ := by
    rw [Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id]
  exact h2.trans h3

private theorem isSmoothDivisor_seqPre_boundary_get (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid) (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).IsMarked
      T.structMap T.ideal T.mult T.boundary)
    (i : ℕ) (hi : i ≤ s.length + 1)
    (h : j < ((seqPre hres hno T j hj hb s hpr hmk).boundary i).length) :
    IsSmoothDivisor ((seqPre hres hno T j hj hb s hpr hmk).stageMap i)
      (((seqPre hres hno T j hj hb s hpr hmk).boundary i).get ⟨j, h⟩) := by
  have hvl : (T.level (seqPre hres hno T j hj hb s hpr hmk) i).Valid :=
    MarkedTriple.Valid.level effectiveCartierNoComponent hV
      (seqPre hres hno T j hj hb s hpr hmk) i
      (by rw [seqPre_length_eq_succ hres hno T j hj hb s hpr hmk]; omega)
  have h2 : j < (T.level (seqPre hres hno T j hj hb s hpr hmk) i).boundary.length := by
    rw [MarkedTriple.level_boundary]
    exact h
  have h3 := isSmoothDivisor_boundary_get
    (T.level (seqPre hres hno T j hj hb s hpr hmk) i) hvl j h2
  rw [MarkedTriple.level_structMap] at h3
  exact h3

private theorem seqPre_boundary_succ_get_eq_strictTransformIter
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).IsMarked
      T.structMap T.ideal T.mult T.boundary) :
    ∀ n, n ≤ s.length →
      ∀ h : j < ((seqPre hres hno T j hj hb s hpr hmk).boundary (n + 1)).length,
        ((seqPre hres hno T j hj hb s hpr hmk).boundary (n + 1)).get ⟨j, h⟩ =
          strictTransformIter
            (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)
            (strictTransform (𝟙 T.scheme) (preIdeal T j hj)
              ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme))) n := by
  intro n
  induction n with
  | zero =>
    intro _ h
    have hz0 : j < ((seqPre hres hno T j hj hb s hpr hmk).boundary 0).length :=
      lt_of_lt_of_le hj
        (length_le_length_boundary (seqPre hres hno T j hj hb s hpr hmk) 0 (Nat.zero_le _))
    rw [boundary_succ_get (seqPre hres hno T j hj hb s hpr hmk) j 0
        (by rw [seqPre_length_eq_succ hres hno T j hj hb s hpr hmk]; omega) hz0 h,
      boundary_zero_get (seqPre hres hno T j hj hb s hpr hmk) j hj hz0,
      seqPre_isoZero_hom hres hno T j hj hb s hpr hmk,
      seqPre_blowupMap_zero hres hno T j hj hb s hpr hmk,
      seqPre_center_zero hres hno T j hj hb s hpr hmk]
    rfl
  | succ n ih =>
    intro hn h
    have hn1 : j < ((seqPre hres hno T j hj hb s hpr hmk).boundary (n + 1)).length :=
      lt_of_lt_of_le hj (length_le_length_boundary (seqPre hres hno T j hj hb s hpr hmk) (n + 1)
        (by rw [seqPre_length_eq_succ hres hno T j hj hb s hpr hmk]; omega))
    rw [boundary_succ_get (seqPre hres hno T j hj hb s hpr hmk) j (n + 1)
        (by rw [seqPre_length_eq_succ hres hno T j hj hb s hpr hmk]; omega) hn1 h,
      ih (by omega) hn1,
      seqPre_blowupMap_succ hres hno T j hj hb s hpr hmk n,
      seqPre_center_succ hres hno T j hj hb s hpr hmk n]
    rfl

private theorem proj_mem_support_of_mem_support_ideal (T : MarkedTriple.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (s : (lowerPre T j hj).Seq) :
    ∀ n, n ≤ s.length → ∀ y : ↥((MarkedBlowupData.ofMarkedSeq s).obj n),
      y ∈ (↑((MarkedBlowupData.ofMarkedSeq s).ideal n).support :
          Set ↥((MarkedBlowupData.ofMarkedSeq s).obj n)) →
      (MarkedBlowupData.ofMarkedSeq s).proj n y ∈
        (↑(lowerPre T j hj).ideal.support : Set ↥(lowerPre T j hj).scheme) := by
  intro n
  induction n with
  | zero =>
    intro _ y hy
    have h1 : (MarkedBlowupData.ofMarkedSeq s).ideal 0
        = (lowerPre T j hj).ideal.comap (MarkedBlowupData.ofMarkedSeq s).isoZero.hom :=
      (MarkedBlowupData.ofMarkedSeq s).ideal_zero
    rw [h1] at hy
    have h2 : (MarkedBlowupData.ofMarkedSeq s).isoZero.hom y ∈
        (↑(lowerPre T j hj).ideal.support : Set ↥(lowerPre T j hj).scheme) :=
      Scheme.IdealSheafData.mem_support_comap.mp hy
    have h3 : (MarkedBlowupData.ofMarkedSeq s).proj 0
        = (MarkedBlowupData.ofMarkedSeq s).isoZero.hom :=
      (MarkedBlowupData.ofMarkedSeq s).proj_zero
    rw [h3]
    exact h2
  | succ n ih =>
    intro hn y hy
    have hn' : n < (MarkedBlowupData.ofMarkedSeq s).length := by
      rw [MarkedBlowupData.ofMarkedSeq_length]
      omega
    have h2 := (MarkedBlowupData.ofMarkedSeq s).ideal_succ n hn'
    have h1 : (1 : ℕ∞) ≤ orderAt ((MarkedBlowupData.ofMarkedSeq s).ideal (n + 1)) y :=
      (one_le_orderAt_iff_mem_support _ _).2 hy
    have h5 : orderAt (exceptionalIdeal ((MarkedBlowupData.ofMarkedSeq s).map n)
            ((MarkedBlowupData.ofMarkedSeq s).center n) ^ (lowerPre T j hj).mult) y
          + orderAt ((MarkedBlowupData.ofMarkedSeq s).ideal (n + 1)) y
        ≤ orderAt (exceptionalIdeal ((MarkedBlowupData.ofMarkedSeq s).map n)
            ((MarkedBlowupData.ofMarkedSeq s).center n) ^ (lowerPre T j hj).mult
            * (MarkedBlowupData.ofMarkedSeq s).ideal (n + 1)) y := by
      apply add_orderAt_le_orderAt_mul
    rw [h2] at h5
    have h6 : (1 : ℕ∞) ≤ orderAt (((MarkedBlowupData.ofMarkedSeq s).ideal n).comap
        ((MarkedBlowupData.ofMarkedSeq s).map n)) y :=
      le_trans (le_trans h1 le_add_self) h5
    have h7 : y ∈ (↑(((MarkedBlowupData.ofMarkedSeq s).ideal n).comap
        ((MarkedBlowupData.ofMarkedSeq s).map n)).support :
          Set ↥((MarkedBlowupData.ofMarkedSeq s).obj (n + 1))) :=
      (one_le_orderAt_iff_mem_support _ _).1 h6
    have h8 : (MarkedBlowupData.ofMarkedSeq s).map n y ∈
        (↑((MarkedBlowupData.ofMarkedSeq s).ideal n).support :
          Set ↥((MarkedBlowupData.ofMarkedSeq s).obj n)) :=
      Scheme.IdealSheafData.mem_support_comap.mp h7
    have h9 := ih (by omega) _ h8
    have h10 : (MarkedBlowupData.ofMarkedSeq s).proj (n + 1)
        = (MarkedBlowupData.ofMarkedSeq s).map n ≫ (MarkedBlowupData.ofMarkedSeq s).proj n :=
      (MarkedBlowupData.ofMarkedSeq s).proj_succ n
    rw [h10]
    exact h9

private theorem disjoint_support_pushed_center_support_transported_preIdeal
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid)
    (hord : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (hlow : (lowerPre T j hj).Valid)
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hcomp : ∀ t ≤ s.length,
      pushedEmb hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr t ≫
          (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).proj t =
        (MarkedBlowupData.ofMarkedSeq s).proj t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)
    (n : ℕ) (hn : n < s.length) :
    Disjoint
      (↑((pushed hres hno T j hj (lowerIdealPre T j hj)
          (lowerBdryPre T j hj) s hpr).center n).support :
        Set ↥((pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).obj n))
      (↑(TransportedDivisor.transported
          (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)
          (preIdeal T j hj) n).support :
        Set ↥((pushed hres hno T j hj (lowerIdealPre T j hj)
          (lowerBdryPre T j hj) s hpr).obj n)) := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  rw [support_pushed_center_eq_image hres hno T j hj (lowerIdealPre T j hj)
    (lowerBdryPre T j hj) s hpr n] at hy1
  obtain ⟨z, hz, rfl⟩ := hy1
  have hn' : n < (MarkedBlowupData.ofMarkedSeq s).length := by
    rw [MarkedBlowupData.ofMarkedSeq_length]
    exact hn
  have hzco := (MarkedBlowupData.ofMarkedSeq s).center_order n hn' hz
  rw [mem_coSupport_iff] at hzco
  have hz2 : (1 : ℕ∞) ≤ orderAt ((MarkedBlowupData.ofMarkedSeq s).ideal n) z :=
    le_trans (by exact_mod_cast hlow.one_le_mult) hzco
  have hzs : z ∈ (↑((MarkedBlowupData.ofMarkedSeq s).ideal n).support :
      Set ↥((MarkedBlowupData.ofMarkedSeq s).obj n)) :=
    (one_le_orderAt_iff_mem_support _ _).1 hz2
  have hw1 := proj_mem_support_of_mem_support_ideal T j hj s n (le_of_lt hn) z hzs
  have hw2 : (T.boundary.get ⟨j, hj⟩).subschemeι ((MarkedBlowupData.ofMarkedSeq s).proj n z)
      ∈ (↑(lowerIdealPre T j hj).support : Set ↥T.scheme) :=
    Scheme.IdealSheafData.mem_support_comap.mp hw1
  have hsupp := TransportedDivisor.support_transported
      (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)
      (preIdeal T j hj) n
  rw [pushed_proj_comp_isoZero_inv hres hno T j hj (lowerIdealPre T j hj)
    (lowerBdryPre T j hj) s hpr n] at hsupp
  rw [hsupp] at hy2
  have hz' : z ∈ ⇑(pushedEmb hres hno T j hj (lowerIdealPre T j hj)
        (lowerBdryPre T j hj) s hpr n ≫
      (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).proj n) ⁻¹'
      (↑(preIdeal T j hj).support : Set ↥T.scheme) := hy2
  rw [hcomp n (le_of_lt hn)] at hz'
  exact (Set.disjoint_left.1
    (disjoint_support_lowerIdealPre_preIdeal T hV hord j hj)) hw2 hz'

theorem isSmoothDivisor_ker_pushedEmb_pre (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (_hgeom : OrderComapOffExceptional.{u})
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid)
    (hord : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (𝟙 T.scheme) (preIdeal T j hj))
    (hlow : (lowerPre T j hj).Valid)
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hmk : (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).IsMarked
      T.structMap T.ideal T.mult T.boundary)
    (hcomp : ∀ t ≤ s.length,
      pushedEmb hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr t ≫
          (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).proj t =
        (MarkedBlowupData.ofMarkedSeq s).proj t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) :
    ∀ t ≤ s.length,
      IsSmoothDivisor ((seqPre hres hno T j hj hb s hpr hmk).stageMap (t + 1))
        (AlgebraicGeometry.Scheme.Hom.ker
          (pushedEmb hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr t)) := by
  classical
  have := hV.charZero
  have := hV.smooth
  have hL : s.length ≤ (pushed hres hno T j hj (lowerIdealPre T j hj)
      (lowerBdryPre T j hj) s hpr).length :=
    le_of_eq (pushed_length hres hno T j hj (lowerIdealPre T j hj)
      (lowerBdryPre T j hj) s hpr).symm
  have hnoeth : ∀ t, t ≤ s.length → IsLocallyNoetherian
      ((pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).obj t) := by
    intro t htt
    have : AlgebraicGeometry.IsNoetherian
        ((pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).obj t) :=
      isNoetherian_ambientTower_obj (T.boundary.get ⟨j, hj⟩).subschemeι
        (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr t
        (le_of_le_of_eq htt (MarkedBlowupData.ofMarkedSeq_length s).symm)
    infer_instance
  have hsm : ∀ t, t ≤ s.length → AlgebraicGeometry.Smooth
      ((pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).proj t ≫
        T.structMap) := by
    intro t htt
    have h1 := MarkedBlowupSeq.smooth_stageMap effectiveCartierNoComponent hV
      (seqPre hres hno T j hj hb s hpr hmk) (t + 1)
      (by rw [seqPre_length_eq_succ hres hno T j hj hb s hpr hmk]; omega)
    rw [seqPre_stageMap_succ hres hno T j hj hb s hpr hmk t] at h1
    exact h1
  intro t ht
  rw [seqPre_stageMap_succ hres hno T j hj hb s hpr hmk t]
  refine TransportedDivisor.isSmoothDivisor_kernel T.structMap
    (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)
    s.length hL hnoeth hsm
    (fun n => AlgebraicGeometry.Scheme.Hom.ker
      (pushedEmb hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr n))
    (strictTransformIter
      (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)
      (strictTransform (𝟙 T.scheme) (preIdeal T j hj)
        ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme))))
    (preIdeal T j hj) ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  · rw [ker_pushedEmb_zero_eq_boundary_get hres hno T j hj hb s hpr hmk]
    exact (DivisorRedStepBookkeeping.strictTransform_mul_preIdeal T hV j hj).symm
  · exact DivisorRedStepBookkeeping.disjoint_support_strictTransform_preIdeal T hV j hj
  · intro n hn
    exact ker_ambientEmb_succ (T.boundary.get ⟨j, hj⟩).subschemeι
      (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr n
      (by rw [MarkedBlowupData.ofMarkedSeq_length]; exact hn)
  · intro n _
    exact strictTransformIter_succ _ _ n
  · rw [pushed_proj_zero_comp_structMap hres hno T j hj (lowerIdealPre T j hj)
      (lowerBdryPre T j hj) s hpr]
    exact DivisorRedStepBookkeeping.isSmoothDivisor_preIdeal T hV j hj
  · intro n hn
    have hlt : j < ((seqPre hres hno T j hj hb s hpr hmk).boundary (n + 1)).length :=
      lt_of_lt_of_le hj (length_le_length_boundary (seqPre hres hno T j hj hb s hpr hmk) (n + 1)
        (by rw [seqPre_length_eq_succ hres hno T j hj hb s hpr hmk]; omega))
    have h1 := isSmoothDivisor_seqPre_boundary_get hres hno T hV j hj hb s hpr hmk (n + 1)
      (by omega) hlt
    rw [seqPre_boundary_succ_get_eq_strictTransformIter hres hno T j hj hb s hpr hmk n hn hlt,
      seqPre_stageMap_succ hres hno T j hj hb s hpr hmk n] at h1
    exact h1
  · intro n hn
    exact disjoint_support_pushed_center_support_transported_preIdeal hres hno T hV hord j hj
      hlow s hpr hcomp n hn

end DivisorRedStep

end Hironaka

end
