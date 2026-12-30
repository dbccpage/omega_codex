import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.CenterOrderCompare
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdealSheaf
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.LogDerivativeIdealSheaf
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.BoundaryRestrict
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedRestrict
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpBasics
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpControlled
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpOrderCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpTransport
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.SNCMoveFront
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.IsoTransportSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.AmbientTower
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ComponentsAlongSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.IsoInvariant
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeqLevels
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqLevels
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

def DivisorReductionDef2 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u})
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (H : P.IdealSheafData) (N : List P.IdealSheafData),
    CoordinatesDef2 p (H :: N) →
    ∀ Z : H.subscheme.IdealSheafData,
      CoordinatesDef1 (H.subschemeι ≫ p) Z (N.map (fun D => D.comap H.subschemeι)) →
      CoordinatesDef1 p (imageIdeal H.subschemeι Z) (H :: N)

theorem derivIdealSheafIter_congr_structMap {k : Type u} [Field k] {Y : Scheme.{u}}
    (p q : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.LocallyOfFiniteType q]
    (h : p = q) (r : ℕ) (J : Y.IdealSheafData) :
    derivIdealSheafIter k p r J = derivIdealSheafIter k q r J := by
  subst h
  rfl

theorem logDerivIdealSheafIter_congr_structMap {k : Type u} [Field k] {Y : Scheme.{u}}
    (p q : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.LocallyOfFiniteType q]
    (h : p = q) (P : Y.IdealSheafData) (r : ℕ) (J : Y.IdealSheafData) :
    logDerivIdealSheafIter k p P r J = logDerivIdealSheafIter k q P r J := by
  subst h
  rfl

theorem imageIdeal_hom_eq_comap_inv {A B : Scheme.{u}} (e : A ≅ B) (J : A.IdealSheafData) :
    imageIdeal e.hom J = J.comap e.inv := by
  rw [Hironaka.imageIdeal_eq_comap_inv e.hom J,
    CategoryTheory.IsIso.Iso.inv_hom]

namespace DivisorRedStep

theorem pushedStructMap_zero (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) :
    pushedStructMap hres hno T j hj I₀ E₀ s hpr 0 = T.structMap := by
  have h0 : (pushed hres hno T j hj I₀ E₀ s hpr).proj 0 ≫ T.structMap = T.structMap := by
    rw [BlowupData.proj_zero]
    exact Category.id_comp T.structMap
  exact h0

private theorem map_comap_id_eq_self {X : Scheme.{u}} (E : List X.IdealSheafData) :
    List.map (fun D : X.IdealSheafData => D.comap (CategoryTheory.CategoryStruct.id X)) E = E := by
  simp

theorem pushed_bdry_zero (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) :
    (pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ 0 = E₀ := by
  rw [BlowupData.bdry_zero]
  show List.map (fun D : T.scheme.IdealSheafData =>
      D.comap (CategoryTheory.CategoryStruct.id T.scheme)) E₀ = E₀
  exact map_comap_id_eq_self E₀

theorem ker_pushedEmb_zero (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) :
    Scheme.Hom.ker (pushedEmb hres hno T j hj I₀ E₀ s hpr 0) = T.boundary.get ⟨j, hj⟩ := by
  rw [pushedEmb_zero hres hno T j hj I₀ E₀ s hpr]
  exact (Scheme.Hom.ker_comp_of_isIso s.isoZero.hom (T.boundary.get ⟨j, hj⟩).subschemeι).trans
    (Scheme.IdealSheafData.ker_subschemeι _)

private theorem isNoetherian_pushed_obj_aux
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) (t : ℕ) :
    t ≤ s.length →
      AlgebraicGeometry.IsNoetherian ((pushed hres hno T j hj I₀ E₀ s hpr).obj t) := by
  induction t with
  | zero =>
      intro _
      exact isNoetherian_of_iso (pushed hres hno T j hj I₀ E₀ s hpr).isoZero.symm
  | succ n ih =>
      intro ht
      have hn : n < s.length := ht
      have : AlgebraicGeometry.IsNoetherian ((pushed hres hno T j hj I₀ E₀ s hpr).obj n) :=
        ih (le_of_lt hn)
      have hlen : n < (pushed hres hno T j hj I₀ E₀ s hpr).length := by
        rw [pushed_length hres hno T j hj I₀ E₀ s hpr]
        exact hn
      exact isNoetherian_of_isBlowup ((pushed hres hno T j hj I₀ E₀ s hpr).isBlowup n hlen)

theorem isNoetherian_pushed_obj (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (t : ℕ) (ht : t ≤ s.length) :
    AlgebraicGeometry.IsNoetherian ((pushed hres hno T j hj I₀ E₀ s hpr).obj t) :=
  isNoetherian_pushed_obj_aux hres hno T j hj I₀ E₀ s hpr t ht

theorem ker_pushedEmb_le_center (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) (t : ℕ) :
    Scheme.Hom.ker (pushedEmb hres hno T j hj I₀ E₀ s hpr t) ≤
      (pushed hres hno T j hj I₀ E₀ s hpr).center t := by
  have key : Scheme.Hom.ker (pushedEmb hres hno T j hj I₀ E₀ s hpr t) ≤
      Scheme.Hom.ker ((s.center t).subschemeι ≫
        pushedEmb hres hno T j hj I₀ E₀ s hpr t) := by
    apply Scheme.Hom.le_ker_comp
  have h2 := (imageIdeal_eq_ker_subschemeι_comp
    (pushedEmb hres hno T j hj I₀ E₀ s hpr t) (s.center t)).symm
  have h3 := (pushed_center_eq_imageIdeal_pushedEmb hres hno T j hj I₀ E₀ s hpr t).symm
  exact le_of_le_of_eq key (h2.trans h3)

theorem pushedDerivIdeal_stage_zero (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) (l : ℕ) :
    pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l 0 =
      derivIdealSheafIter T.base T.structMap l I₀ := by
  unfold pushedDerivIdeal
  rw [BlowupData.ctrlIdeal_zero]
  show (derivIdealSheafIter T.base T.structMap l I₀).comap
      (CategoryTheory.CategoryStruct.id T.scheme) =
    derivIdealSheafIter T.base T.structMap l I₀
  simp

theorem pushedDerivIdeal_zero_eq_ctrlIdeal (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) (t : ℕ) :
    pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr 0 t =
      (pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t := by
  rfl

structure GoingUpPkg (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) (t : ℕ) : Prop where
  divDeriv : ∀ l ≤ T.mult, ∀ i < t,
    ∃ B : ((pushed hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      exceptionalIdeal ((pushed hres hno T j hj I₀ E₀ s hpr).map i)
          ((pushed hres hno T j hj I₀ E₀ s hpr).center i) ^ (T.mult - l) * B =
        (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l i).comap
          ((pushed hres hno T j hj I₀ E₀ s hpr).map i)
  idx_lt : j < ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).length
  deriv_le : ∀ [_instSm : AlgebraicGeometry.Smooth
        (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)]
      [_instFt : AlgebraicGeometry.LocallyOfFiniteType
        (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)], ∀ n < T.mult,
      derivIdealSheafIter T.base (pushedStructMap hres hno T j hj I₀ E₀ s hpr t) n
          ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t) ≤
        ⨆ l ≤ n, logDerivIdealSheafIter T.base
          (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
          (Scheme.Hom.ker (pushedEmb hres hno T j hj I₀ E₀ s hpr t)) (n - l)
          (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t)
  comap_eraseIdx :
    List.map (fun D => D.comap (pushedEmb hres hno T j hj I₀ E₀ s hpr t))
        (((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).eraseIdx j) = s.boundary t
  divisorReductionField1 : CoordinatesDef2 (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t)
  bdry_getElem : ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t)[j]'idx_lt =
      Scheme.Hom.ker (pushedEmb hres hno T j hj I₀ E₀ s hpr t)
  smooth_structMap :
    AlgebraicGeometry.Smooth (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)

namespace GoingUpPkg

theorem divCtrl {hres : BlowupRestrictsToClosedSubscheme.{u}}
    {hno : BlowupOfNoetherianIsNoetherian.{u}} {T : MarkedTriple.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (lowerTriple T j hj I₀ E₀).Seq}
    {hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters} {t : ℕ}
    (hpkg : GoingUpPkg hres hno T j hj I₀ E₀ s hpr t) :
    ∀ i < t, ∃ B : ((pushed hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      exceptionalIdeal ((pushed hres hno T j hj I₀ E₀ s hpr).map i)
          ((pushed hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult i).comap
          ((pushed hres hno T j hj I₀ E₀ s hpr).map i) := by
  intro i hi
  obtain ⟨B, hB⟩ := hpkg.divDeriv 0 (Nat.zero_le T.mult) i hi
  refine ⟨B, ?_⟩
  rw [← pushedDerivIdeal_zero_eq_ctrlIdeal hres hno T j hj I₀ E₀ s hpr i, ← hB, Nat.sub_zero]

theorem comap_ctrlIdeal {hres : BlowupRestrictsToClosedSubscheme.{u}}
    {hno : BlowupOfNoetherianIsNoetherian.{u}} {T : MarkedTriple.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (lowerTriple T j hj I₀ E₀).Seq}
    {hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters} {t : ℕ}
    (hpkg : GoingUpPkg hres hno T j hj I₀ E₀ s hpr t) (ht : t ≤ s.length) :
    ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t).comap
        (pushedEmb hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
  Hironaka.DivisorRedStep.comap_ctrlIdeal_pushedEmb hres hno T j hj I₀ E₀ s hpr t ht hpkg.divCtrl

private theorem smooth_of_morphism_eq {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g)
    (hg : AlgebraicGeometry.Smooth g) : AlgebraicGeometry.Smooth f := by
  rw [h]
  exact hg

theorem support_center_subset_coSupport {hres : BlowupRestrictsToClosedSubscheme.{u}}
    {hno : BlowupOfNoetherianIsNoetherian.{u}} {T : MarkedTriple.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (lowerTriple T j hj I₀ E₀).Seq}
    {hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters} {t : ℕ}
    (hpkg : GoingUpPkg hres hno T j hj I₀ E₀ s hpr t)
    (hbal : IsDBalanced T.base T.structMap I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (lowerTriple T j hj I₀ E₀).Valid) (ht : t < s.length) :
    (↑((pushed hres hno T j hj I₀ E₀ s hpr).center t).support :
        Set ↥((pushed hres hno T j hj I₀ E₀ s hpr).obj t)) ⊆
      coSupport ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t) T.mult := by
  have hsmP : AlgebraicGeometry.Smooth (pushedStructMap hres hno T j hj I₀ E₀ s hpr t) :=
    hpkg.smooth_structMap
  have hftP : AlgebraicGeometry.LocallyOfFiniteType
      (pushedStructMap hres hno T j hj I₀ E₀ s hpr t) := inferInstance
  have hstep1 : pushedEmb hres hno T j hj I₀ E₀ s hpr t ≫
        pushedStructMap hres hno T j hj I₀ E₀ s hpr t
      = (pushedEmb hres hno T j hj I₀ E₀ s hpr t ≫
          (pushed hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.structMap :=
    (Category.assoc _ _ _).symm
  have hstep2 : (pushedEmb hres hno T j hj I₀ E₀ s hpr t ≫
          (pushed hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.structMap
      = (s.structMap t ≫ divEmb T j hj I₀ E₀) ≫ T.structMap :=
    congrArg (fun f : (MarkedBlowupData.ofMarkedSeq s).obj t ⟶ T.scheme => f ≫ T.structMap)
      (pushedEmb_comp_proj hres hno T j hj I₀ E₀ s hpr t)
  have hstep3 : (s.structMap t ≫ divEmb T j hj I₀ E₀) ≫ T.structMap = s.stageMap t :=
    (Category.assoc _ _ _).trans (MarkedBlowupSeq.stageMap_eq s t).symm
  have hcomp := hstep1.trans (hstep2.trans hstep3)
  have hsmE : AlgebraicGeometry.Smooth (pushedEmb hres hno T j hj I₀ E₀ s hpr t ≫
      pushedStructMap hres hno T j hj I₀ E₀ s hpr t) :=
    smooth_of_morphism_eq hcomp
      (MarkedBlowupSeq.smooth_stageMap effectiveCartierNoComponent hV s t (le_of_lt ht))
  have hdom := hpkg.deriv_le (T.mult - 1) (by omega)
  have hbal' : ∀ l < T.mult,
      pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t ^ (T.mult - l) := by
    intro l hl
    exact pow_pushedDerivIdeal_le_pow_ctrlIdeal hres hno T j hj I₀ E₀ s hpr hbal l hl t
      (le_of_lt ht) hpkg.divCtrl (fun i hi => hpkg.divDeriv l (le_of_lt hl) i hi)
  intro x hx
  rw [support_pushed_center_eq_image hres hno T j hj I₀ E₀ s hpr t] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy1 : y ∈ coSupport (s.ideal t) T.mult := by
    have hco := s.center_order t ht
    exact hco hy
  have hy2 : y ∈ coSupport
      (((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t).comap
        (pushedEmb hres hno T j hj I₀ E₀ s hpr t)) T.mult := by
    rw [hpkg.comap_ctrlIdeal (le_of_lt ht)]
    exact hy1
  exact mem_coSupport_image_of_mem_coSupport_comap T.base
    (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
    (pushedEmb hres hno T j hj I₀ E₀ s hpr t) T.mult hm
    ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t)
    (fun l => pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t) hdom hbal' y hy2

private theorem exists_iso_ker_subschemeι {S X : Scheme.{u}} (f : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion f] :
    ∃ e : S ≅ (Scheme.Hom.ker f).subscheme,
      e.hom ≫ (Scheme.Hom.ker f).subschemeι = f :=
  ⟨asIso f.toImage, f.toImage_imageι⟩

private theorem imageIdeal_of_imageIdeal {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (J : A.IdealSheafData) :
    imageIdeal g (imageIdeal f J) = imageIdeal (f ≫ g) J :=
  (Scheme.IdealSheafData.map_comp J f g).symm

private theorem divisorReduction_lemma10 {k : Type u} [Field k] [CharZero k]
    {P S : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (ι : S ⟶ P) [AlgebraicGeometry.IsClosedImmersion ι]
    (q : S ⟶ Spec (CommRingCat.of k)) (hq : ι ≫ p = q)
    (Zs : S.IdealSheafData) (Bs : List S.IdealSheafData) (N : List P.IdealSheafData)
    (hN : List.map (fun D : P.IdealSheafData => D.comap ι) N = Bs)
    (hsnc : CoordinatesDef2 p (Scheme.Hom.ker ι :: N))
    (hlow : CoordinatesDef1 q Zs Bs)
    (hlift : DivisorReductionDef2.{u}) :
    CoordinatesDef1 p (imageIdeal ι Zs) (Scheme.Hom.ker ι :: N) := by
  obtain ⟨e, he⟩ := exists_iso_ker_subschemeι ι
  have hinv : e.inv ≫ ι = (Scheme.Hom.ker ι).subschemeι := by
    have h := congrArg (fun m => e.inv ≫ m) he.symm
    simpa using h
  have hq' : e.inv ≫ q = (Scheme.Hom.ker ι).subschemeι ≫ p := by
    rw [← hq, ← Category.assoc, hinv]
  have hlist : List.map (fun D : S.IdealSheafData => D.comap e.inv) Bs
      = List.map (fun D : P.IdealSheafData =>
          D.comap (Scheme.Hom.ker ι).subschemeι) N := by
    rw [← hN, List.map_map]
    refine List.map_congr_left ?_
    intro D _
    show (D.comap ι).comap e.inv = D.comap (Scheme.Hom.ker ι).subschemeι
    rw [← hinv]
    simp
  have hZ : CoordinatesDef1 ((Scheme.Hom.ker ι).subschemeι ≫ p) (Zs.comap e.inv)
      (List.map (fun D : P.IdealSheafData =>
        D.comap (Scheme.Hom.ker ι).subschemeι) N) := by
    have h := seq_lemma5 q e.symm Zs Bs hlow
    simp only [Iso.symm_hom] at h
    rw [hq', hlist] at h
    exact h
  have hfin := hlift k P p (Scheme.Hom.ker ι) N hsnc (Zs.comap e.inv) hZ
  have himg : imageIdeal (Scheme.Hom.ker ι).subschemeι (Zs.comap e.inv)
      = imageIdeal ι Zs := by
    rw [← imageIdeal_hom_eq_comap_inv e Zs, imageIdeal_of_imageIdeal e.hom _ Zs, he]
  rwa [himg] at hfin

theorem divisorReduction_lemma9 {hres : BlowupRestrictsToClosedSubscheme.{u}}
    {hno : BlowupOfNoetherianIsNoetherian.{u}} {T : MarkedTriple.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (lowerTriple T j hj I₀ E₀).Seq}
    {hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters} {t : ℕ}
    (hpkg : GoingUpPkg hres hno T j hj I₀ E₀ s hpr t)
    (hlift : DivisorReductionDef2.{u}) (ht : t < s.length) :
    CoordinatesDef1 (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (pushedEmb hres hno T j hj I₀ E₀ s hpr t) ::
        ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).eraseIdx j) := by
  have hsmooth : AlgebraicGeometry.Smooth (pushedStructMap hres hno T j hj I₀ E₀ s hpr t) :=
    hpkg.smooth_structMap
  have hsnccons : CoordinatesDef2 (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      (Scheme.Hom.ker (pushedEmb hres hno T j hj I₀ E₀ s hpr t) ::
        ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).eraseIdx j) := by
    have h1 := divisorReduction_lemma16 (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t) j hpkg.idx_lt hpkg.divisorReductionField1
    rwa [moveToFront_eq_cons _ _ hpkg.idx_lt, hpkg.bdry_getElem] at h1
  have hstep1 : pushedEmb hres hno T j hj I₀ E₀ s hpr t ≫
        pushedStructMap hres hno T j hj I₀ E₀ s hpr t
      = (pushedEmb hres hno T j hj I₀ E₀ s hpr t ≫
          (pushed hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.structMap :=
    (Category.assoc _ _ _).symm
  have hstep2 : (pushedEmb hres hno T j hj I₀ E₀ s hpr t ≫
          (pushed hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.structMap
      = (s.structMap t ≫ divEmb T j hj I₀ E₀) ≫ T.structMap :=
    congrArg (fun f : (MarkedBlowupData.ofMarkedSeq s).obj t ⟶ T.scheme => f ≫ T.structMap)
      (pushedEmb_comp_proj hres hno T j hj I₀ E₀ s hpr t)
  have hstep3 : (s.structMap t ≫ divEmb T j hj I₀ E₀) ≫ T.structMap = s.stageMap t :=
    (Category.assoc _ _ _).trans (MarkedBlowupSeq.stageMap_eq s t).symm
  have hq : pushedEmb hres hno T j hj I₀ E₀ s hpr t ≫
      pushedStructMap hres hno T j hj I₀ E₀ s hpr t = s.stageMap t :=
    hstep1.trans (hstep2.trans hstep3)
  have hlow : CoordinatesDef1 (s.stageMap t) (s.center t) (s.boundary t) := by
    rw [MarkedBlowupSeq.stageMap_eq]
    exact s.markedOrderReductionField1 t ht
  rw [pushed_center_eq_imageIdeal_pushedEmb hres hno T j hj I₀ E₀ s hpr t]
  exact divisorReduction_lemma10 (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
    (pushedEmb hres hno T j hj I₀ E₀ s hpr t) (s.stageMap t) hq (s.center t)
    (s.boundary t) (((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).eraseIdx j)
    hpkg.comap_eraseIdx hsnccons hlow hlift

theorem divisorReduction_lemma8 {hres : BlowupRestrictsToClosedSubscheme.{u}}
    {hno : BlowupOfNoetherianIsNoetherian.{u}} {T : MarkedTriple.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (lowerTriple T j hj I₀ E₀).Seq}
    {hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters} {t : ℕ}
    (hpkg : GoingUpPkg hres hno T j hj I₀ E₀ s hpr t)
    (hlift : DivisorReductionDef2.{u}) (ht : t < s.length) :
    CoordinatesDef1 (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t) := by
  have hcons := divisorReduction_lemma9 hpkg hlift ht
  refine divisorReduction_lemma12 (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t) j hpkg.idx_lt ?_
  rw [moveToFront_eq_cons _ j hpkg.idx_lt, hpkg.bdry_getElem]
  exact hcons

theorem exists_pow_mul_eq_comap_pushedDerivIdeal
    {hres : BlowupRestrictsToClosedSubscheme.{u}}
    {hno : BlowupOfNoetherianIsNoetherian.{u}} {T : MarkedTriple.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (lowerTriple T j hj I₀ E₀).Seq}
    {hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters} {t : ℕ}
    (hpkg : GoingUpPkg hres hno T j hj I₀ E₀ s hpr t)
    (hbal : IsDBalanced T.base T.structMap I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (lowerTriple T j hj I₀ E₀).Valid) (hlift : DivisorReductionDef2.{u})
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    ∃ B : ((pushed hres hno T j hj I₀ E₀ s hpr).obj (t + 1)).IdealSheafData,
      exceptionalIdeal ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
          ((pushed hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) * B =
        (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t).comap
          ((pushed hres hno T j hj I₀ E₀ s hpr).map t) := by
  rcases hl.lt_or_eq with hlt | h
  · have hsmth : AlgebraicGeometry.Smooth
        ((pushed hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structMap) := hpkg.smooth_structMap
    have hnoe : AlgebraicGeometry.IsNoetherian
        ((pushed hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
      isNoetherian_pushed_obj hres hno T j hj I₀ E₀ s hpr (t + 1) ht
    have hpow := pow_pushedDerivIdeal_le_pow_ctrlIdeal hres hno T j hj I₀ E₀ s hpr hbal l hlt t
      (le_of_lt ht) hpkg.divCtrl (hpkg.divDeriv l hl)
    have hcos := coSupport_subset_coSupport_of_pow_le T.base
      ((pushed hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structMap)
      (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t) l T.mult hlt hpow
    have hord := (support_center_subset_coSupport hpkg hbal hm hV ht).trans hcos
    have hlen : t < (pushed hres hno T j hj I₀ E₀ s hpr).length := by
      rw [pushed_length hres hno T j hj I₀ E₀ s hpr]
      exact ht
    exact BlowupData.exists_pow_mul_eq_comap_ctrlIdeal (pushed hres hno T j hj I₀ E₀ s hpr)
      T.structMap (derivIdealSheafIter T.base T.structMap l I₀) (T.mult - l) t hlen
      ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t) (divisorReduction_lemma8 hpkg hlift ht) hord
  · refine ⟨(pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t).comap
      ((pushed hres hno T j hj I₀ E₀ s hpr).map t), ?_⟩
    rw [h, Nat.sub_self, pow_zero, one_mul]

theorem pushedDerivIdeal_le_center_pow {hres : BlowupRestrictsToClosedSubscheme.{u}}
    {hno : BlowupOfNoetherianIsNoetherian.{u}} {T : MarkedTriple.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (lowerTriple T j hj I₀ E₀).Seq}
    {hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters} {t : ℕ}
    (hpkg : GoingUpPkg hres hno T j hj I₀ E₀ s hpr t)
    (hbal : IsDBalanced T.base T.structMap I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (lowerTriple T j hj I₀ E₀).Valid) (hlift : DivisorReductionDef2.{u})
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t ≤
      (pushed hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) := by
  rcases hl.lt_or_eq with hlt | h
  · have hsmth : AlgebraicGeometry.Smooth
        (pushedStructMap hres hno T j hj I₀ E₀ s hpr t) := hpkg.smooth_structMap
    have hpow := pow_pushedDerivIdeal_le_pow_ctrlIdeal hres hno T j hj I₀ E₀ s hpr hbal l hlt t
      (le_of_lt ht) hpkg.divCtrl (hpkg.divDeriv l hl)
    have hcos := coSupport_subset_coSupport_of_pow_le T.base
      (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult t) l T.mult hlt hpow
    exact derivations_lemma2 (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
      (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t) (divisorReduction_lemma8 hpkg hlift ht)
      (T.mult - l) ((support_center_subset_coSupport hpkg hbal hm hV ht).trans hcos)
  · rw [h, Nat.sub_self, pow_zero]
    exact le_top

end GoingUpPkg

private theorem map_comap_comp_eq {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (L : List C.IdealSheafData) :
    List.map (fun D : B.IdealSheafData => D.comap f)
        (List.map (fun D : C.IdealSheafData => D.comap g) L)
      = List.map (fun D : C.IdealSheafData => D.comap (f ≫ g)) L := by
  rw [List.map_map]
  refine List.map_congr_left ?_
  intro D _
  simp

theorem goingUpPkg_zero (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hE₀ : CoordinatesDef2 T.structMap E₀) (hjE : j < E₀.length)
    (hget : E₀[j]'hjE = T.boundary[j]'hj)
    (htrunc : (E₀.eraseIdx j).take (T.boundary.length - 1) = E₀.eraseIdx j) :
    GoingUpPkg hres hno T j hj I₀ E₀ s hpr 0 := by
  have hbd : (pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ 0 = E₀ :=
    pushed_bdry_zero hres hno T j hj I₀ E₀ s hpr
  have hsm : pushedStructMap hres hno T j hj I₀ E₀ s hpr 0 = T.structMap :=
    pushedStructMap_zero hres hno T j hj I₀ E₀ s hpr
  have : @AlgebraicGeometry.LocallyOfFiniteType
      ((pushed hres hno T j hj I₀ E₀ s hpr).obj 0)
      (Spec (CommRingCat.of T.base)) T.structMap :=
    ‹AlgebraicGeometry.LocallyOfFiniteType T.structMap›
  have hctrl : (pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult 0 = I₀ := by
    rw [BlowupData.ctrlIdeal_zero]
    show I₀.comap (CategoryTheory.CategoryStruct.id T.scheme) = I₀
    simp
  have hlow0 : (lowerTriple T j hj I₀ E₀).boundary
      = List.map (fun D : T.scheme.IdealSheafData =>
          D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          ((E₀.eraseIdx j).take (T.boundary.length - 1)) := rfl
  have hlow : (lowerTriple T j hj I₀ E₀).boundary
      = List.map (fun D : T.scheme.IdealSheafData =>
          D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) (E₀.eraseIdx j) :=
    hlow0.trans (congrArg (List.map (fun D : T.scheme.IdealSheafData =>
      D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)) htrunc)
  have hRHS : List.map (fun D : (lowerTriple T j hj I₀ E₀).scheme.IdealSheafData =>
        D.comap s.isoZero.hom) (lowerTriple T j hj I₀ E₀).boundary
      = List.map (fun D : T.scheme.IdealSheafData =>
        D.comap (s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)) (E₀.eraseIdx j) :=
    (congrArg (List.map (fun D : (lowerTriple T j hj I₀ E₀).scheme.IdealSheafData =>
        D.comap s.isoZero.hom)) hlow).trans
      (map_comap_comp_eq s.isoZero.hom (T.boundary.get ⟨j, hj⟩).subschemeι (E₀.eraseIdx j))
  refine
    { divDeriv := ?_
      idx_lt := by rw [hbd]; exact hjE
      deriv_le := ?_
      comap_eraseIdx := ?_
      divisorReductionField1 := ?_
      bdry_getElem := ?_
      smooth_structMap := ?_ }
  · intro l _ i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro _ _ n _
    have h1 : derivIdealSheafIter T.base (pushedStructMap hres hno T j hj I₀ E₀ s hpr 0) n
          ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult 0)
        = derivIdealSheafIter T.base T.structMap n
          ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult 0) :=
      derivIdealSheafIter_congr_structMap _ _ hsm n _
    have h2 : derivIdealSheafIter T.base T.structMap n
          ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult 0)
        = derivIdealSheafIter T.base T.structMap n I₀ := by
      rw [hctrl]
    have h3 : derivIdealSheafIter T.base T.structMap n I₀
        = pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr n 0 :=
      (pushedDerivIdeal_stage_zero hres hno T j hj I₀ E₀ s hpr n).symm
    refine le_iSup₂_of_le n le_rfl ?_
    rw [Nat.sub_self, logDerivIdealSheafIter_zero]
    exact le_of_eq (h1.trans (h2.trans h3))
  · rw [hbd, pushedEmb_zero hres hno T j hj I₀ E₀ s hpr,
      MarkedBlowupSeq.boundary_zero s]
    exact hRHS.symm
  · rw [hbd, hsm]
    exact hE₀
  · rw [ker_pushedEmb_zero hres hno T j hj I₀ E₀ s hpr]
    simp only [hbd]
    exact hget
  · rw [hsm]
    exact ‹AlgebraicGeometry.Smooth T.structMap›

end DivisorRedStep

end Hironaka

end
