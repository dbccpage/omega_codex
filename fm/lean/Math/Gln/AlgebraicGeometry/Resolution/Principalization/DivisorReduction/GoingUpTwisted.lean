import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.SNCBlowup
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNCUnit
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.ClopenGoingUp
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedRestrict
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepRules
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpAssembly
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpBasics
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpFactorSplit
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpInvariant
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpInvariantSucc
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpPackage
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpRestrictedPieces
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpTransport
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.AmbientTower
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.OneStep
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace DivisorRedStep

private theorem nonUnitPart_append_top {X : Scheme.{u}} (L : List X.IdealSheafData)
    (D : X.IdealSheafData) (hD : D = ⊤) : nonUnitPart (L ++ [D]) = nonUnitPart L := by
  subst hD
  unfold nonUnitPart
  simp [List.filter_append]

private theorem comap_eq_self_of_eq_id {X : Scheme.{u}} (I : X.IdealSheafData) (g : X ⟶ X)
    (hg : g = CategoryTheory.CategoryStruct.id X) : I.comap g = I := by
  subst hg
  exact Scheme.IdealSheafData.comap_id I

private theorem map_comap_id {X : Scheme.{u}} (L : List X.IdealSheafData) :
    List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id X)) L = L := by
  induction L with
  | nil => rfl
  | cons a l ih =>
      rw [List.map_cons, ih]
      exact congrArg (fun D => D :: l) (Scheme.IdealSheafData.comap_id a)

private theorem comap_comp_comp {A B C E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ E)
    (D : E.IdealSheafData) :
    D.comap (CategoryTheory.CategoryStruct.comp f (CategoryTheory.CategoryStruct.comp g h))
      = ((D.comap h).comap g).comap f := by
  rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]

private theorem map_comap_comp_comp {A B C E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ E)
    (L : List E.IdealSheafData) :
    List.map (fun D => D.comap f)
        (List.map (fun D => D.comap g) (List.map (fun D => D.comap h) L))
      = List.map (fun D => ((D.comap h).comap g).comap f) L := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, ih]

private theorem ker_ι_preimage_comp_eq {A B C : Scheme.{u}} (e : A ≅ B) (V : B.Opens)
    (g : B ⟶ C) :
    Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (e.hom ⁻¹ᵁ V))
        (CategoryTheory.CategoryStruct.comp e.hom g))
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι V) g) := by
  have : IsIso (e.hom ∣_ V) := inferInstance
  have h1 : CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (e.hom ⁻¹ᵁ V))
      (CategoryTheory.CategoryStruct.comp e.hom g)
      = CategoryTheory.CategoryStruct.comp (e.hom ∣_ V)
        (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι V) g) := by
    rw [← CategoryTheory.Category.assoc (e.hom ∣_ V) (Scheme.Opens.ι V) g, morphismRestrict_ι,
      CategoryTheory.Category.assoc]
  rw [h1]
  exact Scheme.Hom.ker_comp_of_isIso ..

private theorem ker_comp_subschemeι_congr {X : Scheme.{u}} (Z J Z' J' : X.IdealSheafData)
    (hZ : Z' = Z) (hJ : J' = J) :
    Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
        (Scheme.Opens.ι ((TopologicalSpace.Opens.map J'.subschemeι.base).obj Z'.support.compl))
        J'.subschemeι)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
        (Scheme.Opens.ι ((TopologicalSpace.Opens.map J.subschemeι.base).obj Z.support.compl))
        J.subschemeι) := by
  subst hZ
  subst hJ
  rfl

private def jι (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    (lowerPre T j hj).scheme ⟶ T.scheme :=
  (T.boundary.get ⟨j, hj⟩).subschemeι

private theorem lowerIdealPre_eq_twist_exceptional (T : MarkedTriple.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    lowerIdealPre T j hj =
      twist ((T.ideal.comap (CategoryTheory.CategoryStruct.id T.scheme)).comap
          (CategoryTheory.CategoryStruct.id T.scheme))
        (exceptionalIdeal (CategoryTheory.CategoryStruct.id T.scheme) (preIdeal T j hj)) T.mult :=
  rfl

private theorem lowerBdryPre_eq_map_append (T : MarkedTriple.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    lowerBdryPre T j hj =
      List.map (strictTransform (CategoryTheory.CategoryStruct.id T.scheme) (preIdeal T j hj))
          (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) ++
        [exceptionalIdeal (CategoryTheory.CategoryStruct.id T.scheme) (preIdeal T j hj)] :=
  rfl

private theorem lowerPre_boundary (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    (lowerPre T j hj).boundary =
      List.map (fun D => D.comap (jι T j hj))
        (List.take (T.boundary.length - 1) ((lowerBdryPre T j hj).eraseIdx j)) :=
  rfl

private theorem exceptionalIdeal_pow_mul_of_eq_id {X : Scheme.{u}} (I Z J : X.IdealSheafData)
    (m : ℕ) (hJ : Z ^ m * J = I) (f g : X ⟶ X)
    (hf : f = CategoryTheory.CategoryStruct.id X)
    (hg : g = CategoryTheory.CategoryStruct.id X) :
    exceptionalIdeal f Z ^ m * J = (I.comap g).comap f := by
  have h1 : exceptionalIdeal f Z = Z := by
    rw [exceptionalIdeal_eq]
    exact comap_eq_self_of_eq_id Z f hf
  have h2 : (I.comap g).comap f = I := by
    rw [comap_eq_self_of_eq_id I g hg]
    exact comap_eq_self_of_eq_id I f hf
  rw [h1, h2]
  exact hJ

private theorem support_subset_coSupport_comap_of_eq_id {X : Scheme.{u}} (I Z : X.IdealSheafData)
    (m : ℕ) (h : ((Z.support : Set ↥X)) ⊆ coSupport I m) (g : X ⟶ X)
    (hg : g = CategoryTheory.CategoryStruct.id X) :
    ((Z.support : Set ↥X)) ⊆ coSupport (I.comap g) m := by
  rw [comap_eq_self_of_eq_id I g hg]
  exact h

private theorem lowerIdealPre_eq_twist_preIdeal (T : MarkedTriple.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    lowerIdealPre T j hj = twist T.ideal (preIdeal T j hj) T.mult := by
  have h1 : (T.ideal.comap (CategoryTheory.CategoryStruct.id T.scheme)).comap
      (CategoryTheory.CategoryStruct.id T.scheme) = T.ideal := by
    rw [comap_eq_self_of_eq_id T.ideal (CategoryTheory.CategoryStruct.id T.scheme) rfl]
    exact comap_eq_self_of_eq_id T.ideal (CategoryTheory.CategoryStruct.id T.scheme) rfl
  have h2 : exceptionalIdeal (CategoryTheory.CategoryStruct.id T.scheme) (preIdeal T j hj)
      = preIdeal T j hj := by
    rw [exceptionalIdeal_eq]
    exact comap_eq_self_of_eq_id (preIdeal T j hj) (CategoryTheory.CategoryStruct.id T.scheme) rfl
  rw [lowerIdealPre_eq_twist_exceptional, h1, h2]

private theorem lowerIdealPre_pow_fac (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (hfac : ∃ J, preIdeal T j hj ^ T.mult * J = T.ideal) :
    preIdeal T j hj ^ T.mult * lowerIdealPre T j hj = T.ideal := by
  rw [lowerIdealPre_eq_twist_preIdeal]
  exact pow_mul_twist T.ideal (preIdeal T j hj) T.mult hfac

private theorem balanced_lowerIdealPre (T : MarkedTriple.{u})
    [AlgebraicGeometry.Smooth T.structMap] [AlgebraicGeometry.LocallyOfFiniteType T.structMap]
    (hord : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hbal : IsDBalanced T.base T.structMap T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (hfac : ∃ J, preIdeal T j hj ^ T.mult * J = T.ideal) :
    IsDBalanced T.base T.structMap (lowerIdealPre T j hj) T.mult :=
  isDBalanced_of_pow_mul T.base T.structMap (preIdeal T j hj) T.ideal (lowerIdealPre T j hj) T.mult
    (lowerIdealPre_pow_fac T j hj hfac).symm hord hbal

private theorem pushedStructMap_eq_comp_proj (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) (t : ℕ) :
    pushedStructMap hres hno T j hj I₀ E₀ s hpr t =
      CategoryTheory.CategoryStruct.comp ((pushed hres hno T j hj I₀ E₀ s hpr).proj t)
        T.structMap :=
  rfl

private def preComplOpens (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    ((lowerPre T j hj).scheme).Opens :=
  (TopologicalSpace.Opens.map (jι T j hj).base).obj (preIdeal T j hj).support.compl

private def seqComplOpens (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (s : (lowerPre T j hj).Seq) : (s.toBlowupSeq.obj 0).Opens :=
  s.isoZero.hom ⁻¹ᵁ preComplOpens T j hj

private theorem mem_seqComplOpens_iff (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (s : (lowerPre T j hj).Seq) (x : ↥(s.toBlowupSeq.obj 0)) :
    x ∈ (seqComplOpens T j hj s : Set ↥(s.toBlowupSeq.obj 0)) ↔
      (jι T j hj (s.isoZero.hom x)) ∉ ((preIdeal T j hj).support : Set ↥T.scheme) :=
  Iff.rfl

private theorem isClosed_seqComplOpens (T : MarkedTriple.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (s : (lowerPre T j hj).Seq)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((preIdeal T j hj).support : Set ↥T.scheme))) :
    IsClosed ((seqComplOpens T j hj s : Set ↥(s.toBlowupSeq.obj 0))) := by
  have h1 : ((seqComplOpens T j hj s : Set ↥(s.toBlowupSeq.obj 0)))
      = (⇑s.isoZero.hom ⁻¹' (⇑(jι T j hj) ⁻¹'
          ((preIdeal T j hj).support : Set ↥T.scheme)))ᶜ := rfl
  rw [h1]
  exact (hopen.preimage (Scheme.Hom.continuous s.isoZero.hom)).isClosed_compl

private theorem support_subset_seqComplOpens (T : MarkedTriple.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (s : (lowerPre T j hj).Seq)
    (hord : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hfac : ∃ J, preIdeal T j hj ^ T.mult * J = T.ideal) :
    (((s.ideal 0).support : Set ↥(s.toBlowupSeq.obj 0))) ⊆
      ((seqComplOpens T j hj s : Set ↥(s.toBlowupSeq.obj 0))) := by
  intro x hx
  have hfacEq : T.ideal = preIdeal T j hj ^ T.mult * lowerIdealPre T j hj :=
    (lowerIdealPre_pow_fac T j hj hfac).symm
  have h1 : s.ideal 0 = ((lowerPre T j hj).ideal).comap s.isoZero.hom := s.ideal_zero
  rw [h1] at hx
  have h2 : s.isoZero.hom x ∈ (((lowerPre T j hj).ideal).support : Set _) :=
    (Scheme.IdealSheafData.mem_support_comap ..).1 hx
  have h3 : jι T j hj (s.isoZero.hom x) ∈ ((lowerIdealPre T j hj).support : Set _) :=
    (Scheme.IdealSheafData.mem_support_comap ..).1 h2
  have hfin : (jι T j hj (s.isoZero.hom x))
      ∉ ((preIdeal T j hj).support : Set ↥T.scheme) := by
    intro hmem
    exact not_mem_support_of_mem_support_of_pow_mul (preIdeal T j hj) T.ideal
      (lowerIdealPre T j hj) T.mult hfacEq hord hmem h3
  exact (mem_seqComplOpens_iff T j hj s x).mpr hfin

private theorem divisorReduction_lemma24 (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme]
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (CategoryTheory.CategoryStruct.id T.scheme) (preIdeal T j hj))
    (hsncT : CoordinatesDef2 T.structMap T.boundary)
    (hsnc : CoordinatesDef1 T.structMap (preIdeal T j hj) T.boundary) :
    CoordinatesDef2 T.structMap (lowerBdryPre T j hj) := by
  have hE : CoordinatesDef2 T.structMap
      (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) := by
    rw [map_comap_id]
    exact hsncT
  have hZE : CoordinatesDef1 T.structMap (preIdeal T j hj)
      (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) := by
    rw [map_comap_id]
    exact hsnc
  have h := charts_lemma8 T.structMap
    (CategoryTheory.CategoryStruct.id T.scheme) (preIdeal T j hj)
    (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) hb hE hZE
  rw [CategoryTheory.Category.id_comp] at h
  rw [lowerBdryPre_eq_map_append]
  exact h

private theorem j_lt_lowerBdryPre (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    j < (lowerBdryPre T j hj).length := by
  rw [lowerBdryPre_eq_map_append, List.length_append, List.length_map, List.length_map,
    List.length_singleton]
  omega

private theorem lowerBdryPre_eq_simple (T : MarkedTriple.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    lowerBdryPre T j hj =
      List.map (strictTransform (CategoryTheory.CategoryStruct.id T.scheme) (preIdeal T j hj))
          T.boundary ++
        [exceptionalIdeal (CategoryTheory.CategoryStruct.id T.scheme) (preIdeal T j hj)] := by
  rw [lowerBdryPre_eq_map_append, map_comap_id]

private theorem j_lt_map_boundary (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    j < (List.map (strictTransform (CategoryTheory.CategoryStruct.id T.scheme)
      (preIdeal T j hj)) T.boundary).length := by
  rw [List.length_map]
  exact hj

private theorem restrictedEmb_zero_eq (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) :
    restrictedEmb T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hres hno hpr
        (seqComplOpens T j hj s) 0 =
      CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (seqComplOpens T j hj s))
        (CategoryTheory.CategoryStruct.comp s.isoZero.hom (jι T j hj)) := by
  have e0 := pushedEmb_zero hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr
  rw [restrictedEmb_def]
  exact congrArg (fun g => CategoryTheory.CategoryStruct.comp
    (Scheme.Opens.ι (seqComplOpens T j hj s)) g) e0

private theorem comap_restrictedEmb_zero (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (D : T.scheme.IdealSheafData) :
    D.comap (restrictedEmb T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hres hno hpr
        (seqComplOpens T j hj s) 0) =
      ((D.comap (jι T j hj)).comap s.isoZero.hom).comap
        (Scheme.Opens.ι (seqComplOpens T j hj s)) := by
  refine Eq.trans (congrArg (fun f => D.comap f)
    (restrictedEmb_zero_eq hres hno T j hj s hpr)) ?_
  exact comap_comp_comp (Scheme.Opens.ι (seqComplOpens T j hj s)) s.isoZero.hom (jι T j hj) D

private theorem bdry_getElem_lowerBdryPre (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) :
    (lowerBdryPre T j hj)[j]'(j_lt_lowerBdryPre T j hj) =
      Scheme.Hom.ker (restrictedEmb T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hres hno
        hpr (seqComplOpens T j hj s) 0) := by
  have hL : (lowerBdryPre T j hj)[j]'(j_lt_lowerBdryPre T j hj)
      = strictTransform (CategoryTheory.CategoryStruct.id T.scheme) (preIdeal T j hj)
          (T.boundary.get ⟨j, hj⟩) := by
    simp only [lowerBdryPre_eq_simple T j hj, List.get_eq_getElem]
    rw [List.getElem_append_left (j_lt_map_boundary T j hj), List.getElem_map]
  have hA : strictTransform (CategoryTheory.CategoryStruct.id T.scheme) (preIdeal T j hj)
        (T.boundary.get ⟨j, hj⟩)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
          (Scheme.Opens.ι (preComplOpens T j hj)) (jι T j hj)) := by
    rw [strictTransform_eq, strictTransformImmersion_eq, strictTransformOpens_eq]
    exact ker_comp_subschemeι_congr (preIdeal T j hj) (T.boundary.get ⟨j, hj⟩)
      ((preIdeal T j hj).comap (CategoryTheory.CategoryStruct.id T.scheme))
      ((T.boundary.get ⟨j, hj⟩).comap (CategoryTheory.CategoryStruct.id T.scheme))
      (Scheme.IdealSheafData.comap_id _) (Scheme.IdealSheafData.comap_id _)
  have hker : Scheme.Hom.ker (restrictedEmb T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s
        hres hno hpr (seqComplOpens T j hj s) 0)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
          (Scheme.Opens.ι (preComplOpens T j hj)) (jι T j hj)) := by
    refine Eq.trans (congrArg (fun f => Scheme.Hom.ker f)
      (restrictedEmb_zero_eq hres hno T j hj s hpr)) ?_
    exact ker_ι_preimage_comp_eq s.isoZero (preComplOpens T j hj) (jι T j hj)
  rw [hL, hA]
  exact hker.symm

private theorem comap_eraseIdx_lowerBdryPre (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) :
    nonUnitPart (List.map (fun D => D.comap (restrictedEmb T j hj (lowerIdealPre T j hj)
          (lowerBdryPre T j hj) s hres hno hpr (seqComplOpens T j hj s) 0))
        ((lowerBdryPre T j hj).eraseIdx j)) =
      nonUnitPart (List.map (fun D => D.comap (Scheme.Opens.ι (seqComplOpens T j hj s)))
        (s.boundary 0)) := by
  have hsplit : (lowerBdryPre T j hj).eraseIdx j
      = (List.map (strictTransform (CategoryTheory.CategoryStruct.id T.scheme)
            (preIdeal T j hj)) T.boundary).eraseIdx j ++
        [exceptionalIdeal (CategoryTheory.CategoryStruct.id T.scheme) (preIdeal T j hj)] := by
    rw [lowerBdryPre_eq_simple T j hj,
      List.eraseIdx_append_of_lt_length (j_lt_map_boundary T j hj)]
  have hlen : ((List.map (strictTransform (CategoryTheory.CategoryStruct.id T.scheme)
      (preIdeal T j hj)) T.boundary).eraseIdx j).length = T.boundary.length - 1 := by
    rw [List.length_eraseIdx_of_lt (j_lt_map_boundary T j hj), List.length_map]
  have htake : List.take (T.boundary.length - 1) ((lowerBdryPre T j hj).eraseIdx j)
      = (List.map (strictTransform (CategoryTheory.CategoryStruct.id T.scheme)
          (preIdeal T j hj)) T.boundary).eraseIdx j := by
    rw [hsplit]
    exact List.take_left' hlen
  have hb : (lowerPre T j hj).boundary =
      List.map (fun D => D.comap (jι T j hj))
        ((List.map (strictTransform (CategoryTheory.CategoryStruct.id T.scheme)
          (preIdeal T j hj)) T.boundary).eraseIdx j) := by
    rw [lowerPre_boundary, htake]
  have hB0 : s.boundary 0 = List.map (fun D => D.comap s.isoZero.hom)
      (List.map (fun D => D.comap (jι T j hj))
        ((List.map (strictTransform (CategoryTheory.CategoryStruct.id T.scheme)
          (preIdeal T j hj)) T.boundary).eraseIdx j)) := by
    have h0 : s.boundary 0
        = List.map (fun D => D.comap s.isoZero.hom) (lowerPre T j hj).boundary := s.boundary_zero
    rw [h0]
    exact congrArg (fun L => List.map (fun D => D.comap s.isoZero.hom) L) hb
  have hB0' : List.map (fun D => D.comap (Scheme.Opens.ι (seqComplOpens T j hj s)))
        (s.boundary 0)
      = List.map (fun D : T.scheme.IdealSheafData =>
          ((D.comap (jι T j hj)).comap s.isoZero.hom).comap
            (Scheme.Opens.ι (seqComplOpens T j hj s)))
          ((List.map (strictTransform (CategoryTheory.CategoryStruct.id T.scheme)
            (preIdeal T j hj)) T.boundary).eraseIdx j) := by
    rw [hB0]
    exact map_comap_comp_comp (Scheme.Opens.ι (seqComplOpens T j hj s)) s.isoZero.hom
      (jι T j hj) _
  have htop' : (((exceptionalIdeal (CategoryTheory.CategoryStruct.id T.scheme)
        (preIdeal T j hj)).comap (jι T j hj)).comap s.isoZero.hom).comap
        (Scheme.Opens.ι (seqComplOpens T j hj s)) = ⊤ := by
    rw [exceptionalIdeal_eq, Scheme.IdealSheafData.comap_id]
    exact (Hironaka.restrictIdeal_eq_top_iff_forall_notMem_support
      (((preIdeal T j hj).comap (jι T j hj)).comap s.isoZero.hom)
      (seqComplOpens T j hj s)).mpr
      (fun x hx hmem => ((mem_seqComplOpens_iff T j hj s x).mp hx)
        ((Scheme.IdealSheafData.mem_support_comap ..).1
          ((Scheme.IdealSheafData.mem_support_comap ..).1 hmem)))
  have hfun : (fun D : T.scheme.IdealSheafData =>
        D.comap (restrictedEmb T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hres hno hpr
          (seqComplOpens T j hj s) 0))
      = (fun D : T.scheme.IdealSheafData =>
        ((D.comap (jι T j hj)).comap s.isoZero.hom).comap
          (Scheme.Opens.ι (seqComplOpens T j hj s))) :=
    funext (fun D => comap_restrictedEmb_zero hres hno T j hj s hpr D)
  have key : nonUnitPart (List.map (fun D : T.scheme.IdealSheafData =>
        ((D.comap (jι T j hj)).comap s.isoZero.hom).comap
          (Scheme.Opens.ι (seqComplOpens T j hj s)))
        ((lowerBdryPre T j hj).eraseIdx j))
      = nonUnitPart (List.map (fun D => D.comap (Scheme.Opens.ι (seqComplOpens T j hj s)))
          (s.boundary 0)) := by
    have h1 : List.map (fun D : T.scheme.IdealSheafData =>
          ((D.comap (jι T j hj)).comap s.isoZero.hom).comap
            (Scheme.Opens.ι (seqComplOpens T j hj s)))
          ((lowerBdryPre T j hj).eraseIdx j)
        = List.map (fun D : T.scheme.IdealSheafData =>
            ((D.comap (jι T j hj)).comap s.isoZero.hom).comap
              (Scheme.Opens.ι (seqComplOpens T j hj s)))
            ((List.map (strictTransform (CategoryTheory.CategoryStruct.id T.scheme)
              (preIdeal T j hj)) T.boundary).eraseIdx j)
          ++ [(((exceptionalIdeal (CategoryTheory.CategoryStruct.id T.scheme)
              (preIdeal T j hj)).comap (jι T j hj)).comap s.isoZero.hom).comap
              (Scheme.Opens.ι (seqComplOpens T j hj s))] := by
      simp only [hsplit, List.map_append, List.map_cons, List.map_nil]
    rw [h1, nonUnitPart_append_top _ _ htop']
    exact congrArg nonUnitPart hB0'.symm
  refine Eq.trans (congrArg (fun f => nonUnitPart
    (List.map f ((lowerBdryPre T j hj).eraseIdx j))) hfun) ?_
  exact key

theorem goingUpInv_of_le (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (U₀ : (s.toBlowupSeq.obj 0).Opens)
    (hbal : IsDBalanced T.base T.structMap I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (lowerTriple T j hj I₀ E₀).Valid) (hlift : DivisorReductionDef2.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSeq.obj 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSeq.obj 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSeq.obj 0)))
    (hE₀ : CoordinatesDef2 T.structMap E₀) (hjE : j < E₀.length)
    (hget : E₀[j] = Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ 0))
    (hcmp : nonUnitPart
        (List.map (fun D => D.comap (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ 0))
          (E₀.eraseIdx j)) =
      nonUnitPart (List.map (fun D => D.comap U₀.ι) (s.boundary 0)))
    (t : ℕ) (ht : t ≤ s.length) :
    GoingUpInv hres hno T j hj I₀ E₀ s hpr U₀ t := by
  induction t with
  | zero => exact goingUpInv_zero hres hno T j hj I₀ E₀ s hpr U₀ hE₀ hjE hget hcmp
  | succ n ih =>
      exact GoingUpInv.succ (ih (Nat.le_of_succ_le ht)) hbal hm hV hlift hU hsupp
        (Nat.lt_of_succ_le ht)

theorem exists_opens_goingUpInv_pre (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (hlift : DivisorReductionDef2.{u})
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid)
    (hord : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hbal : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.structMap],
      IsDBalanced T.base T.structMap T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (_hZ : preIdeal T j hj ≠ ⊤)
    (hb : IsBlowup (CategoryTheory.CategoryStruct.id T.scheme) (preIdeal T j hj))
    (hVlow : (lowerPre T j hj).Valid)
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (_hsm : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (preIdeal T j hj).subschemeι T.structMap))
    (hsnc : CoordinatesDef1 T.structMap (preIdeal T j hj) T.boundary)
    (_hsup : ((preIdeal T j hj).support : Set ↥T.scheme) ⊆ coSupport T.ideal T.mult)
    (hfac : ∃ J, preIdeal T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((preIdeal T j hj).support : Set ↥T.scheme))) :
    ∃ U₀ : (s.toBlowupSeq.obj 0).Opens,
      IsClosed ((U₀ : Set ↥(s.toBlowupSeq.obj 0))) ∧
      (((s.ideal 0).support : Set ↥(s.toBlowupSeq.obj 0)) ⊆
        (U₀ : Set ↥(s.toBlowupSeq.obj 0))) ∧
      (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.structMap],
        IsDBalanced T.base T.structMap (lowerIdealPre T j hj) T.mult) ∧
      (∀ [_instSm : AlgebraicGeometry.Smooth T.structMap]
         [_instFt : AlgebraicGeometry.LocallyOfFiniteType T.structMap]
         [_instCh : CharZero T.base],
        ∀ t ≤ s.length,
          GoingUpInv hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr U₀ t) := by
  obtain ⟨_, _, _, hm, _, hsmT, hsncT⟩ := id hV
  refine ⟨seqComplOpens T j hj s, isClosed_seqComplOpens T j hj s hopen,
    support_subset_seqComplOpens T j hj s hord hfac, ?_, ?_⟩
  · intro instFt
    have : AlgebraicGeometry.Smooth T.structMap := hsmT
    exact balanced_lowerIdealPre T hord hbal j hj hfac
  · intro instSm instFt instCh t ht
    have : AlgebraicGeometry.Smooth T.structMap := instSm
    have : AlgebraicGeometry.LocallyOfFiniteType T.structMap := instFt
    have : CharZero T.base := instCh
    exact goingUpInv_of_le hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr
      (seqComplOpens T j hj s) (balanced_lowerIdealPre T hord hbal j hj hfac) hm hVlow hlift
      (isClosed_seqComplOpens T j hj s hopen) (support_subset_seqComplOpens T j hj s hord hfac)
      (divisorReduction_lemma24 T j hj hb hsncT hsnc) (j_lt_lowerBdryPre T j hj)
      (bdry_getElem_lowerBdryPre hres hno T j hj s hpr)
      (comap_eraseIdx_lowerBdryPre hres hno T j hj s hpr) t ht

theorem ctrlIdeal_prepend_pushedPre_one (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (CategoryTheory.CategoryStruct.id T.scheme) (preIdeal T j hj))
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) :
    (BlowupData.prepend (preIdeal T j hj) hb
          (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).ctrlIdeal
        T.ideal T.mult 1 =
      (lowerIdealPre T j hj).comap
        (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj)
          s hpr).isoZero.hom := by
  rw [BlowupData.ctrlIdeal_succ, BlowupData.ctrlIdeal_zero, BlowupData.prepend_isoZero,
    BlowupData.prepend_map_zero, BlowupData.prepend_center_zero]
  exact (Scheme.IdealSheafData.comap_id (lowerIdealPre T j hj)).symm

theorem bdry_prepend_pushedPre_one (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : IsBlowup (CategoryTheory.CategoryStruct.id T.scheme) (preIdeal T j hj))
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) :
    (BlowupData.prepend (preIdeal T j hj) hb
          (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).bdry
        T.boundary 1 =
      List.map
        (fun D => D.comap
          (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr).isoZero.hom)
        (lowerBdryPre T j hj) := by
  rw [BlowupData.bdry_succ, BlowupData.bdry_zero, BlowupData.prepend_isoZero,
    BlowupData.prepend_map_zero, BlowupData.prepend_center_zero]
  exact (map_comap_id (lowerBdryPre T j hj)).symm

theorem isMarked_prepend_pushedPre (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (hlift : DivisorReductionDef2.{u})
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid)
    (hord : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hbal : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.structMap],
      IsDBalanced T.base T.structMap T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (hZ : preIdeal T j hj ≠ ⊤)
    (hb : IsBlowup (CategoryTheory.CategoryStruct.id T.scheme) (preIdeal T j hj))
    (hVlow : (lowerPre T j hj).Valid)
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hsm : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (preIdeal T j hj).subschemeι T.structMap))
    (hsnc : CoordinatesDef1 T.structMap (preIdeal T j hj) T.boundary)
    (hsup : ((preIdeal T j hj).support : Set ↥T.scheme) ⊆ coSupport T.ideal T.mult)
    (hfac : ∃ J, preIdeal T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((preIdeal T j hj).support : Set ↥T.scheme))) :
    (BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj)
          (lowerBdryPre T j hj) s hpr)).IsMarked T.structMap T.ideal T.mult T.boundary := by
  obtain ⟨U₀, hUcl, hUsupp, hbalLow, hinv⟩ :=
    exists_opens_goingUpInv_pre hres hno hlift T hV hord hbal j hj hZ hb hVlow s hpr hsm hsnc
      hsup hfac hopen
  obtain ⟨hch, hft, _, hm, _, hsmT, _⟩ := id hV
  have : CharZero T.base := hch
  have : AlgebraicGeometry.LocallyOfFiniteType T.structMap := hft
  have : AlgebraicGeometry.Smooth T.structMap := hsmT
  obtain ⟨Jfac, hJfac⟩ := hfac
  have hctrl1 := ctrlIdeal_prepend_pushedPre_one hres hno T j hj hb s hpr
  have hbdry1 := bdry_prepend_pushedPre_one hres hno T j hj hb s hpr
  have h0 : CategoryTheory.CategoryStruct.comp
      ((BlowupData.prepend (preIdeal T j hj) hb
        (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).proj 0)
      T.structMap = T.structMap := by
    rw [BlowupData.proj_prepend_zero]
    exact CategoryTheory.Category.id_comp T.structMap
  have hlen : (BlowupData.prepend (preIdeal T j hj) hb
      (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).length
      = s.length + 1 := by
    rw [BlowupData.prepend_length, pushed_length]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        refine ⟨Jfac, ?_⟩
        rw [BlowupData.prepend_map_zero, BlowupData.prepend_center_zero,
          BlowupData.ctrlIdeal_zero, BlowupData.prepend_isoZero]
        exact exceptionalIdeal_pow_mul_of_eq_id T.ideal (preIdeal T j hj) Jfac T.mult hJfac _ _
          rfl rfl
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [BlowupData.prepend_map_succ, BlowupData.prepend_center_succ,
          BlowupData.ctrlIdeal_prepend_succ (preIdeal T j hj) hb
            (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)
            T.ideal (lowerIdealPre T j hj) T.mult hctrl1 n]
        exact (hinv (n + 1) hn).divCtrl n (Nat.lt_succ_self n)
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        rw [BlowupData.prepend_center_zero, BlowupData.ctrlIdeal_zero,
          BlowupData.prepend_isoZero]
        exact support_subset_coSupport_comap_of_eq_id T.ideal (preIdeal T j hj) T.mult hsup _ rfl
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [BlowupData.prepend_center_succ,
          BlowupData.ctrlIdeal_prepend_succ (preIdeal T j hj) hb
            (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)
            T.ideal (lowerIdealPre T j hj) T.mult hctrl1 n]
        exact (hinv n (Nat.le_of_lt hn)).support_center_subset_coSupport hbalLow hm hVlow hUcl
          hUsupp hn
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        rw [h0]
        exact hsm
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [BlowupData.prepend_center_succ, BlowupData.proj_prepend_succ]
        exact smooth_pushed_center_comp hres hno T j hj (lowerIdealPre T j hj)
          (lowerBdryPre T j hj) s hpr n hn
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        have hb0 : (BlowupData.prepend (preIdeal T j hj) hb
            (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)).bdry
            T.boundary 0 = T.boundary := by
          rw [BlowupData.bdry_zero, BlowupData.prepend_isoZero]
          exact map_comap_id T.boundary
        rw [h0, hb0]
        exact hsnc
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        have h4 := (hinv n (Nat.le_of_lt hn)).divisorReduction_lemma8 hlift hm hVlow hUcl hUsupp hn
        rw [pushedStructMap_eq_comp_proj] at h4
        rw [BlowupData.prepend_center_succ, BlowupData.proj_prepend_succ,
          BlowupData.bdry_prepend_succ (preIdeal T j hj) hb
            (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)
            T.boundary (lowerBdryPre T j hj) hbdry1 n]
        exact h4

theorem comap_ctrlIdeal_prepend_pushedPre (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (hlift : DivisorReductionDef2.{u})
    (T : MarkedTriple.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid)
    (hord : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hbal : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.structMap],
      IsDBalanced T.base T.structMap T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (hZ : preIdeal T j hj ≠ ⊤)
    (hb : IsBlowup (CategoryTheory.CategoryStruct.id T.scheme) (preIdeal T j hj))
    (hVlow : (lowerPre T j hj).Valid)
    (s : (lowerPre T j hj).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (hsm : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (preIdeal T j hj).subschemeι T.structMap))
    (hsnc : CoordinatesDef1 T.structMap (preIdeal T j hj) T.boundary)
    (hsup : ((preIdeal T j hj).support : Set ↥T.scheme) ⊆ coSupport T.ideal T.mult)
    (hfac : ∃ J, preIdeal T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((preIdeal T j hj).support : Set ↥T.scheme)))
    (t : ℕ) (ht : t ≤ s.length) :
    ((BlowupData.prepend (preIdeal T j hj) hb
            (pushed hres hno T j hj (lowerIdealPre T j hj)
              (lowerBdryPre T j hj) s hpr)).ctrlIdeal T.ideal T.mult (t + 1)).comap
        (pushedEmb hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr t) =
      s.ideal t := by
  obtain ⟨_, _, _, _, hinv⟩ :=
    exists_opens_goingUpInv_pre hres hno hlift T hV hord hbal j hj hZ hb hVlow s hpr hsm hsnc
      hsup hfac hopen
  obtain ⟨hch, hft, _, _, _, hsmT, _⟩ := id hV
  have : CharZero T.base := hch
  have : AlgebraicGeometry.LocallyOfFiniteType T.structMap := hft
  have : AlgebraicGeometry.Smooth T.structMap := hsmT
  rw [BlowupData.ctrlIdeal_prepend_succ (preIdeal T j hj) hb
      (pushed hres hno T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj) s hpr)
      T.ideal (lowerIdealPre T j hj) T.mult
      (ctrlIdeal_prepend_pushedPre_one hres hno T j hj hb s hpr) t]
  exact (hinv t ht).comap_ctrlIdeal ht

end DivisorRedStep

end Hironaka

end
