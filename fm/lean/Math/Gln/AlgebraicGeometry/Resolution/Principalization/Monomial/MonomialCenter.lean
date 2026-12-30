import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.ControlledTransform
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.CenterOrderCompare
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderArithmetic
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.Derivations.SheafOrderDrop
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.ForMathlib.Topology
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLex
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocal
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqBookkeeping
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem isClosed_of_mem_components {Y : Scheme.{u}} {L : List Y.IdealSheafData}
    {J : Finset (Fin L.length)} {C : Set ↥Y} (hC : C ∈ components L J) : IsClosed C := by
  have h : IsComponentOf C (↑(interIdeal L J).support : Set ↥Y) :=
    (mem_components_iff L J C).1 hC
  have hclosed : IsClosed (↑(interIdeal L J).support : Set ↥Y) :=
    (interIdeal L J).support.2
  have hcl : closure C = C :=
    h.2.2 (closure C) h.1.closure subset_closure (closure_minimal h.2.1 hclosed)
  exact isClosed_of_closure_subset hcl.subset

theorem irreducible_of_mem_components {Y : Scheme.{u}} {L : List Y.IdealSheafData}
    {J : Finset (Fin L.length)} {C : Set ↥Y} (hC : C ∈ components L J) : IsIrreducible C := by
  have h : IsComponentOf C (↑(interIdeal L J).support : Set ↥Y) :=
    (mem_components_iff L J C).1 hC
  exact h.1

theorem isGenericPoint_genericPoint_of_mem_components {Y : Scheme.{u}}
    {L : List Y.IdealSheafData} {J : Finset (Fin L.length)} {C : Set ↥Y}
    (hC : C ∈ components L J) :
    IsGenericPoint (irreducible_of_mem_components hC).genericPoint C := by
  have hcl : closure C = C := (isClosed_of_mem_components hC).closure_eq
  have h : closure {(irreducible_of_mem_components hC).genericPoint} = closure C := by
    simp
  exact h.trans hcl

theorem orderAlong_eq_orderAt_genericPoint {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {L : List Y.IdealSheafData} {J : Finset (Fin L.length)} {C : Set ↥Y}
    (hC : C ∈ components L J) :
    orderAlong I C = orderAt I (irreducible_of_mem_components hC).genericPoint := by
  unfold orderAlong
  exact dif_pos (irreducible_of_mem_components hC)

theorem orderAlong_of_irreducible {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {C : Set ↥Y} (h : IsIrreducible C) : orderAlong I C = orderAt I h.genericPoint := by
  unfold orderAlong
  exact dif_pos h

theorem orderAlong_closure {Y : Scheme.{u}} (I : Y.IdealSheafData) {S : Set ↥Y}
    (hS : IsIrreducible S) {C : Set ↥Y} (hC : IsIrreducible C)
    (hcl : closure S = closure C) : orderAlong I S = orderAlong I C := by
  rw [orderAlong_of_irreducible I hS, orderAlong_of_irreducible I hC]
  have e1 : closure ({hS.genericPoint} : Set ↥Y) = closure S := by simp
  have e2 : closure ({hC.genericPoint} : Set ↥Y) = closure C := by simp
  have h1 : closure ({hS.genericPoint} : Set ↥Y) = closure ({hC.genericPoint} : Set ↥Y) := by
    rw [e1, e2, hcl]
  rw [(inseparable_iff_closure_eq.mpr h1).eq]

private theorem mem_support_bot {Y : Scheme.{u}} (x : ↥Y) :
    x ∈ (⊥ : Y.IdealSheafData).support := by
  rw [mem_support_iff_stalkIdeal_le_maximalIdeal, stalkIdeal_bot]
  exact bot_le

private theorem mem_support_sup_of_mem {Y : Scheme.{u}} {I J : Y.IdealSheafData} {x : ↥Y}
    (hI : x ∈ I.support) (hJ : x ∈ J.support) : x ∈ (I ⊔ J).support := by
  rw [mem_support_iff_stalkIdeal_le_maximalIdeal] at hI hJ ⊢
  rw [stalkIdeal_sup]
  exact sup_le hI hJ

private theorem mem_support_finsetSup_of_forall_mem {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (x : ↥Y) (S : Finset (Fin L.length)) (hx : ∀ j ∈ S, x ∈ (L.get j).support) :
    x ∈ (S.sup fun j => L.get j).support := by
  revert hx
  refine Finset.induction_on S ?_ ?_
  · intro _
    rw [Finset.sup_empty]
    exact mem_support_bot x
  · intro a s ha ih hS
    rw [Finset.sup_insert]
    exact mem_support_sup_of_mem (hS a (Finset.mem_insert_self a s))
      (ih fun j hj => hS j (Finset.mem_insert_of_mem hj))

theorem mem_support_interIdeal {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (x : ↥Y) (hx : ∀ j ∈ J, x ∈ (L.get j).support) :
    x ∈ (interIdeal L J).support := by
  have he : interIdeal L J = J.sup fun j => L.get j :=
    (interIdeal_eq L J).trans (Finset.sup_eq_iSup J fun j => L.get j).symm
  rw [he]
  exact mem_support_finsetSup_of_forall_mem L x J hx

theorem subset_support_iff_mem_of_mem_components (hGeom : MonomialGeomInputs.{u})
    {T : MarkedTriple.{u}} (hT : MonomialStep.IsLocallyMonomialTriple T)
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (hC : C ∈ components T.boundary J) (i : Fin T.boundary.length) :
    C ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J :=
  hGeom.components_subset_divisor_iff T hT.valid J C hC i

theorem genericPoint_mem_support_iff_mem (hGeom : MonomialGeomInputs.{u})
    {T : MarkedTriple.{u}} (hT : MonomialStep.IsLocallyMonomialTriple T)
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (hC : C ∈ components T.boundary J) (i : Fin T.boundary.length) :
    (irreducible_of_mem_components hC).genericPoint ∈ (T.boundary.get i).support ↔ i ∈ J := by
  have hgen : closure {(irreducible_of_mem_components hC).genericPoint} = C :=
    isGenericPoint_genericPoint_of_mem_components hC
  have hsub := subset_support_iff_mem_of_mem_components hGeom hT hC i
  have hcl : IsClosed (↑(T.boundary.get i).support : Set ↥T.scheme) :=
    (T.boundary.get i).support.2
  constructor
  · intro hx
    refine hsub.1 ?_
    have hx' : ({(irreducible_of_mem_components hC).genericPoint} : Set ↥T.scheme) ⊆
        (↑(T.boundary.get i).support : Set ↥T.scheme) := Set.singleton_subset_iff.2 hx
    have hsubc := hcl.closure_subset_iff.2 hx'
    rwa [hgen] at hsubc
  · intro hi
    have hmem : (irreducible_of_mem_components hC).genericPoint ∈
        closure ({(irreducible_of_mem_components hC).genericPoint} : Set ↥T.scheme) :=
      subset_closure rfl
    rw [hgen] at hmem
    exact hsub.2 hi hmem

theorem subset_coSupport_of_le_orderAlong {T : MarkedTriple.{u}} (hT : T.Valid)
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (hC : C ∈ components T.boundary J) (c : ℕ) (hc : (c : ℕ∞) ≤ orderAlong T.ideal C) :
    C ⊆ coSupport T.ideal c := by
  have : CharZero T.base := hT.charZero
  have : AlgebraicGeometry.Smooth T.structMap := hT.smooth
  have hmem : (irreducible_of_mem_components hC).genericPoint ∈ coSupport T.ideal c := by
    rw [mem_coSupport_iff, ← orderAlong_eq_orderAt_genericPoint T.ideal hC]
    exact hc
  have hclosed : IsClosed (coSupport T.ideal c) :=
    isClosed_coSupport T.base T.structMap T.ideal c
  have h2 : closure ({(irreducible_of_mem_components hC).genericPoint} : Set ↥T.scheme) = C :=
    isGenericPoint_genericPoint_of_mem_components hC
  have hsub :
      closure ({(irreducible_of_mem_components hC).genericPoint} : Set ↥T.scheme) ⊆
        coSupport T.ideal c :=
    closure_minimal (Set.singleton_subset_iff.2 hmem) hclosed
  rw [← h2]
  exact hsub

def supportIndices {Y : Scheme.{u}} (L : List Y.IdealSheafData) (x : ↥Y) :
    Finset (Fin L.length) :=
  @Finset.filter _ (fun j => x ∈ (L.get j).support) (Classical.decPred _) Finset.univ

theorem mem_supportIndices {Y : Scheme.{u}} (L : List Y.IdealSheafData) (x : ↥Y)
    (j : Fin L.length) : j ∈ supportIndices L x ↔ x ∈ (L.get j).support := by
  simp [supportIndices]

theorem orderAt_foldr_mul (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (x : ↥X) (L : List X.IdealSheafData) :
    orderAt (L.foldr (· * ·) ⊤) x = (L.map (fun I => orderAt I x)).sum := by
  induction L with
  | nil => simp [orderAt_top]
  | cons I L ih => simp [orderAt_mul k p, ih]

theorem orderAt_eq_sum_indicator (hGeom : MonomialGeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T) (U : T.scheme.Opens)
    (a : Fin T.boundary.length → ℕ)
    (hmon : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤)
    (x : ↥T.scheme) (hx : x ∈ U) :
    orderAt T.ideal x =
      ∑ j : Fin T.boundary.length,
        (a j : ℕ∞) *
          (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth T.structMap := hT.valid.smooth
  have : AlgebraicGeometry.Smooth U.ι := inferInstance
  have : AlgebraicGeometry.Smooth (U.ι ≫ T.structMap) := inferInstance
  have h1 : orderAt (T.ideal.comap U.ι) ⟨x, hx⟩ = orderAt T.ideal x :=
    orderAt_comap T.base T.structMap U.ι T.ideal ⟨x, hx⟩
  have h2 : orderAt (T.ideal.comap U.ι) ⟨x, hx⟩
      = ∑ i : Fin T.boundary.length,
          orderAt ((T.boundary.get i).comap U.ι ^ a i) ⟨x, hx⟩ := by
    rw [hmon, orderAt_foldr_mul T.base (U.ι ≫ T.structMap) ⟨x, hx⟩]
    simp [List.map_ofFn, List.sum_ofFn]
  have h3 : ∀ i : Fin T.boundary.length,
      orderAt ((T.boundary.get i).comap U.ι ^ a i) ⟨x, hx⟩
        = (a i : ℕ∞) *
            (↑(T.boundary.get i).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x := by
    intro i
    have hmemlist : T.boundary.get i ∈ T.boundary := by simp
    have hcomap : orderAt ((T.boundary.get i).comap U.ι) ⟨x, hx⟩
        = orderAt (T.boundary.get i) x :=
      orderAt_comap T.base T.structMap U.ι (T.boundary.get i) ⟨x, hx⟩
    rw [orderAt_pow T.base (U.ι ≫ T.structMap) ((T.boundary.get i).comap U.ι) (a i) ⟨x, hx⟩,
      hcomap]
    by_cases hmem : x ∈ (T.boundary.get i).support
    · have hset : x ∈ (↑(T.boundary.get i).support : Set ↥T.scheme) := hmem
      rw [hGeom.orderAt_boundary_eq_one T hT.valid (T.boundary.get i) hmemlist x hmem,
        Set.indicator_of_mem hset]
    · have hset : x ∉ (↑(T.boundary.get i).support : Set ↥T.scheme) := hmem
      rw [(orderAt_eq_zero_iff_not_mem_support (T.boundary.get i) x).2 hmem,
        Set.indicator_apply, if_neg hset]
  calc orderAt T.ideal x = orderAt (T.ideal.comap U.ι) ⟨x, hx⟩ := h1.symm
    _ = ∑ i : Fin T.boundary.length,
          orderAt ((T.boundary.get i).comap U.ι ^ a i) ⟨x, hx⟩ := h2
    _ = ∑ j : Fin T.boundary.length,
          (a j : ℕ∞) *
            (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x :=
        Finset.sum_congr rfl fun i _ => h3 i

private theorem indicator_one_of_not_mem {α : Type u} (s : Set α) (x : α) (h : x ∉ s) :
    s.indicator (fun _ => (1 : ℕ∞)) x = 0 := by
  simp [Set.indicator, h]

private theorem indicator_one_of_mem {α : Type u} (s : Set α) (x : α) (h : x ∈ s) :
    s.indicator (fun _ => (1 : ℕ∞)) x = 1 := by
  simp [Set.indicator, h]

theorem orderAlong_eq_sum_of_monomial (hGeom : MonomialGeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T) {J : Finset (Fin T.boundary.length)}
    {C : Set ↥T.scheme} (hC : C ∈ components T.boundary J) {x : ↥T.scheme} (hxC : x ∈ C)
    (U : T.scheme.Opens) (hxU : x ∈ U) (a : Fin T.boundary.length → ℕ)
    (hmon : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤) :
    orderAlong T.ideal C = ((∑ j ∈ J, a j : ℕ) : ℕ∞) := by
  have hgen : closure ({(irreducible_of_mem_components hC).genericPoint} : Set ↥T.scheme) = C :=
    isGenericPoint_genericPoint_of_mem_components hC
  have hξU0 : (irreducible_of_mem_components hC).genericPoint ∈ U := by
    by_contra hnot
    have h2 : C ⊆ (↑U : Set ↥T.scheme)ᶜ := by
      rw [← hgen]
      exact closure_minimal (Set.singleton_subset_iff.2 hnot)
        (TopologicalSpace.Opens.isOpen U).isClosed_compl
    exact h2 hxC hxU
  obtain ⟨ξ, hord, hξU, hξs⟩ :
      ∃ ξ : ↥T.scheme, orderAlong T.ideal C = orderAt T.ideal ξ ∧ ξ ∈ U ∧
        ∀ j : Fin T.boundary.length, (ξ ∈ (T.boundary.get j).support ↔ j ∈ J) :=
    ⟨(irreducible_of_mem_components hC).genericPoint,
      orderAlong_eq_orderAt_genericPoint T.ideal hC, hξU0,
      fun j => genericPoint_mem_support_iff_mem hGeom hT hC j⟩
  rw [hord, orderAt_eq_sum_indicator hGeom hT U a hmon ξ hξU]
  have hzero : ∀ j ∈ (Finset.univ : Finset (Fin T.boundary.length)), j ∉ J →
      (a j : ℕ∞) *
        (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) ξ = 0 := by
    intro j _ hj
    have h1 : ξ ∉ (↑(T.boundary.get j).support : Set ↥T.scheme) := fun hm => hj ((hξs j).1 hm)
    rw [indicator_one_of_not_mem _ ξ h1, mul_zero]
  have hone : ∀ j ∈ J,
      (a j : ℕ∞) *
        (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) ξ
        = (a j : ℕ∞) := by
    intro j hj
    have h1 : ξ ∈ (↑(T.boundary.get j).support : Set ↥T.scheme) := (hξs j).2 hj
    rw [indicator_one_of_mem _ ξ h1, mul_one]
  rw [← Finset.sum_subset (Finset.subset_univ J) hzero, Finset.sum_congr rfl hone]
  exact (Nat.cast_sum J a).symm

theorem orderAt_eq_sum_supportIndices (hGeom : MonomialGeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T) (x : ↥T.scheme) (U : T.scheme.Opens)
    (hxU : x ∈ U) (a : Fin T.boundary.length → ℕ)
    (hmon : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤) :
    orderAt T.ideal x = ((∑ j ∈ supportIndices T.boundary x, a j : ℕ) : ℕ∞) := by
  classical
  have h2 : ∀ j ∈ (Finset.univ : Finset (Fin T.boundary.length)),
      j ∉ supportIndices T.boundary x →
      (a j : ℕ∞) *
          (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x = 0 := by
    intro j _ hj
    have hx : x ∉ (↑(T.boundary.get j).support : Set ↥T.scheme) := by
      intro hmem
      exact hj ((mem_supportIndices T.boundary x j).2 hmem)
    rw [Set.indicator_apply, if_neg hx, mul_zero]
  have h1 : ∀ j ∈ supportIndices T.boundary x,
      (a j : ℕ∞) *
          (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x
        = (a j : ℕ∞) := by
    intro j hj
    have hx : x ∈ (↑(T.boundary.get j).support : Set ↥T.scheme) :=
      (mem_supportIndices T.boundary x j).1 hj
    rw [Set.indicator_apply, if_pos hx]
    exact mul_one _
  rw [orderAt_eq_sum_indicator hGeom hT U a hmon x hxU, Nat.cast_sum,
    ← Finset.sum_subset (Finset.subset_univ (supportIndices T.boundary x)) h2]
  exact Finset.sum_congr rfl h1

private theorem mem_components_of_isCandidate {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (m : ℕ) (L : List Y.IdealSheafData) (r : ℕ) (J : Finset (Fin L.length)) (C : Set ↥Y)
    (h : IsCandidate I m L r J C) : C ∈ components L J := by
  unfold IsCandidate at h
  simp only [mem_components_iff] at h ⊢
  tauto

theorem finite_candidatePairs (hGeom : MonomialGeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T) :
    {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      ∃ r : ℕ, IsCandidate T.ideal T.mult T.boundary r p.1 p.2}.Finite := by
  classical
  have hfin : (⋃ J : Finset (Fin T.boundary.length),
      (fun C : Set ↥T.scheme => ((J, C) : Finset (Fin T.boundary.length) × Set ↥T.scheme)) ''
        components T.boundary J).Finite :=
    Set.finite_iUnion fun J =>
      Set.Finite.image
        (fun C : Set ↥T.scheme => ((J, C) : Finset (Fin T.boundary.length) × Set ↥T.scheme))
        (hGeom.components_finite T hT.valid J)
  refine hfin.subset ?_
  rintro ⟨J, C⟩ ⟨r, hcand⟩
  have hmem : C ∈ components T.boundary J :=
    mem_components_of_isCandidate T.ideal T.mult T.boundary r J C hcand
  exact Set.mem_iUnion.2 ⟨J, Set.mem_image_of_mem _ hmem⟩

private theorem lt_top_of_le_natCast {a : ℕ∞} {B : ℕ} (h : a ≤ (B : ℕ∞)) : a < ⊤ :=
  h.trans_lt (ENat.natCast_lt_top B)

theorem orderAlong_lt_top_of_isCandidate (hGeom : MonomialGeomInputs.{u})
    {T : MarkedTriple.{u}} (hT : MonomialStep.IsLocallyMonomialTriple T) {r : ℕ}
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (hcand : IsCandidate T.ideal T.mult T.boundary r J C) :
    orderAlong T.ideal C < ⊤ := by
  have hC : C ∈ components T.boundary J := by
    unfold IsCandidate at hcand
    tauto
  obtain ⟨B, hB⟩ :=
    hGeom.orderAt_bounded T hT.valid T.ideal hT.valid.nonzeroOnComponents
  rw [orderAlong_eq_orderAt_genericPoint T.ideal hC]
  exact lt_top_of_le_natCast (hB _)

private theorem minLevel_eq_sInf_levels {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    minLevel I m L =
      sInf {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        IsCandidate I m L r J C} := rfl

theorem minLevel_spec {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData)
    (hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      IsCandidate I m L r J C) :
    1 ≤ minLevel I m L ∧
      (∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        IsCandidate I m L (minLevel I m L) J C) ∧
      (∀ r : ℕ, 1 ≤ r → ∀ (J : Finset (Fin L.length)) (C : Set ↥Y),
        IsCandidate I m L r J C → minLevel I m L ≤ r) := by
  classical
  have hne : {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      IsCandidate I m L r J C}.Nonempty := hex
  have hmem : minLevel I m L ∈ {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      IsCandidate I m L r J C} := by
    rw [minLevel_eq_sInf_levels I m L]
    exact Nat.sInf_mem hne
  obtain ⟨h1, h2⟩ := hmem
  refine ⟨h1, h2, ?_⟩
  intro r hr J C hcand
  rw [minLevel_eq_sInf_levels I m L]
  exact Nat.sInf_le ⟨hr, J, C, hcand⟩

theorem minLevel_eq_zero_iff {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    minLevel I m L = 0 ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        IsCandidate I m L r J C := by
  rw [minLevel_eq_sInf_levels I m L, Nat.sInf_eq_zero]
  constructor
  · rintro (h0 | hempty) hex
    · obtain ⟨h1, -⟩ := h0
      omega
    · obtain ⟨r, hr⟩ := hex
      have h2 : r ∈ (∅ : Set ℕ) := by
        rw [← hempty]
        exact hr
      exact (Set.mem_empty_iff_false r).mp h2
  · intro hne
    refine Or.inr ?_
    ext r
    constructor
    · intro hr
      exact (hne ⟨r, hr⟩).elim
    · intro hr
      exact ((Set.mem_empty_iff_false r).mp hr).elim

theorem one_le_minLevel_of_ne_zero {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (h : minLevel I m L ≠ 0) : 1 ≤ minLevel I m L :=
  Nat.pos_of_ne_zero h

theorem exists_isCandidate_minLevel {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (h : minLevel I m L ≠ 0) :
    ∃ (J : Finset (Fin L.length)) (C : Set ↥Y), IsCandidate I m L (minLevel I m L) J C := by
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      IsCandidate I m L r J C := by
    by_contra hc
    exact h ((minLevel_eq_zero_iff I m L).2 hc)
  exact (minLevel_spec I m L hex).2.1

private theorem maxOrder_eq_iSup_orderAlong {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    maxOrder I m L =
      ⨆ J : Finset (Fin L.length), ⨆ C : Set ↥Y,
        ⨆ _ : IsCandidate I m L (minLevel I m L) J C, orderAlong I C :=
  rfl

theorem maxOrder_spec (hGeom : MonomialGeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T)
    (h : minLevel T.ideal T.mult T.boundary ≠ 0) :
    (∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        IsCandidate T.ideal T.mult T.boundary (minLevel T.ideal T.mult T.boundary) J C ∧
          orderAlong T.ideal C = maxOrder T.ideal T.mult T.boundary) ∧
      (∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        IsCandidate T.ideal T.mult T.boundary (minLevel T.ideal T.mult T.boundary) J C →
          orderAlong T.ideal C ≤ maxOrder T.ideal T.mult T.boundary) ∧
      ((T.mult : ℕ∞) ≤ maxOrder T.ideal T.mult T.boundary) ∧
      maxOrder T.ideal T.mult T.boundary < ⊤ := by
  classical
  obtain ⟨J₁, C₁, hcand₁⟩ := exists_isCandidate_minLevel T.ideal T.mult T.boundary h
  have hsub : {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
        IsCandidate T.ideal T.mult T.boundary (minLevel T.ideal T.mult T.boundary) p.1 p.2} ⊆
      {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
        ∃ r : ℕ, IsCandidate T.ideal T.mult T.boundary r p.1 p.2} := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    exact ⟨minLevel T.ideal T.mult T.boundary, hp⟩
  have hfin : {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      IsCandidate T.ideal T.mult T.boundary (minLevel T.ideal T.mult T.boundary)
        p.1 p.2}.Finite :=
    (finite_candidatePairs hGeom hT).subset hsub
  have hne : {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      IsCandidate T.ideal T.mult T.boundary (minLevel T.ideal T.mult T.boundary)
        p.1 p.2}.Nonempty := ⟨(J₁, C₁), hcand₁⟩
  obtain ⟨p₀, hmem₀, hmax₀⟩ :=
    Set.exists_max_image _
      (fun q : Finset (Fin T.boundary.length) × Set ↥T.scheme => orderAlong T.ideal q.2) hfin hne
  have hcand₀ : IsCandidate T.ideal T.mult T.boundary (minLevel T.ideal T.mult T.boundary)
      p₀.1 p₀.2 := hmem₀
  have hkey : maxOrder T.ideal T.mult T.boundary = orderAlong T.ideal p₀.2 := by
    rw [maxOrder_eq_iSup_orderAlong]
    refine le_antisymm ?_ ?_
    · apply iSup_le
      intro J
      apply iSup_le
      intro C
      apply iSup_le
      intro hc
      exact hmax₀ (J, C) hc
    · exact le_iSup_of_le p₀.1 (le_iSup_of_le p₀.2 (le_iSup_of_le hcand₀ le_rfl))
  refine ⟨⟨p₀.1, p₀.2, hcand₀, hkey.symm⟩, ?_, ?_, ?_⟩
  · intro J C hc
    rw [hkey]
    exact hmax₀ (J, C) hc
  · rw [hkey]
    have hcomp := hcand₀
    unfold IsCandidate at hcomp
    exact hcomp.2.2
  · rw [hkey]
    exact orderAlong_lt_top_of_isCandidate hGeom hT hcand₀

theorem exists_isBest (hGeom : MonomialGeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T)
    (h : minLevel T.ideal T.mult T.boundary ≠ 0) :
    ∃ J : Finset (Fin T.boundary.length), IsBest T.ideal T.mult T.boundary J := by
  obtain ⟨J, C, hcand, hord⟩ := (maxOrder_spec hGeom hT h).1
  refine ⟨J, ?_⟩
  unfold IsBest
  exact ⟨C, hcand, hord⟩

private theorem maxCode_eq_sSup_codes {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    maxCode I m L =
      sSup {c : ℕ | ∃ J : Finset (Fin L.length), IsBest I m L J ∧ encodeFinset J = c} := rfl

private theorem card_eq_minLevel_of_isBest {Y : Scheme.{u}} {I : Y.IdealSheafData}
    {m : ℕ} {L : List Y.IdealSheafData} {J : Finset (Fin L.length)} (hJ : IsBest I m L J) :
    J.card = minLevel I m L := by
  unfold IsBest at hJ
  obtain ⟨C, hcand, -⟩ := hJ
  unfold IsCandidate at hcand
  exact hcand.1

theorem chosenIndices_optimal (hGeom : MonomialGeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T)
    (h : minLevel T.ideal T.mult T.boundary ≠ 0) :
    IsBest T.ideal T.mult T.boundary (chosenIndices T.ideal T.mult T.boundary) ∧
      ∀ J : Finset (Fin T.boundary.length), IsBest T.ideal T.mult T.boundary J →
        ¬ List.Lex (· < ·) (MonomialStep.sortedPositions J)
            (MonomialStep.sortedPositions (chosenIndices T.ideal T.mult T.boundary)) := by
  classical
  obtain ⟨J0, hJ0⟩ := exists_isBest hGeom hT h
  have hbdd : BddAbove {c : ℕ | ∃ J : Finset (Fin T.boundary.length),
      IsBest T.ideal T.mult T.boundary J ∧ encodeFinset J = c} := by
    refine Set.Finite.bddAbove (Set.Finite.subset
      (Set.finite_range (fun J : Finset (Fin T.boundary.length) => encodeFinset J)) ?_)
    rintro c ⟨J, -, rfl⟩
    exact Set.mem_range_self J
  have hne : {c : ℕ | ∃ J : Finset (Fin T.boundary.length),
      IsBest T.ideal T.mult T.boundary J ∧ encodeFinset J = c}.Nonempty :=
    ⟨encodeFinset J0, ⟨J0, hJ0, rfl⟩⟩
  have hex : ∃ J : Finset (Fin T.boundary.length),
      IsBest T.ideal T.mult T.boundary J ∧
        encodeFinset J = maxCode T.ideal T.mult T.boundary := by
    have hmem : maxCode T.ideal T.mult T.boundary ∈
        {c : ℕ | ∃ J : Finset (Fin T.boundary.length),
          IsBest T.ideal T.mult T.boundary J ∧ encodeFinset J = c} := by
      rw [maxCode_eq_sSup_codes]
      exact Nat.sSup_mem hne hbdd
    exact hmem
  have hchosen : IsBest T.ideal T.mult T.boundary (chosenIndices T.ideal T.mult T.boundary) ∧
      encodeFinset (chosenIndices T.ideal T.mult T.boundary)
        = maxCode T.ideal T.mult T.boundary := by
    unfold chosenIndices
    rw [dif_pos hex]
    exact hex.choose_spec
  refine ⟨hchosen.1, ?_⟩
  intro J hJ hlex
  have hcard : J.card = (chosenIndices T.ideal T.mult T.boundary).card := by
    rw [card_eq_minLevel_of_isBest hJ, card_eq_minLevel_of_isBest hchosen.1]
  have hlt : encodeFinset (chosenIndices T.ideal T.mult T.boundary) < encodeFinset J :=
    (MonomialStep.encodeFinset_lt_iff_lex J (chosenIndices T.ideal T.mult T.boundary) hcard).2
      hlex
  have hle : encodeFinset J ≤ encodeFinset (chosenIndices T.ideal T.mult T.boundary) := by
    rw [hchosen.2, maxCode_eq_sSup_codes]
    exact le_csSup hbdd ⟨J, hJ, rfl⟩
  exact absurd hlt (not_lt.2 hle)

theorem card_chosenIndices (hGeom : MonomialGeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T)
    (h : minLevel T.ideal T.mult T.boundary ≠ 0) :
    (chosenIndices T.ideal T.mult T.boundary).card = minLevel T.ideal T.mult T.boundary := by
  have hbest := (chosenIndices_optimal hGeom hT h).1
  unfold IsBest at hbest
  obtain ⟨C, hcand⟩ := hbest
  unfold IsCandidate at hcand
  tauto

theorem centerIdeal_eq_top_of_minLevel_eq_zero {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (h : minLevel I m L = 0) : centerIdeal I m L = ⊤ := by
  unfold centerIdeal
  simp [h]

def optimalComponents {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : Set (Set ↥Y) :=
  {C : Set ↥Y |
    IsCandidate I m L (minLevel I m L) (chosenIndices I m L) C ∧
      orderAlong I C = maxOrder I m L}

theorem mem_optimalComponents_iff {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (C : Set ↥Y) :
    C ∈ optimalComponents I m L ↔
      IsCandidate I m L (minLevel I m L) (chosenIndices I m L) C ∧
        orderAlong I C = maxOrder I m L :=
  Iff.rfl

theorem optimalComponents_subset_components {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    optimalComponents I m L ⊆ components L (chosenIndices I m L) := by
  intro C hC
  exact mem_components_of_isCandidate I m L (minLevel I m L) (chosenIndices I m L) C
    ((mem_optimalComponents_iff I m L C).1 hC).1

theorem isOpen_preimage_sUnion_optimalComponents (hGeom : MonomialGeomInputs.{u})
    {T : MarkedTriple.{u}} (hT : MonomialStep.IsLocallyMonomialTriple T) :
    IsOpen (⇑(interIdeal T.boundary (chosenIndices T.ideal T.mult T.boundary)).subschemeι ⁻¹'
      ⋃₀ optimalComponents T.ideal T.mult T.boundary) :=
  hGeom.sUnion_isOpen T hT.valid _ _
    (optimalComponents_subset_components T.ideal T.mult T.boundary)

theorem centerSet_eq_sUnion_optimalComponents {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    centerSet I m L = ⋃₀ optimalComponents I m L := by
  ext x
  simp [centerSet, optimalComponents, Set.mem_sUnion]

theorem isOpen_preimage_centerSet (hGeom : MonomialGeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T) :
    IsOpen (⇑(interIdeal T.boundary (chosenIndices T.ideal T.mult T.boundary)).subschemeι ⁻¹'
      centerSet T.ideal T.mult T.boundary) := by
  rw [centerSet_eq_sUnion_optimalComponents]
  exact isOpen_preimage_sUnion_optimalComponents hGeom hT

private theorem sublocusIdeal_eq_componentsIdeal {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (𝒞 : Set (Set ↥Y))
    (S : Set ↥(interIdeal L J).subscheme)
    (hEq : S = ⇑(interIdeal L J).subschemeι ⁻¹' ⋃₀ 𝒞)
    (hS : IsOpen S) (hop : IsOpen (⇑(interIdeal L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    sublocusIdeal (interIdeal L J).subschemeι S hS = componentsIdeal L J 𝒞 hop := by
  subst hEq
  rfl

theorem centerIdeal_eq_componentsIdeal (hGeom : MonomialGeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T)
    (h : minLevel T.ideal T.mult T.boundary ≠ 0) :
    centerIdeal T.ideal T.mult T.boundary =
      componentsIdeal T.boundary (chosenIndices T.ideal T.mult T.boundary)
        (optimalComponents T.ideal T.mult T.boundary)
        (isOpen_preimage_sUnion_optimalComponents hGeom hT) := by
  have hc : minLevel T.ideal T.mult T.boundary ≠ 0 ∧
      IsOpen (⇑(interIdeal T.boundary (chosenIndices T.ideal T.mult T.boundary)).subschemeι ⁻¹'
        centerSet T.ideal T.mult T.boundary) :=
    ⟨h, isOpen_preimage_centerSet hGeom hT⟩
  unfold centerIdeal
  rw [dif_pos hc]
  exact sublocusIdeal_eq_componentsIdeal T.boundary (chosenIndices T.ideal T.mult T.boundary)
    (optimalComponents T.ideal T.mult T.boundary) _
    (by rw [centerSet_eq_sUnion_optimalComponents]) _ _

theorem support_centerIdeal (hGeom : MonomialGeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T)
    (h : minLevel T.ideal T.mult T.boundary ≠ 0) :
    (↑(centerIdeal T.ideal T.mult T.boundary).support : Set ↥T.scheme) =
      centerSet T.ideal T.mult T.boundary := by
  rw [centerSet_eq_sUnion_optimalComponents T.ideal T.mult T.boundary,
    centerIdeal_eq_componentsIdeal hGeom hT h]
  exact hGeom.center_support T hT.valid _ _
    (optimalComponents_subset_components T.ideal T.mult T.boundary) _

theorem centerSet_nonempty (hGeom : MonomialGeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T)
    (h : minLevel T.ideal T.mult T.boundary ≠ 0) :
    (centerSet T.ideal T.mult T.boundary).Nonempty := by
  have hbest := (chosenIndices_optimal hGeom hT h).1
  unfold IsBest at hbest
  obtain ⟨C, hcand, hord⟩ := hbest
  have hmem : C ∈ optimalComponents T.ideal T.mult T.boundary :=
    (mem_optimalComponents_iff T.ideal T.mult T.boundary C).2 ⟨hcand, hord⟩
  have hC : C ∈ components T.boundary (chosenIndices T.ideal T.mult T.boundary) :=
    mem_components_of_isCandidate T.ideal T.mult T.boundary
      (minLevel T.ideal T.mult T.boundary) (chosenIndices T.ideal T.mult T.boundary) C hcand
  obtain ⟨x, hx⟩ := (irreducible_of_mem_components hC).1
  refine ⟨x, ?_⟩
  rw [centerSet_eq_sUnion_optimalComponents T.ideal T.mult T.boundary]
  exact Set.mem_sUnion.2 ⟨C, hmem, hx⟩

theorem centerIdeal_ne_top (hGeom : MonomialGeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T)
    (h : minLevel T.ideal T.mult T.boundary ≠ 0) :
    centerIdeal T.ideal T.mult T.boundary ≠ ⊤ := by
  intro htop
  obtain ⟨x, hx⟩ := centerSet_nonempty hGeom hT h
  have hsupp := support_centerIdeal hGeom hT h
  have hxmem : x ∈ (↑(centerIdeal T.ideal T.mult T.boundary).support : Set ↥T.scheme) := by
    rw [hsupp]
    exact hx
  have hx2 : x ∈ (centerIdeal T.ideal T.mult T.boundary).support := hxmem
  rw [mem_support_iff_stalkIdeal_ne_top, htop, stalkIdeal_top] at hx2
  exact hx2 rfl

theorem centerIdeal_smooth (hGeom : MonomialGeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T)
    (h : minLevel T.ideal T.mult T.boundary ≠ 0) :
    AlgebraicGeometry.Smooth
      ((centerIdeal T.ideal T.mult T.boundary).subschemeι ≫ T.structMap) := by
  rw [centerIdeal_eq_componentsIdeal hGeom hT h]
  exact hGeom.center_smooth T hT.valid _ _
    (optimalComponents_subset_components T.ideal T.mult T.boundary) _

theorem monomial_lemma1 (hGeom : MonomialGeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T)
    (h : minLevel T.ideal T.mult T.boundary ≠ 0) :
    CoordinatesDef1 T.structMap (centerIdeal T.ideal T.mult T.boundary) T.boundary := by
  rw [centerIdeal_eq_componentsIdeal hGeom hT h]
  exact hGeom.markedOrderReductionField1 T hT.valid _ _
    (optimalComponents_subset_components T.ideal T.mult T.boundary) _

theorem support_centerIdeal_subset_coSupport (hGeom : MonomialGeomInputs.{u})
    {T : MarkedTriple.{u}} (hT : MonomialStep.IsLocallyMonomialTriple T)
    (h : minLevel T.ideal T.mult T.boundary ≠ 0) :
    (↑(centerIdeal T.ideal T.mult T.boundary).support : Set ↥T.scheme) ⊆
      coSupport T.ideal T.mult := by
  rw [support_centerIdeal hGeom hT h,
    centerSet_eq_sUnion_optimalComponents T.ideal T.mult T.boundary]
  rintro x ⟨C, hC, hxC⟩
  have hcand : IsCandidate T.ideal T.mult T.boundary (minLevel T.ideal T.mult T.boundary)
      (chosenIndices T.ideal T.mult T.boundary) C :=
    ((mem_optimalComponents_iff T.ideal T.mult T.boundary C).1 hC).1
  have hmem : C ∈ components T.boundary (chosenIndices T.ideal T.mult T.boundary) :=
    mem_components_of_isCandidate T.ideal T.mult T.boundary
      (minLevel T.ideal T.mult T.boundary) (chosenIndices T.ideal T.mult T.boundary) C hcand
  have hord : (T.mult : ℕ∞) ≤ orderAlong T.ideal C := by
    have hcomp := hcand
    unfold IsCandidate at hcomp
    exact hcomp.2.2
  exact subset_coSupport_of_le_orderAlong hT.valid hmem T.mult hord hxC

theorem support_centerIdeal_subset_boundary (hGeom : MonomialGeomInputs.{u})
    {T : MarkedTriple.{u}} (hT : MonomialStep.IsLocallyMonomialTriple T)
    (h : minLevel T.ideal T.mult T.boundary ≠ 0) :
    (↑(centerIdeal T.ideal T.mult T.boundary).support : Set ↥T.scheme) ⊆
      ⋃ D ∈ T.boundary, (↑D.support : Set ↥T.scheme) := by
  rw [support_centerIdeal hGeom hT h,
    centerSet_eq_sUnion_optimalComponents T.ideal T.mult T.boundary]
  intro x hx
  obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.1 hx
  have hCcomp : C ∈ components T.boundary (chosenIndices T.ideal T.mult T.boundary) :=
    optimalComponents_subset_components T.ideal T.mult T.boundary hC
  have hcard : (chosenIndices T.ideal T.mult T.boundary).card =
      minLevel T.ideal T.mult T.boundary := card_chosenIndices hGeom hT h
  have hne : (chosenIndices T.ideal T.mult T.boundary).Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Nat.pos_of_ne_zero h
  obtain ⟨j, hj⟩ := hne
  have hsub : C ⊆ (↑(T.boundary.get j).support : Set ↥T.scheme) :=
    (subset_support_iff_mem_of_mem_components hGeom hT hCcomp j).2 hj
  have hmemlist : T.boundary.get j ∈ T.boundary := by simp
  exact Set.mem_iUnion₂.2 ⟨T.boundary.get j, hmemlist, hsub hxC⟩

theorem exists_controlledTransform_centerIdeal (hGeom : MonomialGeomInputs.{u})
    {T : MarkedTriple.{u}} (hT : MonomialStep.IsLocallyMonomialTriple T)
    (h : minLevel T.ideal T.mult T.boundary ≠ 0) :
    ∃ J : (blowup (centerIdeal T.ideal T.mult T.boundary)).IdealSheafData,
      ((centerIdeal T.ideal T.mult T.boundary).comap
            (blowup.proj (centerIdeal T.ideal T.mult T.boundary))) ^ T.mult * J =
        T.ideal.comap (blowup.proj (centerIdeal T.ideal T.mult T.boundary)) := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth T.structMap := hT.valid.smooth
  have : AlgebraicGeometry.IsNoetherian T.scheme := hT.valid.isNoetherian
  have : AlgebraicGeometry.IsNoetherian (blowup (centerIdeal T.ideal T.mult T.boundary)) :=
    isNoetherian_of_isBlowup (blowup.isBlowup_proj (centerIdeal T.ideal T.mult T.boundary))
  have hle : T.ideal ≤ centerIdeal T.ideal T.mult T.boundary ^ T.mult :=
    derivations_lemma2 T.structMap (centerIdeal T.ideal T.mult T.boundary) T.ideal T.boundary
      (monomial_lemma1 hGeom hT h) T.mult (support_centerIdeal_subset_coSupport hGeom hT h)
  obtain ⟨J, hJ, -⟩ :=
    existsUnique_mul_pow_eq_comap_of_isBlowup
      (blowup.proj (centerIdeal T.ideal T.mult T.boundary))
      (centerIdeal T.ideal T.mult T.boundary) T.ideal T.mult
      (blowup.isBlowup_proj (centerIdeal T.ideal T.mult T.boundary)) hle
  exact ⟨J, hJ⟩

theorem centerIdeal_stepOK (hGeom : MonomialGeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T)
    (h : minLevel T.ideal T.mult T.boundary ≠ 0) :
    centerIdeal T.ideal T.mult T.boundary ≠ ⊤ ∧
      AlgebraicGeometry.Smooth
        ((centerIdeal T.ideal T.mult T.boundary).subschemeι ≫ T.structMap) ∧
      CoordinatesDef1 T.structMap (centerIdeal T.ideal T.mult T.boundary) T.boundary ∧
      (↑(centerIdeal T.ideal T.mult T.boundary).support : Set ↥T.scheme) ⊆
        coSupport T.ideal T.mult ∧
      (∃ J : (blowup (centerIdeal T.ideal T.mult T.boundary)).IdealSheafData,
        ((centerIdeal T.ideal T.mult T.boundary).comap
              (blowup.proj (centerIdeal T.ideal T.mult T.boundary))) ^ T.mult * J =
          T.ideal.comap (blowup.proj (centerIdeal T.ideal T.mult T.boundary))) :=
  ⟨centerIdeal_ne_top hGeom hT h, centerIdeal_smooth hGeom hT h, monomial_lemma1 hGeom hT h,
    support_centerIdeal_subset_coSupport hGeom hT h,
    exists_controlledTransform_centerIdeal hGeom hT h⟩

theorem exists_isComponentOf_mem {Y : Scheme.{u}} (S : Set ↥Y) (x : ↥Y) (hx : x ∈ S) :
    ∃ C : Set ↥Y, x ∈ C ∧ IsComponentOf C S := by
  have hsing : IsPreirreducible ({(⟨x, hx⟩ : ↥S)} : Set ↥S) := by
    intro u v _ _ hu hv
    obtain ⟨p, hp, hpu⟩ := hu
    obtain ⟨q, hq, hqv⟩ := hv
    rw [Set.mem_singleton_iff] at hp hq
    subst hp
    subst hq
    exact ⟨(⟨x, hx⟩ : ↥S), rfl, hpu, hqv⟩
  obtain ⟨t, ht, hts, hmax⟩ := exists_preirreducible ({(⟨x, hx⟩ : ↥S)} : Set ↥S) hsing
  have hxt : (⟨x, hx⟩ : ↥S) ∈ t := hts (Set.mem_singleton_iff.2 rfl)
  have hxim : x ∈ Subtype.val '' t := ⟨(⟨x, hx⟩ : ↥S), hxt, rfl⟩
  have hsubS : Subtype.val '' t ⊆ S := by
    rintro y ⟨p, -, rfl⟩
    exact p.2
  have hpre : IsPreirreducible (Subtype.val '' t) := by
    intro u v hu hv hu' hv'
    obtain ⟨p, hpim, hpu⟩ := hu'
    obtain ⟨q, hqim, hqv⟩ := hv'
    obtain ⟨p', hp't, hp'eq⟩ := hpim
    obtain ⟨q', hq't, hq'eq⟩ := hqim
    have hp'u : p' ∈ Subtype.val ⁻¹' u := by
      rw [Set.mem_preimage, hp'eq]
      exact hpu
    have hq'v : q' ∈ Subtype.val ⁻¹' v := by
      rw [Set.mem_preimage, hq'eq]
      exact hqv
    obtain ⟨r, hrt, hru, hrv⟩ :=
      ht (Subtype.val ⁻¹' u) (Subtype.val ⁻¹' v) (hu.preimage continuous_subtype_val)
        (hv.preimage continuous_subtype_val) ⟨p', hp't, hp'u⟩ ⟨q', hq't, hq'v⟩
    exact ⟨(r : ↥Y), ⟨r, hrt, rfl⟩, hru, hrv⟩
  have hirr : IsIrreducible (Subtype.val '' t) := ⟨⟨x, hxim⟩, hpre⟩
  have hmaxi : ∀ C' : Set ↥Y, IsIrreducible C' → Subtype.val '' t ⊆ C' → C' ⊆ S →
      C' = Subtype.val '' t := by
    intro C' hC' hle hC'S
    have hpre' : IsPreirreducible (Subtype.val ⁻¹' C' : Set ↥S) := by
      intro u v hu hv hu' hv'
      obtain ⟨u₀, hu₀, hu₀e⟩ : ∃ u₀ : Set ↥Y, IsOpen u₀ ∧ Subtype.val ⁻¹' u₀ = u :=
        isOpen_induced_iff.1 hu
      obtain ⟨v₀, hv₀, hv₀e⟩ : ∃ v₀ : Set ↥Y, IsOpen v₀ ∧ Subtype.val ⁻¹' v₀ = v :=
        isOpen_induced_iff.1 hv
      subst hu₀e
      subst hv₀e
      obtain ⟨p, hp, hpu⟩ := hu'
      obtain ⟨q, hq, hqv⟩ := hv'
      obtain ⟨y, hyC', hyu, hyv⟩ :=
        hC'.2 u₀ v₀ hu₀ hv₀ ⟨(p : ↥Y), hp, hpu⟩ ⟨(q : ↥Y), hq, hqv⟩
      exact ⟨(⟨y, hC'S hyC'⟩ : ↥S), hyC', hyu, hyv⟩
    have hsubt : t ⊆ Subtype.val ⁻¹' C' := fun p hp => hle ⟨p, hp, rfl⟩
    have hkey : Subtype.val ⁻¹' C' = t := hmax _ hpre' hsubt
    refine Set.Subset.antisymm ?_ hle
    intro y hy
    refine ⟨(⟨y, hC'S hy⟩ : ↥S), ?_, rfl⟩
    rw [← hkey]
    exact hy
  refine ⟨Subtype.val '' t, hxim, ?_⟩
  show IsIrreducible (Subtype.val '' t) ∧ Subtype.val '' t ⊆ S ∧
    ∀ C' : Set ↥Y, IsIrreducible C' → Subtype.val '' t ⊆ C' → C' ⊆ S → C' = Subtype.val '' t
  exact ⟨hirr, hsubS, hmaxi⟩

theorem exists_mem_components_of_mem_support_interIdeal {Y : Scheme.{u}}
    (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) (x : ↥Y)
    (hx : x ∈ (↑(interIdeal L J).support : Set ↥Y)) :
    ∃ C : Set ↥Y, x ∈ C ∧ C ∈ components L J := by
  obtain ⟨C, hxC, hcomp⟩ :=
    exists_isComponentOf_mem (↑(interIdeal L J).support : Set ↥Y) x hx
  exact ⟨C, hxC, (mem_components_iff L J C).2 hcomp⟩

theorem coSupport_eq_empty_of_minLevel_eq_zero (hGeom : MonomialGeomInputs.{u})
    {T : MarkedTriple.{u}} (hT : MonomialStep.IsLocallyMonomialTriple T)
    (h : minLevel T.ideal T.mult T.boundary = 0) :
    coSupport T.ideal T.mult = (∅ : Set ↥T.scheme) := by
  classical
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨U, hxU, a, hmon⟩ := hT.monomialNear x hx
  have hmult : 1 ≤ T.mult := hT.valid.one_le_mult
  have hmle : (T.mult : ℕ∞) ≤ orderAt T.ideal x := (mem_coSupport_iff _ _ _).1 hx
  have hord : orderAt T.ideal x
      = ((∑ j ∈ supportIndices T.boundary x, a j : ℕ) : ℕ∞) :=
    orderAt_eq_sum_supportIndices hGeom hT x U hxU a hmon
  have hJne : (supportIndices T.boundary x).Nonempty := by
    rcases Finset.eq_empty_or_nonempty (supportIndices T.boundary x) with he | hne'
    · exfalso
      rw [he, Finset.sum_empty] at hord
      rw [hord] at hmle
      have hm0 : T.mult ≤ 0 := by exact_mod_cast hmle
      omega
    · exact hne'
  have hxsupp : x ∈ (↑(interIdeal T.boundary (supportIndices T.boundary x)).support :
      Set ↥T.scheme) :=
    mem_support_interIdeal T.boundary (supportIndices T.boundary x) x
      fun j hj => (mem_supportIndices T.boundary x j).1 hj
  obtain ⟨C, hxC, hcomp⟩ :=
    exists_isComponentOf_mem
      (↑(interIdeal T.boundary (supportIndices T.boundary x)).support : Set ↥T.scheme) x hxsupp
  have hCmem : C ∈ components T.boundary (supportIndices T.boundary x) :=
    (mem_components_iff T.boundary (supportIndices T.boundary x) C).2 hcomp
  have hordC : orderAlong T.ideal C
      = ((∑ j ∈ supportIndices T.boundary x, a j : ℕ) : ℕ∞) :=
    orderAlong_eq_sum_of_monomial hGeom hT hCmem hxC U hxU a hmon
  have hordm : (T.mult : ℕ∞) ≤ orderAlong T.ideal C := by
    rw [hordC, ← hord]
    exact hmle
  have hcand : IsCandidate T.ideal T.mult T.boundary
      (supportIndices T.boundary x).card (supportIndices T.boundary x) C := by
    unfold IsCandidate
    refine ⟨?_, ?_, ?_⟩
    · rfl
    · assumption
    · assumption
  have hcontr : ¬ ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      IsCandidate T.ideal T.mult T.boundary r J C := (minLevel_eq_zero_iff _ _ _).1 h
  have hcard : 1 ≤ (supportIndices T.boundary x).card := by
    have hpos := Finset.card_pos.2 hJne
    omega
  exact hcontr ⟨(supportIndices T.boundary x).card, hcard,
    supportIndices T.boundary x, C, hcand⟩

theorem minLevel_eq_zero_of_coSupport_eq_empty {T : MarkedTriple.{u}} (hT : T.Valid)
    (h : coSupport T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    minLevel T.ideal T.mult T.boundary = 0 := by
  rw [minLevel_eq_zero_iff]
  rintro ⟨r, hr, J, C, hcand⟩
  have hC : C ∈ components T.boundary J := by
    unfold IsCandidate at hcand
    tauto
  have hord : (T.mult : ℕ∞) ≤ orderAlong T.ideal C := by
    unfold IsCandidate at hcand
    exact hcand.2.2
  have hsub : C ⊆ coSupport T.ideal T.mult :=
    subset_coSupport_of_le_orderAlong hT hC T.mult hord
  obtain ⟨x, hx⟩ := (irreducible_of_mem_components hC).1
  rw [h] at hsub
  exact (Set.mem_empty_iff_false x).mp (hsub hx)

def maxCandidatePairs {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : Set (Finset (Fin L.length) × Set ↥Y) :=
  {p : Finset (Fin L.length) × Set ↥Y |
    IsCandidate I m L (minLevel I m L) p.1 p.2 ∧ orderAlong I p.2 = maxOrder I m L}

theorem mem_maxCandidatePairs_iff {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (p : Finset (Fin L.length) × Set ↥Y) :
    p ∈ maxCandidatePairs I m L ↔
      IsCandidate I m L (minLevel I m L) p.1 p.2 ∧ orderAlong I p.2 = maxOrder I m L :=
  Iff.rfl

theorem finite_maxCandidatePairs (hGeom : MonomialGeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T) :
    (maxCandidatePairs T.ideal T.mult T.boundary).Finite := by
  refine (finite_candidatePairs hGeom hT).subset ?_
  rintro ⟨J, C⟩ ⟨hcand, -⟩
  exact ⟨minLevel T.ideal T.mult T.boundary, hcand⟩

theorem finite_optimalComponents (hGeom : MonomialGeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : MonomialStep.IsLocallyMonomialTriple T) :
    (optimalComponents T.ideal T.mult T.boundary).Finite :=
  (hGeom.components_finite T hT.valid (chosenIndices T.ideal T.mult T.boundary)).subset
    (optimalComponents_subset_components T.ideal T.mult T.boundary)

end Hironaka

end
