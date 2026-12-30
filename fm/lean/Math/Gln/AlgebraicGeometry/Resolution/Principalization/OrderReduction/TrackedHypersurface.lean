import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupChartRules
import Gln.AlgebraicGeometry.Resolution.Charts.SNCBlowup
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SmoothRegular
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.SmoothDerivBaseChange
import Gln.AlgebraicGeometry.Resolution.MaximalContact.AdmissibleHypersurface
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.MaximalContact.MaxContact
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.BlowupBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ComponentsAlongSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.IsoInvariant
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqLevels
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem isAdmissibleHypersurface_of_eq (k : Type u) [Field k] {P : Scheme.{u}}
    {p p' : P ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.LocallyOfFiniteType p']
    {A A' H H' : P.IdealSheafData} {μ : ℕ}
    (hp : p = p') (hA : A = A') (hH : H = H')
    (h : IsAdmissibleHypersurface k p A μ H) :
    IsAdmissibleHypersurface k p' A' μ H' := by
  subst hp
  subst hA
  subst hH
  exact h

private theorem locallyOfFiniteType_of_smooth {X Y : Scheme.{u}} {f : X ⟶ Y}
    (h : AlgebraicGeometry.Smooth f) : AlgebraicGeometry.LocallyOfFiniteType f := by
  have := h
  infer_instance

private theorem isAdmissibleHypersurface_congr (k : Type u) [instk : Field k] {P : Scheme.{u}}
    {p p' : P ⟶ Spec (CommRingCat.of k)}
    (i1 : AlgebraicGeometry.LocallyOfFiniteType p)
    (i2 : AlgebraicGeometry.LocallyOfFiniteType p')
    {A A' H H' : P.IdealSheafData} {μ : ℕ}
    (hp : p = p') (hA : A = A') (hH : H = H')
    (h : @IsAdmissibleHypersurface k instk P p i1 A μ H) :
    @IsAdmissibleHypersurface k instk P p' i2 A' μ H' := by
  subst hp
  subst hA
  subst hH
  exact h

private theorem isAdmissibleHypersurface_comap_iso (k : Type u) [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] (e : X ≅ Y)
    [AlgebraicGeometry.LocallyOfFiniteType (e.hom ≫ q)]
    (A : Y.IdealSheafData) (m : ℕ) (H : Y.IdealSheafData)
    (h : IsAdmissibleHypersurface k q A m H) :
    IsAdmissibleHypersurface k (e.hom ≫ q) (A.comap e.hom) m (H.comap e.hom) := by
  have : AlgebraicGeometry.Smooth e.hom := inferInstance
  have hmax : maxContactIdeal k (e.hom ≫ q) (A.comap e.hom) m
      = (maxContactIdeal k q A m).comap e.hom := by
    rw [maxContactIdeal_eq, maxContactIdeal_eq]
    exact derivIdealSheafIter_comap k q e.hom (m - 1) A
  rw [isAdmissibleHypersurface_iff] at h
  rw [isAdmissibleHypersurface_iff]
  intro x
  obtain ⟨U, hU, hxU, hcase⟩ := h (e.hom.base x)
  refine ⟨(TopologicalSpace.Opens.map e.hom.base).obj U, hU.preimage_of_isIso e.hom, hxU, ?_⟩
  rcases hcase with ⟨hdisj, htop⟩ | ⟨n, c, j, hHU, hmc⟩
  · left
    constructor
    · have hd : Disjoint (⇑e.hom.base ⁻¹' coSupport A m) (⇑e.hom.base ⁻¹' (U : Set ↥Y)) :=
        hdisj.preimage _
      rw [coSupport_comap_iso]
      exact hd
    · rw [restrictIdeal_comap, htop]
      simp
  · right
    refine ⟨n, EtaleChart.transport q e c, j, ?_, ?_⟩
    · rw [restrictIdeal_comap, hHU, EtaleChart.transport_coordIdeal]
    · rw [isMaxContactCoord_iff] at hmc
      rw [isMaxContactCoord_iff, EtaleChart.transport_coordIdeal, hmax, restrictIdeal_comap]
      exact Scheme.IdealSheafData.comap_mono _ hmc

theorem isAdmissibleHypersurface_trackedIdeal (hstar : StarFacts.{u})
    (S : MarkedTriple.{u}) (hv : S.Valid)
    (hord : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (H : S.scheme.IdealSheafData)
    (hH : @IsAdmissibleHypersurface S.base _ S.scheme S.structMap hv.locallyOfFiniteType
      S.ideal S.mult H)
    (u : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (t : ℕ) (ht : t ≤ u.length)
    [AlgebraicGeometry.LocallyOfFiniteType (u.proj t ≫ S.structMap)] :
    IsAdmissibleHypersurface S.base (u.proj t ≫ S.structMap) (u.ideal t) S.mult
      (MaxContactBody.trackedIdeal u H t) := by
  have hlft : ∀ i : ℕ, i ≤ u.length →
      AlgebraicGeometry.LocallyOfFiniteType (u.proj i ≫ S.structMap) := by
    intro i hi
    have hsm : AlgebraicGeometry.Smooth (u.toMarkedSeq.stageMap i) :=
      MarkedBlowupSeq.smooth_stageMap effectiveCartierNoComponent hv u.toMarkedSeq i
        (by rw [MarkedBlowupData.toMarkedSeq_length]; exact hi)
    rw [MarkedBlowupData.toMarkedSeq_stageMap] at hsm
    exact locallyOfFiniteType_of_smooth hsm
  have key : ∀ i : ℕ, i ≤ u.length →
      ∀ inst : AlgebraicGeometry.LocallyOfFiniteType (u.proj i ≫ S.structMap),
        @IsAdmissibleHypersurface S.base _ _ (u.proj i ≫ S.structMap) inst
          (u.ideal i) S.mult (MaxContactBody.trackedIdeal u H i) := by
    intro i
    induction i with
    | zero =>
        intro _ inst
        have hiso : AlgebraicGeometry.LocallyOfFiniteType (u.isoZero.hom ≫ S.structMap) := by
          rw [← u.proj_zero]
          exact inst
        refine isAdmissibleHypersurface_congr S.base hiso inst ?_ (u.ideal_zero).symm
          (MaxContactBody.trackedIdeal_zero u H).symm
          (@isAdmissibleHypersurface_comap_iso S.base _ _ _ S.structMap hv.smooth
            hv.locallyOfFiniteType u.isoZero hiso S.ideal S.mult H hH)
        rw [u.proj_zero]
    | succ j ih =>
        intro hj inst
        have hjl : j < u.length := hj
        have instj : AlgebraicGeometry.LocallyOfFiniteType (u.proj j ≫ S.structMap) :=
          hlft j (le_of_lt hjl)
        have instsj : AlgebraicGeometry.LocallyOfFiniteType (u.toMarkedSeq.stageMap j) := by
          rw [MarkedBlowupData.toMarkedSeq_stageMap]
          exact instj
        have instsj1 : AlgebraicGeometry.LocallyOfFiniteType
            (u.toMarkedSeq.stageMap (j + 1)) := by
          rw [MarkedBlowupData.toMarkedSeq_stageMap]
          exact inst
        have hlt : j < u.toMarkedSeq.toBlowupSeq.length := by
          rw [MarkedBlowupData.toMarkedSeq_length]
          exact hjl
        have hadm := isAdmissibleHypersurface_congr S.base instj instsj
          (MarkedBlowupData.toMarkedSeq_stageMap u j).symm
          (MarkedBlowupData.toMarkedSeq_ideal u j).symm
          (rfl : MaxContactBody.trackedIdeal u H j = MaxContactBody.trackedIdeal u H j)
          (ih (le_of_lt hjl) instj)
        have hstep := @StarFacts.strictTransform_admissible_level hstar S hv hord u.toMarkedSeq
          j hlt instsj instsj1 (MaxContactBody.trackedIdeal u H j) hadm
        have hHeq : strictTransform (u.toMarkedSeq.blowupMap j) (u.toMarkedSeq.center j)
            (MaxContactBody.trackedIdeal u H j) = MaxContactBody.trackedIdeal u H (j + 1) := by
          simp only [MarkedBlowupData.toMarkedSeq_blowupMap, MarkedBlowupData.toMarkedSeq_center,
            MaxContactBody.trackedIdeal_succ]
          rfl
        exact isAdmissibleHypersurface_congr S.base instsj1 inst
          (MarkedBlowupData.toMarkedSeq_stageMap u (j + 1))
          (MarkedBlowupData.toMarkedSeq_ideal u (j + 1)) hHeq hstep
  exact key t ht (hlft t ht)

private theorem radical_le_of_isReduced_subscheme {X : Scheme.{u}} (I : X.IdealSheafData)
    (hred : AlgebraicGeometry.IsReduced I.subscheme) : I.radical ≤ I := by
  have := hred
  have hker : Scheme.Hom.ker I.subschemeι = I := Scheme.IdealSheafData.ker_subschemeι I
  have hmem : I ≤ Scheme.IdealSheafData.ofIdeals
      (fun U : X.affineOpens =>
        RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.app I.subschemeι U.1))) :=
    le_of_eq hker.symm
  have hle := Scheme.IdealSheafData.le_ofIdeals_iff.mp hmem
  have hgoal : I.radical ≤ Scheme.IdealSheafData.ofIdeals
      (fun U : X.affineOpens =>
        RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.app I.subschemeι U.1))) := by
    refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
    intro U
    rw [Scheme.IdealSheafData.radical_ideal]
    intro x hx
    obtain ⟨n, hn⟩ := hx
    have hR := AlgebraicGeometry.IsReduced.component_reduced
      (X := I.subscheme) (I.subschemeι ⁻¹ᵁ U.1)
    refine RingHom.mem_ker.mpr (hR.eq_zero _ ⟨n, ?_⟩)
    rw [← map_pow]
    exact RingHom.mem_ker.mp (hle U hn)
  exact le_trans hgoal (le_of_eq hker)

theorem orderReduction_lemma14 (hstar : StarFacts.{u})
    (S : MarkedTriple.{u}) (hv : S.Valid)
    (hord : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (H : S.scheme.IdealSheafData)
    (hH : @IsAdmissibleHypersurface S.base _ S.scheme S.structMap hv.locallyOfFiniteType
      S.ideal S.mult H)
    (u : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (h0 : CoordinatesDef2 (u.proj 0 ≫ S.structMap) [MaxContactBody.trackedIdeal u H 0])
    (t : ℕ) (ht : t ≤ u.length) :
    CoordinatesDef2 (u.proj t ≫ S.structMap)
      (MaxContactBody.trackedIdeal u H t :: (u.boundary t).drop S.boundary.length) := by
  have hsmooth : ∀ i : ℕ, i ≤ u.length →
      AlgebraicGeometry.Smooth (u.proj i ≫ S.structMap) := by
    intro i hi
    have hsm : AlgebraicGeometry.Smooth (u.toMarkedSeq.stageMap i) :=
      MarkedBlowupSeq.smooth_stageMap effectiveCartierNoComponent hv u.toMarkedSeq i
        (by rw [MarkedBlowupData.toMarkedSeq_length]; exact hi)
    rw [MarkedBlowupData.toMarkedSeq_stageMap] at hsm
    exact hsm
  have hkey : ∀ i : ℕ, i < u.length →
      MaxContactBody.trackedIdeal u H i ≤ u.center i := by
    intro i hi
    have hsmi : AlgebraicGeometry.Smooth (u.proj i ≫ S.structMap) := hsmooth i (le_of_lt hi)
    have hlfti : AlgebraicGeometry.LocallyOfFiniteType (u.proj i ≫ S.structMap) :=
      locallyOfFiniteType_of_smooth hsmi
    have hcz : CharZero S.base := hv.charZero
    have hadm := isAdmissibleHypersurface_trackedIdeal hstar S hv hord H hH u i (le_of_lt hi)
    have hcos := hadm.coSupport_subset_support hv.one_le_mult
    have hsupp : (((u.center i).support : Set ↥(u.obj i))) ⊆
        (((MaxContactBody.trackedIdeal u H i).support : Set ↥(u.obj i))) :=
      Set.Subset.trans (u.center_order i hi) hcos
    have hsupp' : (u.center i).support ≤ (MaxContactBody.trackedIdeal u H i).support :=
      SetLike.coe_subset_coe.mp hsupp
    have h1 : MaxContactBody.trackedIdeal u H i ≤
        Scheme.IdealSheafData.vanishingIdeal (u.center i).support :=
      (Scheme.IdealSheafData.gc _ _).mp hsupp'
    rw [Scheme.IdealSheafData.vanishingIdeal_support] at h1
    have hsmZ : AlgebraicGeometry.Smooth
        ((u.center i).subschemeι ≫ (u.proj i ≫ S.structMap)) := u.center_smooth i hi
    have hred : AlgebraicGeometry.IsReduced (u.center i).subscheme :=
      isReduced_of_smooth ((u.center i).subschemeι ≫ (u.proj i ≫ S.structMap))
    exact le_trans h1 (radical_le_of_isReduced_subscheme (u.center i) hred)
  revert ht
  induction t with
  | zero =>
      intro _
      have hb : (u.boundary 0).drop S.boundary.length = [] := by
        rw [u.boundary_zero]
        simp
      rw [hb]
      exact h0
  | succ j ih =>
      intro hj
      have hjl : j < u.length := hj
      have hjle : j ≤ u.length := le_of_lt hjl
      have hsmj : AlgebraicGeometry.Smooth (u.proj j ≫ S.structMap) := hsmooth j hjle
      have hlj : AlgebraicGeometry.LocallyOfFiniteType (u.proj j ≫ S.structMap) :=
        locallyOfFiniteType_of_smooth hsmj
      have hnoeth : AlgebraicGeometry.IsNoetherian (u.obj (j + 1)) :=
        MarkedBlowupSeq.isNoetherian_obj effectiveCartierNoComponent hv u.toMarkedSeq (j + 1)
          (by rw [MarkedBlowupData.toMarkedSeq_length]; exact hj)
      have hnsp : TopologicalSpace.NoetherianSpace ↥(u.obj (j + 1)) := inferInstance
      have hsncj : CoordinatesDef2 (u.proj j ≫ S.structMap)
          (MaxContactBody.trackedIdeal u H j :: (u.boundary j).drop S.boundary.length) := ih hjle
      have hZN : CoordinatesDef1 (u.proj j ≫ S.structMap) (u.center j)
          ((u.boundary j).drop S.boundary.length) := by
        have hfull := u.markedOrderReductionField1 j hjl
        rw [← List.take_append_drop S.boundary.length (u.boundary j)] at hfull
        exact CoordinatesDef1.of_append hfull
      have hcons : CoordinatesDef1 (u.proj j ≫ S.structMap) (u.center j)
          (MaxContactBody.trackedIdeal u H j :: (u.boundary j).drop S.boundary.length) := by
        have hsm' : AlgebraicGeometry.Smooth (u.toMarkedSeq.stageMap j) := by
          rw [MarkedBlowupData.toMarkedSeq_stageMap]
          exact hsmj
        have hlt : j < u.toMarkedSeq.toBlowupSeq.length := by
          rw [MarkedBlowupData.toMarkedSeq_length]
          exact hjl
        have hsnc' : CoordinatesDef2 (u.toMarkedSeq.stageMap j)
            (MaxContactBody.trackedIdeal u H j :: (u.boundary j).drop S.boundary.length) := by
          rw [MarkedBlowupData.toMarkedSeq_stageMap]
          exact hsncj
        have hZN' : CoordinatesDef1 (u.toMarkedSeq.stageMap j) (u.toMarkedSeq.center j)
            ((u.boundary j).drop S.boundary.length) := by
          rw [MarkedBlowupData.toMarkedSeq_stageMap, MarkedBlowupData.toMarkedSeq_center]
          exact hZN
        have hHZ' : MaxContactBody.trackedIdeal u H j ≤ u.toMarkedSeq.center j := by
          rw [MarkedBlowupData.toMarkedSeq_center]
          exact hkey j hjl
        have hres := @StarFacts.orderReduction_lemma4 hstar S u.toMarkedSeq j hlt hsm'
          (MaxContactBody.trackedIdeal u H j) ((u.boundary j).drop S.boundary.length)
          hsnc' hZN' hHZ'
        rw [MarkedBlowupData.toMarkedSeq_stageMap, MarkedBlowupData.toMarkedSeq_center] at hres
        exact hres
      have hbd : (u.boundary (j + 1)).drop S.boundary.length =
          ((u.boundary j).drop S.boundary.length).map
              (strictTransform (u.map j) (u.center j)) ++
            [exceptionalIdeal (u.map j) (u.center j)] :=
        u.boundary_succ_drop hjl S.boundary.length
          (by rw [u.boundary_length j hjle]; omega)
      rw [hbd, MaxContactBody.trackedIdeal_succ, u.proj_succ j, Category.assoc]
      exact charts_lemma9 (u.proj j ≫ S.structMap) (u.map j)
        (u.center j) (MaxContactBody.trackedIdeal u H j)
        ((u.boundary j).drop S.boundary.length) (u.isBlowup j hjl) hsncj hcons

end Hironaka

end
