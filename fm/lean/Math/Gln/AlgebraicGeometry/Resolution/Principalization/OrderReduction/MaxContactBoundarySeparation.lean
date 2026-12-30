import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Saturation
import Gln.AlgebraicGeometry.Resolution.Blowup.StrictTransform
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdealSheaf
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.Derivations.SheafOrderDrop
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.MaximalContact.AdmissibleHypersurface
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.BlowupBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactCoverTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.TrackedHypersurface
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ComponentsAlongSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqLevels
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace MaxContactStepTwo

def TopSep (S : MarkedTriple.{u})
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary) (n : ℕ) : Prop :=
  ∀ (i : ℕ), i < n → ∀ hi : i < (s.boundary s.length).length,
    coSupport (s.ideal s.length) S.mult ∩
        ((((s.boundary s.length).get ⟨i, hi⟩).support : Set ↥(s.obj s.length))) = ∅

def StepTwoLoopInvariant (S : MarkedTriple.{u}) (H : S.scheme.IdealSheafData)
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary) (n : ℕ) : Prop :=
  TopSep S s n ∧ (∀ i < s.length, s.center i ≠ ⊤) ∧
    CoordinatesDef2 (s.proj 0 ≫ S.structMap) [MaxContactBody.trackedIdeal s H 0]

theorem StepTwoLoopInvariant.topSep {S : MarkedTriple.{u}} {H : S.scheme.IdealSheafData}
    {s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary} {n : ℕ}
    (h : StepTwoLoopInvariant S H s n) : TopSep S s n := h.1

theorem StepTwoLoopInvariant.center_ne_top {S : MarkedTriple.{u}} {H : S.scheme.IdealSheafData}
    {s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary} {n : ℕ}
    (h : StepTwoLoopInvariant S H s n) : ∀ i < s.length, s.center i ≠ ⊤ := h.2.1

theorem StepTwoLoopInvariant.orderReduction_lemma16 {S : MarkedTriple.{u}}
    {H : S.scheme.IdealSheafData}
    {s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary} {n : ℕ}
    (h : StepTwoLoopInvariant S H s n) :
    CoordinatesDef2 (s.proj 0 ≫ S.structMap) [MaxContactBody.trackedIdeal s H 0] := h.2.2

private theorem ne_top_of_support_nonempty {X : Scheme.{u}} {J : X.IdealSheafData}
    (h : ((J.support : Set ↥X)).Nonempty) : J ≠ ⊤ := by
  intro hc
  obtain ⟨x, hx⟩ := h
  rw [hc] at hx
  have h1 : (1 : ℕ∞) ≤ orderAt (⊤ : X.IdealSheafData) x :=
    (one_le_orderAt_iff_mem_support (⊤ : X.IdealSheafData) x).2 hx
  rw [orderAt_top] at h1
  exact absurd h1 (by simp)

private theorem comap_iso_ne_top {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData)
    (hJ : J ≠ ⊤) : J.comap e.hom ≠ ⊤ := by
  have hs : ((J.support : Set ↥Y)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hc
    exact hJ ((AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_eq_empty J).2 hc)
  obtain ⟨y, hy⟩ := hs
  have h2 : e.hom (e.inv y) = y := by simp
  have h3 : e.hom.base (e.inv.base y) ∈ J.support := by
    rw [show e.hom.base (e.inv.base y) = y from h2]
    exact hy
  have h4 : e.inv.base y ∈ (J.comap e.hom).support :=
    AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.2 h3
  exact ne_top_of_support_nonempty ⟨e.inv.base y, h4⟩

private theorem comap_eqToHom_ne_top {X Y : Scheme.{u}} (h : X = Y)
    (J : Y.IdealSheafData) (hJ : J ≠ ⊤) : J.comap (eqToHom h) ≠ ⊤ :=
  comap_iso_ne_top (eqToIso h) J hJ

private theorem comap_iso_inv_ne_top {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : X.IdealSheafData) (hJ : J ≠ ⊤) : J.comap e.inv ≠ ⊤ :=
  comap_iso_ne_top e.symm J hJ

private theorem inter_support_eq_empty_of_eq {X : Scheme.{u}} {I I' D D' : X.IdealSheafData}
    {m : ℕ} (hI : I = I') (hD : D = D')
    (h : coSupport I' m ∩ (D'.support : Set ↥X) = ∅) :
    coSupport I m ∩ (D.support : Set ↥X) = ∅ := by
  subst hI
  subst hD
  exact h

private theorem inter_support_comap_eq_empty {X Y : Scheme.{u}} (hinv : IsoInvariance.{u})
    (e : X ≅ Y) (I D : Y.IdealSheafData) (m : ℕ)
    (h : coSupport I m ∩ (D.support : Set ↥Y) = ∅) :
    coSupport (I.comap e.hom) m ∩ ((D.comap e.hom).support : Set ↥X) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx1, hx2⟩
  rw [hinv.coSupport_comap e I m] at hx1
  have hx2c : x ∈ (D.comap e.hom).support := hx2
  have hx2' : e.hom.base x ∈ D.support :=
    AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.1 hx2c
  have hmem : e.hom.base x ∈ coSupport I m ∩ (D.support : Set ↥Y) := ⟨hx1, hx2'⟩
  rw [h] at hmem
  exact hmem

private theorem inter_support_comap_eqToHom_eq_empty {X Y : Scheme.{u}} (hinv : IsoInvariance.{u})
    (h : X = Y) (I D : Y.IdealSheafData) (m : ℕ)
    (hsep : coSupport I m ∩ (D.support : Set ↥Y) = ∅) :
    coSupport (I.comap (eqToHom h)) m ∩ ((D.comap (eqToHom h)).support : Set ↥X) = ∅ :=
  inter_support_comap_eq_empty hinv (eqToIso h) I D m hsep

private theorem inter_support_eq_empty_of_comap {X Y : Scheme.{u}} (hinv : IsoInvariance.{u})
    (e : X ≅ Y) (I D : Y.IdealSheafData) (m : ℕ)
    (h : coSupport (I.comap e.hom) m ∩ ((D.comap e.hom).support : Set ↥X) = ∅) :
    coSupport I m ∩ (D.support : Set ↥Y) = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hy1, hy2⟩
  have h2 : e.hom (e.inv y) = y := by simp
  have k1 : e.inv.base y ∈ coSupport (I.comap e.hom) m := by
    rw [hinv.coSupport_comap e I m]
    show e.hom.base (e.inv.base y) ∈ coSupport I m
    rw [show e.hom.base (e.inv.base y) = y from h2]
    exact hy1
  have k2 : e.inv.base y ∈ ((D.comap e.hom).support : Set ↥X) := by
    have hy2' : e.hom.base (e.inv.base y) ∈ D.support := by
      rw [show e.hom.base (e.inv.base y) = y from h2]
      exact hy2
    exact AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.2 hy2'
  have hmem : e.inv.base y ∈
      coSupport (I.comap e.hom) m ∩ ((D.comap e.hom).support : Set ↥X) := ⟨k1, k2⟩
  rw [h] at hmem
  exact hmem

private theorem getElem_congr_of_list_eq {α : Type*} {L L' : List α} (h : L = L') (n : ℕ)
    (hn : n < L.length) (hn' : n < L'.length) : L[n]'hn = L'[n]'hn' := by
  subst h
  rfl

private theorem getElem_map_of_lt {α β : Type*} (f : α → β) :
    ∀ (L : List α) (n : ℕ) (hn : n < L.length) (hn' : n < (L.map f).length),
      (L.map f)[n]'hn' = f (L[n]'hn) := by
  intro L
  induction L with
  | nil =>
      intro n hn _
      exact absurd hn (Nat.not_lt_zero n)
  | cons a L ih =>
      intro n hn hn'
      cases n with
      | zero => rfl
      | succ r =>
          have h1 : r < L.length := by
            simp only [List.length_cons] at hn
            omega
          have h2 : r < (L.map f).length := by
            simp only [List.length_map, List.length_cons] at hn' ⊢
            omega
          exact ih r h1 h2

private theorem getElem_map_append_of_lt {α β : Type*} (f : α → β) :
    ∀ (L : List α) (R : List β) (n : ℕ) (hn : n < L.length)
      (hn' : n < (L.map f ++ R).length), (L.map f ++ R)[n]'hn' = f (L[n]'hn) := by
  intro L
  induction L with
  | nil =>
      intro R n hn _
      exact absurd hn (Nat.not_lt_zero n)
  | cons a L ih =>
      intro R n hn hn'
      cases n with
      | zero => rfl
      | succ r =>
          have h1 : r < L.length := by
            simp only [List.length_cons] at hn
            omega
          have h2 : r < (L.map f ++ R).length := by
            simp only [List.length_append, List.length_map, List.length_cons] at hn' ⊢
            omega
          exact ih R r h1 h2

private theorem boundary_getElem_eq_transport {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : MarkedBlowupData p I m E) (i : ℕ) (hi : i ≤ u.length) (n : ℕ) (hn : n < E.length)
    (hn' : n < (u.boundary i).length) :
    (u.boundary i)[n]'hn' = u.transport i (E[n]'hn) := by
  have h1 : u.boundary i = E.map (u.transport i) ++ u.bdry ([] : List X.IdealSheafData) i := by
    rw [← MarkedBlowupData.bdry_eq u i hi]
    exact BlowupData.bdry_eq_map_transport_append u.toBlowupData E i
  have h2 : n < (E.map (u.transport i) ++ u.bdry ([] : List X.IdealSheafData) i).length := by
    rw [← h1]
    exact hn'
  rw [getElem_congr_of_list_eq h1 n hn' h2]
  exact getElem_map_append_of_lt (u.transport i) E
    (u.bdry ([] : List X.IdealSheafData) i) n hn h2

private theorem coSupport_concat_succ_subset (hstar : StarFacts.{u}) {k : Type u} [Field k]
    {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupData p I m E)
    (t : MarkedBlowupData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IsoInvariance.{u}) (r : ℕ) (hr : r < (s.concat t hinv).length) :
    coSupport ((s.concat t hinv).ideal (r + 1)) m ⊆
      ⇑((s.concat t hinv).map r) ⁻¹' coSupport ((s.concat t hinv).ideal r) m := by
  have hlen := MarkedBlowupData.concat_length s t hinv
  have hrlen : r < (s.concatData t).length := by
    rw [MarkedBlowupData.concatData_length]
    omega
  have hb : IsBlowup ((s.concat t hinv).map r) ((s.concat t hinv).center r) :=
    (s.concat t hinv).isBlowup r hr
  have heq : exceptionalIdeal ((s.concat t hinv).map r) ((s.concat t hinv).center r) ^ m *
      (s.concat t hinv).ideal (r + 1)
        = ((s.concat t hinv).ideal r).comap ((s.concat t hinv).map r) :=
    MarkedBlowupData.concat_ideal_succ_aux s t hinv r hrlen
  have hsupp : (((s.concat t hinv).center r).support : Set ↥((s.concat t hinv).obj r)) ⊆
      coSupport ((s.concat t hinv).ideal r) m :=
    MarkedBlowupData.concat_center_order_aux s t hinv r hrlen
  exact hstar.coSupport_le_preimage ((s.concat t hinv).map r) ((s.concat t hinv).center r) hb
    ((s.concat t hinv).ideal r) ((s.concat t hinv).ideal (r + 1)) m heq hsupp

private theorem stepTwoLoopInvariant_concat (hstar : StarFacts.{u}) (hinv : IsoInvariance.{u})
    (S : MarkedTriple.{u}) (H : S.scheme.IdealSheafData) (hH : CoordinatesDef2 S.structMap [H])
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (t : MarkedBlowupData (s.proj s.length ≫ S.structMap) (s.ideal s.length) S.mult
      (s.boundary s.length))
    (j : ℕ) (hj : j < S.boundary.length) (hbj : j < (s.boundary s.length).length)
    (hfacts : StepTwoLoopInvariant S H s j)
    (hN : ∀ i, i ≤ t.length → AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (K : ∀ r : ℕ, (t.obj r).IdealSheafData)
    (h0 : K 0 = ((s.boundary s.length)[j]'hbj).comap t.isoZero.hom)
    (hstep : ∀ r, r < t.length →
      K (r + 1) = strictTransform (t.map r) (t.center r) (K r) ∨
        K (r + 1) = (K r).comap (t.map r))
    (hsepK : ∀ r, r = t.length →
      coSupport (t.ideal r) S.mult ∩ ((K r).support : Set ↥(t.obj r)) = ∅)
    (hcent : ∀ r, r < t.length → t.center r ≠ ⊤) :
    StepTwoLoopInvariant S H (s.concat t hinv) (j + 1) := by
  have hsub : ∀ r, r ≤ t.length →
      ((t.transport r ((s.boundary s.length)[j]'hbj)).support : Set ↥(t.obj r)) ⊆
        ((K r).support : Set ↥(t.obj r)) := by
    intro r hr
    exact BlowupData.support_transport_subset_support t.toBlowupData hN
      ((s.boundary s.length)[j]'hbj) K h0 hstep r hr
  have hsepT : ∀ r, r ≤ t.length →
      coSupport (t.ideal r) S.mult ∩ ((K r).support : Set ↥(t.obj r)) = ∅ →
      coSupport (t.ideal r) S.mult ∩
        ((t.transport r ((s.boundary s.length)[j]'hbj)).support : Set ↥(t.obj r)) = ∅ := by
    intro r hr hsep
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx1, hx2⟩
    have hmem : x ∈ coSupport (t.ideal r) S.mult ∩ ((K r).support : Set ↥(t.obj r)) :=
      ⟨hx1, hsub r hr hx2⟩
    rw [hsep] at hmem
    exact hmem
  have hulen : (s.concat t hinv).length = s.length + t.length :=
    MarkedBlowupData.concat_length s t hinv
  have hsle : s.length ≤ (s.concat t hinv).length := by omega
  have hdesc : ∀ r, r < (s.concat t hinv).length →
      coSupport ((s.concat t hinv).ideal (r + 1)) S.mult ⊆
        ⇑((s.concat t hinv).map r) ⁻¹' coSupport ((s.concat t hinv).ideal r) S.mult :=
    fun r hr => coSupport_concat_succ_subset hstar s t hinv r hr
  have hblenU : ∀ r, r ≤ (s.concat t hinv).length →
      ((s.concat t hinv).boundary r).length = S.boundary.length + r :=
    fun r hr => MarkedBlowupData.boundary_length (s.concat t hinv) r hr
  have hobj0 : (s.concatData t).obj s.length = s.obj s.length :=
    MarkedBlowupData.concatData_obj_le s t (le_refl s.length)
  have hid0 : (s.concat t hinv).ideal s.length = (s.ideal s.length).comap (eqToHom hobj0) := by
    rw [MarkedBlowupData.concat_ideal s t hinv s.length,
      MarkedBlowupData.concatIdeal_le s t (le_refl s.length)]
  have hbd0 : (s.concat t hinv).boundary s.length
      = (s.boundary s.length).map (fun D => D.comap (eqToHom hobj0)) := by
    rw [MarkedBlowupData.concat_boundary s t hinv s.length,
      MarkedBlowupData.concatBoundary_le s t (le_refl s.length)]
  have hstep0 : ∀ (i : ℕ) (hiS : i < (s.boundary s.length).length)
      (hiU : i < ((s.concat t hinv).boundary s.length).length),
      coSupport (s.ideal s.length) S.mult ∩
          (((s.boundary s.length)[i]'hiS).support : Set ↥(s.obj s.length)) = ∅ →
        coSupport ((s.concat t hinv).ideal s.length) S.mult ∩
          ((((s.concat t hinv).boundary s.length)[i]'hiU).support :
            Set ↥((s.concat t hinv).obj s.length)) = ∅ := by
    intro i hiS hiU hsep
    have himap : i < ((s.boundary s.length).map
        (fun D => D.comap (eqToHom hobj0))).length := by simpa using hiS
    have hbeli : ((s.concat t hinv).boundary s.length)[i]'hiU
        = ((s.boundary s.length)[i]'hiS).comap (eqToHom hobj0) :=
      (getElem_congr_of_list_eq hbd0 i hiU himap).trans
        (getElem_map_of_lt
          (fun D : (s.obj s.length).IdealSheafData => D.comap (eqToHom hobj0))
          (s.boundary s.length) i hiS himap)
    exact inter_support_eq_empty_of_eq hid0 hbeli
      (inter_support_comap_eqToHom_eq_empty hinv hobj0 (s.ideal s.length)
        ((s.boundary s.length)[i]'hiS) S.mult hsep)
  have hmid : ∀ (hjU : j < ((s.concat t hinv).boundary (s.length + t.length)).length),
      coSupport ((s.concat t hinv).ideal (s.length + t.length)) S.mult ∩
        ((((s.concat t hinv).boundary (s.length + t.length))[j]'hjU).support :
          Set ↥((s.concat t hinv).obj (s.length + t.length))) = ∅ := by
    intro hjU
    rcases Nat.eq_zero_or_pos t.length with hz | hpos
    · have hI0 : t.ideal 0 = (s.ideal s.length).comap t.isoZero.hom := t.ideal_zero
      have hjun : coSupport (s.ideal s.length) S.mult ∩
          (((s.boundary s.length)[j]'hbj).support : Set ↥(s.obj s.length)) = ∅ := by
        refine inter_support_eq_empty_of_comap hinv t.isoZero (s.ideal s.length)
          ((s.boundary s.length)[j]'hbj) S.mult ?_
        have h1 := hsepT 0 (Nat.zero_le _) (hsepK 0 hz.symm)
        rw [BlowupData.transport_zero] at h1
        exact inter_support_eq_empty_of_eq hI0.symm rfl h1
      have hjU0 : j < ((s.concat t hinv).boundary s.length).length := by
        have h := hblenU s.length hsle
        omega
      exact (s.concat t hinv).disjoint_coSupport_boundary hdesc hj hsle
        (hstep0 j hbj hjU0 hjun) (s.length + t.length) (Nat.le_add_right _ _)
        (le_of_eq hulen.symm)
    · have hobjT : (s.concatData t).obj (s.length + t.length) = t.obj t.length :=
        MarkedBlowupData.concatData_obj_top s t hpos
      have hidT : (s.concat t hinv).ideal (s.length + t.length)
          = (t.ideal t.length).comap (eqToHom hobjT) :=
        MarkedBlowupData.concat_ideal_top s t hinv hpos
      have hbdT : (s.concat t hinv).boundary (s.length + t.length)
          = (t.boundary t.length).map (fun D => D.comap (eqToHom hobjT)) :=
        MarkedBlowupData.concat_boundary_top s t hinv hpos
      have hjtt : j < (t.boundary t.length).length := by
        have h := MarkedBlowupData.boundary_length t t.length (le_refl t.length)
        omega
      have hjmapT : j < ((t.boundary t.length).map
          (fun D => D.comap (eqToHom hobjT))).length := by simpa using hjtt
      have hbelT : ((s.concat t hinv).boundary (s.length + t.length))[j]'hjU
          = ((t.boundary t.length)[j]'hjtt).comap (eqToHom hobjT) :=
        (getElem_congr_of_list_eq hbdT j hjU hjmapT).trans
          (getElem_map_of_lt
            (fun D : (t.obj t.length).IdealSheafData => D.comap (eqToHom hobjT))
            (t.boundary t.length) j hjtt hjmapT)
      have hbel : (t.boundary t.length)[j]'hjtt
          = t.transport t.length ((s.boundary s.length)[j]'hbj) :=
        boundary_getElem_eq_transport t t.length (le_refl t.length) j hbj hjtt
      refine inter_support_eq_empty_of_eq hidT hbelT ?_
      refine inter_support_comap_eqToHom_eq_empty hinv hobjT (t.ideal t.length)
        ((t.boundary t.length)[j]'hjtt) S.mult ?_
      exact inter_support_eq_empty_of_eq rfl hbel
        (hsepT t.length (le_refl t.length) (hsepK t.length rfl))
  have htop : ∀ (hjU : j < ((s.concat t hinv).boundary ((s.concat t hinv).length)).length),
      coSupport ((s.concat t hinv).ideal ((s.concat t hinv).length)) S.mult ∩
        ((((s.concat t hinv).boundary ((s.concat t hinv).length))[j]'hjU).support :
          Set ↥((s.concat t hinv).obj ((s.concat t hinv).length))) = ∅ := by
    intro hjU
    have hjmid : j < ((s.concat t hinv).boundary (s.length + t.length)).length := by
      have h := hblenU (s.length + t.length) (le_of_eq hulen.symm)
      omega
    exact (s.concat t hinv).disjoint_coSupport_boundary hdesc hj (le_of_eq hulen.symm)
      (hmid hjmid) ((s.concat t hinv).length) (le_of_eq hulen.symm) (le_refl _)
  refine ⟨?_, ?_, orderReduction_lemma15 S (s.concat t hinv) H hH⟩
  · intro i hi hii
    simp only [List.get_eq_getElem]
    rcases Nat.lt_or_ge i j with hij | hij
    · have hiE : i < S.boundary.length := lt_trans hij hj
      have hiU0 : i < ((s.concat t hinv).boundary s.length).length := by
        have h := hblenU s.length hsle
        omega
      have hiS : i < (s.boundary s.length).length := by
        have h := MarkedBlowupData.boundary_length s s.length (le_refl s.length)
        omega
      have hbase : coSupport (s.ideal s.length) S.mult ∩
          (((s.boundary s.length)[i]'hiS).support : Set ↥(s.obj s.length)) = ∅ := by
        have h := hfacts.1 i hij hiS
        simp only [List.get_eq_getElem] at h
        exact h
      exact (s.concat t hinv).disjoint_coSupport_boundary hdesc hiE hsle
        (hstep0 i hiS hiU0 hbase) ((s.concat t hinv).length) hsle (le_refl _)
    · have hije : i = j := by omega
      subst hije
      exact htop hii
  · intro r hr
    rw [MarkedBlowupData.concat_toBlowupData]
    rcases lt_trichotomy r s.length with h | h | h
    · rw [MarkedBlowupData.concatData_center_lt s t h]
      exact comap_eqToHom_ne_top _ _ (hfacts.2.1 r h)
    · subst h
      rw [MarkedBlowupData.concatData_center_junction s t]
      have hpos : 0 < t.length := by omega
      exact comap_eqToHom_ne_top _ _
        (comap_iso_inv_ne_top t.isoZero (t.center 0) (hcent 0 hpos))
    · rw [MarkedBlowupData.concatData_center_gt s t h]
      have hlt : r - s.length < t.length := by omega
      exact comap_eqToHom_ne_top _ _ (hcent (r - s.length) hlt)

theorem stepTwoLoopInvariant_callStep (hstar : StarFacts.{u}) (hinv : IsoInvariance.{u})
    (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → Principalization.{u})
    (B : Principalization.{u}) (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (T : MarkedTriple.{u}) (hPT : P T.dim) (S : MarkedTriple.{u}) (hV : S.Valid)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞)) (hdimS : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData) (hH : CoordinatesDef2 S.structMap [H])
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (j : ℕ) (hj : j < S.boundary.length) (hfacts : StepTwoLoopInvariant S H s j) :
    StepTwoLoopInvariant S H
      (MaxContactBody.callStep hinv T (MaxContactFunctor.lowerFamily A T) S s [] 0 j) (j + 1) := by
  classical
  have hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap) :=
    locallyOfFiniteType_proj_comp hstar S hV s s.length (le_refl s.length)
  have hm : 1 ≤ S.mult := hV.one_le_mult
  have hbj : j < (s.boundary s.length).length := by
    have h := MarkedBlowupData.boundary_length s s.length (le_refl s.length)
    omega
  have hsncAll : CoordinatesDef2 (s.proj s.length ≫ S.structMap) (s.boundary s.length) := by
    have h := (hstar.valid_level S hV s.toMarkedSeq s.length (le_refl s.length)).snc
    simp at h
    with_unfolding_all exact h
  have hsnc0 : CoordinatesDef2 (s.proj s.length ≫ S.structMap)
      (([] : List ((s.obj s.length)).IdealSheafData) ++ (s.boundary s.length).drop 0) := by
    simpa using hsncAll
  have hVc : (MaxContactStep.callTriple S s hft [] 0).Valid :=
    valid_callTriple hstar S hV s hft [] 0 hsnc0
  have hdimC : (MaxContactStep.callTriple S s hft [] 0).dim ≤ T.dim := by
    have h1 := hstar.schemeDim_level_le S hV s.toMarkedSeq s.length (le_refl s.length)
    have h2 : (MaxContactStep.callTriple S s hft [] 0).dim ≤ S.dim := by
      with_unfolding_all exact h1
    exact le_trans h2 hdimS
  have hPC : P (MaxContactStep.callTriple S s hft [] 0).dim := hmono _ _ hdimC hPT
  have hOC := CallStep.orderBounded_callTriple hstar S hV hm hO s hft [] 0 hVc
  have hDC := CallStep.dBalanced_callTriple hstar S hV hm hO s hft [] 0 hVc
  have hbdC : (MaxContactStep.callTriple S s hft [] 0).boundary = s.boundary s.length := by
    rw [MaxContactStep.callTriple_boundary]
    simp
  have hjC' : j < (MaxContactStep.callTriple S s hft [] 0).boundary.length := by
    rw [hbdC]
    exact hbj
  have hjC : j < (([] : List ((s.obj s.length)).IdealSheafData)
      ++ (s.boundary s.length).drop 0).length := by simpa using hbj
  have hsepC : ∀ D ∈ (s.boundary s.length).take 0,
      coSupport (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅ := by
    intro D hD
    simp at hD
  obtain ⟨hmk, hceq, hcos⟩ := CallStep.callStep_eq_concat hstar hinv T P A B j (hspec j)
    (MaxContactFunctor.lowerFamily A T) (fun _ _ _ => rfl) S hV hm hO s [] 0 hft hdimC hPC hVc
    hjC hsepC
  obtain ⟨Dv, bv, _, hC2, _, hC4, hC5, hC6, _⟩ :=
    (hspec j).shape (MaxContactStep.callTriple S s hft [] 0) hVc hPC hOC hDC hjC'
  have hget : ((MaxContactStep.callTriple S s hft [] 0).boundary.get ⟨j, hjC'⟩)
      = (s.boundary s.length)[j]'hbj := by
    simp only [List.get_eq_getElem]
    exact getElem_congr_of_list_eq hbdC j hjC' hbj
  rw [hceq]
  refine stepTwoLoopInvariant_concat hstar hinv S H hH s _ j hj hbj hfacts ?_ Dv ?_ ?_ ?_ ?_
  · intro i hi
    exact isLocallyNoetherian_callSeq_obj hstar S hV s hft [] 0 hVc
      (A j (MaxContactStep.callTriple S s hft [] 0)) i hi
  · rw [hC2, hget]
    with_unfolding_all rfl
  · intro r hr
    by_cases hb : bv = true ∧ r = 0
    · obtain ⟨hb1, hb2⟩ := hb
      subst hb2
      exact Or.inr (hC4 hb1).2.2
    · exact Or.inl (hC5 r hr hb)
  · intro r hrr
    have hrr' : r = (A j (MaxContactStep.callTriple S s hft [] 0)).length := hrr
    subst hrr'
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx1, hx2⟩
    have hc := hcos ((A j (MaxContactStep.callTriple S s hft [] 0)).length) (le_refl _)
    have hx1' : x ∈ coSupport
        ((BlowupData.ofSeq (A j (MaxContactStep.callTriple S s hft [] 0)).toBlowupSeq).ctrlIdeal
          (s.ideal s.length) S.mult ((A j (MaxContactStep.callTriple S s hft [] 0)).length))
        S.mult := hx1
    rw [hc] at hx1'
    have hmem : x ∈ coSupport
        (MarkedBlowupSeq.finalIdeal (A j (MaxContactStep.callTriple S s hft [] 0)))
        (MaxContactStep.callTriple S s hft [] 0).mult ∩
        (((Dv ((A j (MaxContactStep.callTriple S s hft [] 0)).length)).support) :
          Set ↥((A j (MaxContactStep.callTriple S s hft [] 0)).obj
            ((A j (MaxContactStep.callTriple S s hft [] 0)).length))) := ⟨hx1', hx2⟩
    rw [hC6] at hmem
    exact hmem
  · intro r hr htop
    exact ((hspec j).center_nonempty (MaxContactStep.callTriple S s hft [] 0) hVc hPC hOC hDC
      hjC' r hr).ne_empty
      ((AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_eq_empty _).1 htop)

abbrev stepTwoLoopSeq (T : MarkedTriple.{u}) (hv : T.Valid) (hinv : IsoInvariance.{u})
    (A : ℕ → Principalization.{u}) (j : ℕ) :
    MarkedBlowupData (MaxContactStep.coverTriple T hv).structMap
      (MaxContactStep.coverTriple T hv).ideal (MaxContactStep.coverTriple T hv).mult
      (MaxContactStep.coverTriple T hv).boundary :=
  MaxContactBody.stepTwoLoop hinv T (MaxContactFunctor.lowerFamily A T)
    (MaxContactStep.coverTriple T hv) j

abbrev stepTwoLoopFull (T : MarkedTriple.{u}) (hv : T.Valid) (hinv : IsoInvariance.{u})
    (A : ℕ → Principalization.{u}) :
    MarkedBlowupData (MaxContactStep.coverTriple T hv).structMap
      (MaxContactStep.coverTriple T hv).ideal (MaxContactStep.coverTriple T hv).mult
      (MaxContactStep.coverTriple T hv).boundary :=
  stepTwoLoopSeq T hv hinv A (MaxContactStep.coverTriple T hv).boundary.length

abbrev stepTwoCallTriple (T : MarkedTriple.{u}) (hv : T.Valid) (hinv : IsoInvariance.{u})
    (A : ℕ → Principalization.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((stepTwoLoopFull T hv hinv A).proj (stepTwoLoopFull T hv hinv A).length ≫
        (MaxContactStep.coverTriple T hv).structMap)) : MarkedTriple.{u} :=
  MaxContactStep.callTriple (MaxContactStep.coverTriple T hv) (stepTwoLoopFull T hv hinv A) hft
    [MaxContactBody.finalTracked (stepTwoLoopFull T hv hinv A) (MaxContactStep.coverContact T hv)]
    (MaxContactStep.coverTriple T hv).boundary.length

theorem stepTwoLoopInvariant_stepTwoLoopSeq (hstar : StarFacts.{u}) (hinv : IsoInvariance.{u})
    (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → Principalization.{u})
    (B : Principalization.{u}) (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (T : MarkedTriple.{u}) (h : MaxContactFunctor.Hyp P T)
    (j : ℕ) (hj : j ≤ (MaxContactStep.coverTriple T h.valid).boundary.length) :
    StepTwoLoopInvariant (MaxContactStep.coverTriple T h.valid)
      (MaxContactStep.coverContact T h.valid) (stepTwoLoopSeq T h.valid hinv A j) j := by
  revert hj
  induction j with
  | zero =>
      intro _
      have h0 : stepTwoLoopSeq T h.valid hinv A 0
          = emptyMarkedData (MaxContactStep.coverTriple T h.valid).structMap
              (MaxContactStep.coverTriple T h.valid).ideal
              (MaxContactStep.coverTriple T h.valid).mult
              (MaxContactStep.coverTriple T h.valid).boundary :=
        MaxContactStep.stepTwoLoop_zero hinv T (MaxContactFunctor.lowerFamily A T)
          (MaxContactStep.coverTriple T h.valid)
      refine And.intro ?_ (And.intro ?_ ?_)
      · intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · rw [h0]
        intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · exact orderReduction_lemma15 (MaxContactStep.coverTriple T h.valid)
          (stepTwoLoopSeq T h.valid hinv A 0) (MaxContactStep.coverContact T h.valid)
          (orderReduction_lemma11 hstar P T h)
  | succ n ih =>
      intro hj
      have hn : n < (MaxContactStep.coverTriple T h.valid).boundary.length := hj
      have hfacts := ih (Nat.le_of_succ_le hj)
      have hsucc : stepTwoLoopSeq T h.valid hinv A (n + 1)
          = MaxContactBody.callStep hinv T (MaxContactFunctor.lowerFamily A T)
              (MaxContactStep.coverTriple T h.valid) (stepTwoLoopSeq T h.valid hinv A n) [] 0 n :=
        MaxContactStep.stepTwoLoop_succ hinv T (MaxContactFunctor.lowerFamily A T)
          (MaxContactStep.coverTriple T h.valid) n
      rw [hsucc]
      exact stepTwoLoopInvariant_callStep hstar hinv P hmono A B hspec T h.dim_prop
        (MaxContactStep.coverTriple T h.valid) (valid_coverTriple hstar P T h)
        (orderAt_coverTriple_ideal_le hstar P T h) (hstar.coverTriple_dim_le T h.valid)
        (MaxContactStep.coverContact T h.valid) (orderReduction_lemma11 hstar P T h)
        (stepTwoLoopSeq T h.valid hinv A n) n hn hfacts

private theorem forall_mem_take_of_forall_lt {α : Type*} (Q : α → Prop) :
    ∀ (L : List α) (n : ℕ),
      (∀ i : ℕ, i < n → ∀ hi : i < L.length, Q (L.get ⟨i, hi⟩)) → ∀ a ∈ L.take n, Q a := by
  intro L
  induction L with
  | nil =>
      intro n _ a ha
      simp at ha
  | cons b L ih =>
      intro n hQ a ha
      cases n with
      | zero => simp at ha
      | succ m =>
          have ha' : a ∈ b :: L.take m := ha
          rcases List.mem_cons.mp ha' with rfl | ha''
          · exact hQ 0 (Nat.succ_pos m) (by simp)
          · exact ih m
              (fun i him hi => hQ (i + 1) (Nat.succ_lt_succ him) (Nat.succ_lt_succ hi)) a ha''

theorem stepTwo_eq_concat (hstar : StarFacts.{u}) (hinv : IsoInvariance.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → Principalization.{u})
    (B : Principalization.{u}) (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (T : MarkedTriple.{u}) (h : MaxContactFunctor.Hyp P T) :
    ∃ hft : AlgebraicGeometry.LocallyOfFiniteType
        ((stepTwoLoopFull T h.valid hinv A).proj (stepTwoLoopFull T h.valid hinv A).length ≫
          (MaxContactStep.coverTriple T h.valid).structMap),
      ∃ _hV : (stepTwoCallTriple T h.valid hinv A hft).Valid,
        P (stepTwoCallTriple T h.valid hinv A hft).dim ∧
        ∃ hmk : (BlowupData.ofSeq
            (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq).IsMarked
            ((stepTwoLoopFull T h.valid hinv A).proj (stepTwoLoopFull T h.valid hinv A).length ≫
              (MaxContactStep.coverTriple T h.valid).structMap)
            ((stepTwoLoopFull T h.valid hinv A).ideal (stepTwoLoopFull T h.valid hinv A).length)
            (MaxContactStep.coverTriple T h.valid).mult
            ((stepTwoLoopFull T h.valid hinv A).boundary
              (stepTwoLoopFull T h.valid hinv A).length),
          MaxContactStep.coverSeq T h.valid hinv (MaxContactFunctor.lowerFamily A T) =
              (stepTwoLoopFull T h.valid hinv A).concat
                (remarkedSeq (MaxContactStep.coverTriple T h.valid)
                  (stepTwoLoopFull T h.valid hinv A)
                  hft
                  [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
                    (MaxContactStep.coverContact T h.valid)]
                  (MaxContactStep.coverTriple T h.valid).boundary.length
                  (A 0 (stepTwoCallTriple T h.valid hinv A hft)) hmk) hinv ∧
            ∀ i ≤ (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq.length,
              coSupport
                  ((BlowupData.ofSeq
                      (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq).ctrlIdeal
                    ((stepTwoLoopFull T h.valid hinv A).ideal
                      (stepTwoLoopFull T h.valid hinv A).length)
                    (MaxContactStep.coverTriple T h.valid).mult i)
                  (MaxContactStep.coverTriple T h.valid).mult =
                coSupport ((A 0 (stepTwoCallTriple T h.valid hinv A hft)).ideal i)
                  (tuneExp (MaxContactStep.coverTriple T h.valid).mult) := by
  have hV : (MaxContactStep.coverTriple T h.valid).Valid := valid_coverTriple hstar P T h
  have hO : ∀ x : ↥(MaxContactStep.coverTriple T h.valid).scheme,
      orderAt (MaxContactStep.coverTriple T h.valid).ideal x ≤
        ((MaxContactStep.coverTriple T h.valid).mult : ℕ∞) :=
    orderAt_coverTriple_ideal_le hstar P T h
  have hft : AlgebraicGeometry.LocallyOfFiniteType
      ((stepTwoLoopFull T h.valid hinv A).proj (stepTwoLoopFull T h.valid hinv A).length ≫
        (MaxContactStep.coverTriple T h.valid).structMap) :=
    locallyOfFiniteType_proj_comp hstar (MaxContactStep.coverTriple T h.valid) hV
      (stepTwoLoopFull T h.valid hinv A) (stepTwoLoopFull T h.valid hinv A).length (le_refl _)
  have hadm := isAdmissibleHypersurface_coverContact hstar P T h
  have hzero := orderReduction_lemma15 (MaxContactStep.coverTriple T h.valid)
    (stepTwoLoopFull T h.valid hinv A) (MaxContactStep.coverContact T h.valid)
    (orderReduction_lemma11 hstar P T h)
  have hsnc := orderReduction_lemma14 hstar (MaxContactStep.coverTriple T h.valid)
    hV hO (MaxContactStep.coverContact T h.valid) hadm (stepTwoLoopFull T h.valid hinv A) hzero
    (stepTwoLoopFull T h.valid hinv A).length (le_refl _)
  have hsnc' : CoordinatesDef2
      ((stepTwoLoopFull T h.valid hinv A).proj (stepTwoLoopFull T h.valid hinv A).length ≫
        (MaxContactStep.coverTriple T h.valid).structMap)
      ([MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
          (MaxContactStep.coverContact T h.valid)] ++
        ((stepTwoLoopFull T h.valid hinv A).boundary
          (stepTwoLoopFull T h.valid hinv A).length).drop
            (MaxContactStep.coverTriple T h.valid).boundary.length) := by
    exact hsnc
  have hVc : (stepTwoCallTriple T h.valid hinv A hft).Valid :=
    valid_callTriple hstar (MaxContactStep.coverTriple T h.valid) hV
      (stepTwoLoopFull T h.valid hinv A) hft
      [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)]
      (MaxContactStep.coverTriple T h.valid).boundary.length hsnc'
  have hdim : (stepTwoCallTriple T h.valid hinv A hft).dim ≤ T.dim := by
    have h1 := hstar.schemeDim_level_le (MaxContactStep.coverTriple T h.valid) hV
      (stepTwoLoopFull T h.valid hinv A).toMarkedSeq (stepTwoLoopFull T h.valid hinv A).length
      (le_refl _)
    have h2 := hstar.coverTriple_dim_le T h.valid
    have h3 : (stepTwoCallTriple T h.valid hinv A hft).dim ≤
        (MaxContactStep.coverTriple T h.valid).dim := by
      with_unfolding_all exact h1
    exact le_trans h3 h2
  have hP : P (stepTwoCallTriple T h.valid hinv A hft).dim := hmono _ _ hdim h.dim_prop
  have hj : 0 < ([MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)] ++
      ((stepTwoLoopFull T h.valid hinv A).boundary
        (stepTwoLoopFull T h.valid hinv A).length).drop
          (MaxContactStep.coverTriple T h.valid).boundary.length).length := by
    rw [List.singleton_append, List.length_cons]
    omega
  have hfacts := stepTwoLoopInvariant_stepTwoLoopSeq hstar hinv P hmono A B hspec T h
    (MaxContactStep.coverTriple T h.valid).boundary.length (le_refl _)
  have htop : TopSep (MaxContactStep.coverTriple T h.valid) (stepTwoLoopFull T h.valid hinv A)
      (MaxContactStep.coverTriple T h.valid).boundary.length := And.left hfacts
  have hsep : ∀ D ∈ ((stepTwoLoopFull T h.valid hinv A).boundary
        (stepTwoLoopFull T h.valid hinv A).length).take
          (MaxContactStep.coverTriple T h.valid).boundary.length,
      coSupport ((stepTwoLoopFull T h.valid hinv A).ideal
            (stepTwoLoopFull T h.valid hinv A).length)
          (MaxContactStep.coverTriple T h.valid).mult ∩
        ((D.support : Set ↥((stepTwoLoopFull T h.valid hinv A).obj
          (stepTwoLoopFull T h.valid hinv A).length))) = ∅ :=
    forall_mem_take_of_forall_lt _ _ _ htop
  obtain ⟨hmk, heq, hcos⟩ := CallStep.callStep_eq_concat hstar hinv T P A B 0 (hspec 0)
    (MaxContactFunctor.lowerFamily A T) (fun _ _ _ => rfl)
    (MaxContactStep.coverTriple T h.valid) hV hV.one_le_mult hO
    (stepTwoLoopFull T h.valid hinv A)
    [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
      (MaxContactStep.coverContact T h.valid)]
    (MaxContactStep.coverTriple T h.valid).boundary.length hft hdim hP hVc hj hsep
  have hcover : MaxContactStep.coverSeq T h.valid hinv (MaxContactFunctor.lowerFamily A T) =
      MaxContactBody.callStep hinv T (MaxContactFunctor.lowerFamily A T)
        (MaxContactStep.coverTriple T h.valid) (stepTwoLoopFull T h.valid hinv A)
        [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
          (MaxContactStep.coverContact T h.valid)]
        (MaxContactStep.coverTriple T h.valid).boundary.length 0 :=
    MaxContactStep.stepTwo_eq_callStep hinv T (MaxContactFunctor.lowerFamily A T)
      (MaxContactStep.coverTriple T h.valid) (MaxContactStep.coverContact T h.valid)
  refine ⟨hft, hVc, hP, hmk, ?_, hcos⟩
  rw [hcover]
  exact heq

end MaxContactStepTwo

end Hironaka

end
