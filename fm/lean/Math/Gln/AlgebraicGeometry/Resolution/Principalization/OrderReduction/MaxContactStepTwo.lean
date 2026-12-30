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
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBoundarySeparation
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

private theorem coSupport_eq_support_maxContactIdeal (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) :
    coSupport A m = ((maxContactIdeal k p A m).support : Set ↥P) := by
  have hlt : m - 1 < m := by omega
  have hd := coSupport_derivIdealSheafIter k p A (r := m - 1) (m := m) hlt
  rw [show m - (m - 1) = 1 from by omega] at hd
  ext x
  rw [← hd]
  exact mem_coSupport_one_iff _ x

private theorem restrictIdeal_eq_comap {X : Scheme.{u}} (D : X.IdealSheafData) (V : X.Opens) :
    restrictIdeal D V = D.comap V.ι := rfl

private theorem mem_support_transport_of_mem_support_trackedIdeal {k : Type u} [Field k]
    {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupData p I m E) (H : X.IdealSheafData) (i : ℕ)
    (x : ↥(s.obj i))
    (hx : x ∈ ((MaxContactBody.trackedIdeal s H i).support : Set ↥(s.obj i))) :
    x ∈ ((s.toBlowupData.transport i H).support : Set ↥(s.obj i)) := by
  have he := trackedIdeal_eq_transport s H i
  rw [← he]
  exact hx

private theorem coSupport_subset_support_of_isAdmissibleHypersurface (k : Type u) [Field k]
    [CharZero k] {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (A H : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hH : IsAdmissibleHypersurface k p A μ H) :
    coSupport A μ ⊆ (H.support : Set ↥P) := by
  intro x hx
  obtain ⟨U, _, hxU, hcase⟩ := hH x
  rcases hcase with ⟨hdisj, _⟩ | ⟨_, _, _, hcoord, hmcc⟩
  · exact absurd hxU (Set.disjoint_left.1 hdisj hx)
  · have hmc : x ∈ ((maxContactIdeal k p A μ).support : Set ↥P) := by
      rw [← coSupport_eq_support_maxContactIdeal k p A μ hμ]
      exact hx
    have hbase : (U.ι).base (⟨x, hxU⟩ : ↥U) = x := rfl
    have h1 : (⟨x, hxU⟩ : ↥U) ∈ ((maxContactIdeal k p A μ).comap U.ι).support := by
      refine AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.2 ?_
      rw [hbase]
      exact hmc
    have hle : (H.comap U.ι) ≤ ((maxContactIdeal k p A μ).comap U.ι) := by
      rw [← restrictIdeal_eq_comap, ← restrictIdeal_eq_comap, hcoord]
      exact hmcc
    have h2 : (⟨x, hxU⟩ : ↥U) ∈ (H.comap U.ι).support :=
      Scheme.IdealSheafData.support_antitone hle h1
    have h3 := AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.1 h2
    rw [hbase] at h3
    exact h3

private theorem coSupport_comap_eq_empty {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : Y.IdealSheafData) (n : ℕ) (hJ : coSupport J n = ∅) :
    coSupport (J.comap e.hom) n = ∅ := by
  rw [coSupport_comap_of_iso e J n, hJ, Set.preimage_empty]

private theorem coSupport_eq_empty_of_comap {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : Y.IdealSheafData) (n : ℕ) (hJ : coSupport (J.comap e.hom) n = ∅) :
    coSupport J n = ∅ := by
  rw [coSupport_comap_of_iso e J n] at hJ
  have hsurj : ∀ y : ↥Y, ∃ x : ↥X, e.hom x = y := by
    intro y
    refine ⟨e.inv y, ?_⟩
    simp
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  obtain ⟨x, hx⟩ := hsurj y
  have hmem : x ∈ (⇑e.hom ⁻¹' coSupport J n) := by
    simp only [Set.mem_preimage, hx]
    exact hy
  rw [hJ] at hmem
  exact hmem

private theorem coSupport_concat_top_eq_empty {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupData p I m E)
    (t : MarkedBlowupData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IsoInvariance.{u}) (n : ℕ)
    (ht : ∀ i : ℕ, i = t.length → coSupport (t.ideal i) n = ∅)
    (hs : t.length = 0 → ∀ i : ℕ, i = s.length → coSupport (s.ideal i) n = ∅) :
    coSupport ((s.concat t hinv).ideal (s.concat t hinv).length) n = ∅ := by
  have key : ∀ i : ℕ, i = s.length + t.length →
      coSupport ((s.concat t hinv).ideal i) n = ∅ := by
    rintro i rfl
    rw [MarkedBlowupData.concat_ideal]
    rcases Nat.eq_zero_or_pos t.length with hz | hpos
    · have hle : s.length + t.length ≤ s.length := by omega
      have hobj : (s.concatData t).obj (s.length + t.length) = s.obj (s.length + t.length) :=
        MarkedBlowupData.concatData_obj_le s t hle
      rw [MarkedBlowupData.concatIdeal_le s t hle]
      exact coSupport_comap_eq_empty (eqToIso hobj) _ _ (hs hz _ (by omega))
    · have hgt : s.length < s.length + t.length := by omega
      have hobj : (s.concatData t).obj (s.length + t.length)
          = t.obj (s.length + t.length - s.length) :=
        MarkedBlowupData.concatData_obj_gt s t hgt
      rw [MarkedBlowupData.concatIdeal_gt s t hgt]
      exact coSupport_comap_eq_empty (eqToIso hobj) _ _ (ht _ (by omega))
  exact key _ (MarkedBlowupData.concat_length s t hinv)

private theorem coSupport_lowerCall_eq_empty (hstar : StarFacts.{u}) (P : ℕ → Prop)
    (A : ℕ → Principalization.{u}) (B : Principalization.{u})
    (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (S : MarkedTriple.{u}) (hSV : S.Valid) (hmS : 1 ≤ S.mult)
    (hSO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (hsm : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structMap))
    (Hc : (s.obj s.length).IdealSheafData)
    (hHc : @IsAdmissibleHypersurface S.base _ (s.obj s.length)
      (s.proj s.length ≫ S.structMap) hft (s.ideal s.length) S.mult Hc)
    (keep : ℕ)
    (hVc : (MaxContactStep.callTriple S s hft [Hc] keep).Valid)
    (hFiniteProjectiveDimension : P (MaxContactStep.callTriple S s hft [Hc] keep).dim)
    (hN : ∀ i ≤ (MarkedBlowupData.ofMarkedSeq
          (A 0 (MaxContactStep.callTriple S s hft [Hc] keep))).toBlowupData.length,
        AlgebraicGeometry.IsLocallyNoetherian
          ((MarkedBlowupData.ofMarkedSeq
            (A 0 (MaxContactStep.callTriple S s hft [Hc] keep))).toBlowupData.obj i)) :
    ∀ i : ℕ, i = (A 0 (MaxContactStep.callTriple S s hft [Hc] keep)).length →
      coSupport ((A 0 (MaxContactStep.callTriple S s hft [Hc] keep)).ideal i)
        (MaxContactStep.callTriple S s hft [Hc] keep).mult = ∅ := by
  rintro i rfl
  have := hft
  have := hsm
  have : CharZero S.base := hSV.charZero
  have hOB : (MaxContactStep.callTriple S s hft [Hc] keep).OrderBounded :=
    CallStep.orderBounded_callTriple hstar S hSV hmS hSO s hft [Hc] keep hVc
  have hDB : (MaxContactStep.callTriple S s hft [Hc] keep).DBalanced hVc.locallyOfFiniteType :=
    CallStep.dBalanced_callTriple hstar S hSV hmS hSO s hft [Hc] keep hVc
  have hj : 0 < (MaxContactStep.callTriple S s hft [Hc] keep).boundary.length := by
    rw [MaxContactStep.callTriple_boundary]
    simp
  obtain ⟨Dv, bv, _, hC2, _, hC4, hC5, hC6, _⟩ :=
    (hspec 0).shape (MaxContactStep.callTriple S s hft [Hc] keep) hVc hFiniteProjectiveDimension hOB hDB hj
  have htuned : @IsAdmissibleHypersurface S.base _ (s.obj s.length)
      (s.proj s.length ≫ S.structMap) hft (CallStep.tunedTop S s hft) (tuneExp S.mult) Hc :=
    isAdmissibleHypersurface_tuned hstar S.base (s.proj s.length ≫ S.structMap)
      (s.ideal s.length) S.mult hmS (CallStep.orderAt_ideal_top_le hstar S hSV hSO s) Hc hHc
  have hadm2 : @IsAdmissibleHypersurface (MaxContactStep.callTriple S s hft [Hc] keep).base _
      (MaxContactStep.callTriple S s hft [Hc] keep).scheme
      (MaxContactStep.callTriple S s hft [Hc] keep).structMap hVc.locallyOfFiniteType
      (MaxContactStep.callTriple S s hft [Hc] keep).ideal
      (MaxContactStep.callTriple S s hft [Hc] keep).mult Hc := by
    rw [MaxContactStep.callTriple_mult]
    exact @isAdmissibleHypersurface_of_eq S.base _ (s.obj s.length)
      (s.proj s.length ≫ S.structMap)
      (MaxContactStep.callTriple S s hft [Hc] keep).structMap hft hVc.locallyOfFiniteType
      (CallStep.tunedTop S s hft) (MaxContactStep.callTriple S s hft [Hc] keep).ideal Hc Hc
      (tuneExp S.mult)
      (MaxContactStep.callTriple_structMap S s hft [Hc] keep).symm
      (CallStep.ideal_callTriple S s hft [Hc] keep).symm rfl htuned
  have hordT : ∀ x : ↥(MaxContactStep.callTriple S s hft [Hc] keep).scheme,
      orderAt (MaxContactStep.callTriple S s hft [Hc] keep).ideal x
        ≤ (((MaxContactStep.callTriple S s hft [Hc] keep).mult : ℕ) : ℕ∞) :=
    (MarkedTriple.orderBounded_iff _).1 hOB
  have : CharZero (MaxContactStep.callTriple S s hft [Hc] keep).base := hVc.charZero
  have hftL := locallyOfFiniteType_proj_comp hstar (MaxContactStep.callTriple S s hft [Hc] keep)
    hVc (MarkedBlowupData.ofMarkedSeq (A 0 (MaxContactStep.callTriple S s hft [Hc] keep)))
    (MarkedBlowupData.ofMarkedSeq
      (A 0 (MaxContactStep.callTriple S s hft [Hc] keep))).length (le_refl _)
  have hsmL := smooth_proj_comp hstar (MaxContactStep.callTriple S s hft [Hc] keep)
    hVc (MarkedBlowupData.ofMarkedSeq (A 0 (MaxContactStep.callTriple S s hft [Hc] keep)))
    (MarkedBlowupData.ofMarkedSeq
      (A 0 (MaxContactStep.callTriple S s hft [Hc] keep))).length (le_refl _)
  have hadmL := isAdmissibleHypersurface_trackedIdeal hstar
    (MaxContactStep.callTriple S s hft [Hc] keep) hVc hordT Hc hadm2
    (MarkedBlowupData.ofMarkedSeq (A 0 (MaxContactStep.callTriple S s hft [Hc] keep)))
    (MarkedBlowupData.ofMarkedSeq
      (A 0 (MaxContactStep.callTriple S s hft [Hc] keep))).length (le_refl _)
  have hsub1 := @coSupport_subset_support_of_isAdmissibleHypersurface
    (MaxContactStep.callTriple S s hft [Hc] keep).base _ _ _
    ((MarkedBlowupData.ofMarkedSeq (A 0 (MaxContactStep.callTriple S s hft [Hc] keep))).proj
        (MarkedBlowupData.ofMarkedSeq
          (A 0 (MaxContactStep.callTriple S s hft [Hc] keep))).length ≫
      (MaxContactStep.callTriple S s hft [Hc] keep).structMap) hsmL hftL
    ((MarkedBlowupData.ofMarkedSeq (A 0 (MaxContactStep.callTriple S s hft [Hc] keep))).ideal
      (MarkedBlowupData.ofMarkedSeq
        (A 0 (MaxContactStep.callTriple S s hft [Hc] keep))).length)
    (MaxContactBody.trackedIdeal
      (MarkedBlowupData.ofMarkedSeq (A 0 (MaxContactStep.callTriple S s hft [Hc] keep))) Hc
      (MarkedBlowupData.ofMarkedSeq
        (A 0 (MaxContactStep.callTriple S s hft [Hc] keep))).length)
    (MaxContactStep.callTriple S s hft [Hc] keep).mult hVc.one_le_mult hadmL
  have h0 : Dv 0 = Hc.comap (MarkedBlowupData.ofMarkedSeq
      (A 0 (MaxContactStep.callTriple S s hft [Hc] keep))).toBlowupData.isoZero.hom := by
    rw [hC2]
    rfl
  have hstep : ∀ tt : ℕ, tt < (MarkedBlowupData.ofMarkedSeq
        (A 0 (MaxContactStep.callTriple S s hft [Hc] keep))).toBlowupData.length →
      Dv (tt + 1) = strictTransform
          ((MarkedBlowupData.ofMarkedSeq
            (A 0 (MaxContactStep.callTriple S s hft [Hc] keep))).toBlowupData.map tt)
          ((MarkedBlowupData.ofMarkedSeq
            (A 0 (MaxContactStep.callTriple S s hft [Hc] keep))).toBlowupData.center tt) (Dv tt) ∨
        Dv (tt + 1) = (Dv tt).comap
          ((MarkedBlowupData.ofMarkedSeq
            (A 0 (MaxContactStep.callTriple S s hft [Hc] keep))).toBlowupData.map tt) := by
    intro tt htt
    by_cases hb : bv = true ∧ tt = 0
    · obtain ⟨hb1, hb2⟩ := hb
      subst hb2
      exact Or.inr (hC4 hb1).2.2
    · exact Or.inl (hC5 tt htt hb)
  have hsub2raw := BlowupData.support_transport_subset_support
    (MarkedBlowupData.ofMarkedSeq
      (A 0 (MaxContactStep.callTriple S s hft [Hc] keep))).toBlowupData hN Hc Dv h0 hstep
    (MarkedBlowupData.ofMarkedSeq
      (A 0 (MaxContactStep.callTriple S s hft [Hc] keep))).length (le_refl _)
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hx2 := mem_support_transport_of_mem_support_trackedIdeal _ _ _ _ (hsub1 hx)
  have hmem : x ∈ coSupport (MarkedBlowupSeq.finalIdeal
        (A 0 (MaxContactStep.callTriple S s hft [Hc] keep)))
        (MaxContactStep.callTriple S s hft [Hc] keep).mult ∩
      (((Dv (A 0 (MaxContactStep.callTriple S s hft [Hc] keep)).length).support) :
        Set ↥((A 0 (MaxContactStep.callTriple S s hft [Hc] keep)).obj
          (A 0 (MaxContactStep.callTriple S s hft [Hc] keep)).length)) :=
    ⟨hx, hsub2raw hx2⟩
  rw [hC6] at hmem
  exact hmem

theorem coSupport_coverSeq_eq_empty (hstar : StarFacts.{u}) (hinv : IsoInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → Principalization.{u})
    (B : Principalization.{u}) (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (T : MarkedTriple.{u}) (h : MaxContactFunctor.Hyp P T) :
    coSupport
        ((MaxContactStep.coverSeq T h.valid hinv (MaxContactFunctor.lowerFamily A T)).ideal
          (MaxContactStep.coverSeq T h.valid hinv (MaxContactFunctor.lowerFamily A T)).length)
        (MaxContactStep.tuneMult T) = ∅ := by
  obtain ⟨hft, hVc, hFiniteProjectiveDimension, hmk, heq, hcs⟩ := stepTwo_eq_concat hstar hinv P hmono A B hspec T h
  have hScV : (MaxContactStep.coverTriple T h.valid).Valid := valid_coverTriple hstar P T h
  have hScO := orderAt_coverTriple_ideal_le hstar P T h
  have hsmS : AlgebraicGeometry.Smooth
      ((stepTwoLoopFull T h.valid hinv A).proj (stepTwoLoopFull T h.valid hinv A).length ≫
        (MaxContactStep.coverTriple T h.valid).structMap) :=
    smooth_proj_comp hstar (MaxContactStep.coverTriple T h.valid) hScV
      (stepTwoLoopFull T h.valid hinv A) (stepTwoLoopFull T h.valid hinv A).length (le_refl _)
  have hadm0 : @IsAdmissibleHypersurface (MaxContactStep.coverTriple T h.valid).base _
      ((stepTwoLoopFull T h.valid hinv A).obj (stepTwoLoopFull T h.valid hinv A).length)
      ((stepTwoLoopFull T h.valid hinv A).proj (stepTwoLoopFull T h.valid hinv A).length ≫
        (MaxContactStep.coverTriple T h.valid).structMap) hft
      ((stepTwoLoopFull T h.valid hinv A).ideal (stepTwoLoopFull T h.valid hinv A).length)
      (MaxContactStep.coverTriple T h.valid).mult
      (MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)) :=
    isAdmissibleHypersurface_trackedIdeal hstar (MaxContactStep.coverTriple T h.valid) hScV hScO
      (MaxContactStep.coverContact T h.valid) (isAdmissibleHypersurface_coverContact hstar P T h)
      (stepTwoLoopFull T h.valid hinv A) (stepTwoLoopFull T h.valid hinv A).length (le_refl _)
  have hNo : ∀ i ≤ (MarkedBlowupData.ofMarkedSeq
        (A 0 (stepTwoCallTriple T h.valid hinv A hft))).toBlowupData.length,
      AlgebraicGeometry.IsLocallyNoetherian
        ((MarkedBlowupData.ofMarkedSeq
          (A 0 (stepTwoCallTriple T h.valid hinv A hft))).toBlowupData.obj i) := by
    intro i hi
    exact isLocallyNoetherian_callSeq_obj hstar (MaxContactStep.coverTriple T h.valid) hScV
      (stepTwoLoopFull T h.valid hinv A) hft
      [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)]
      (MaxContactStep.coverTriple T h.valid).boundary.length hVc
      (A 0 (stepTwoCallTriple T h.valid hinv A hft)) i hi
  have hlow := coSupport_lowerCall_eq_empty hstar P A B hspec
    (MaxContactStep.coverTriple T h.valid) hScV hScV.one_le_mult hScO
    (stepTwoLoopFull T h.valid hinv A) hft hsmS
    (MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
      (MaxContactStep.coverContact T h.valid)) hadm0
    (MaxContactStep.coverTriple T h.valid).boundary.length hVc hFiniteProjectiveDimension hNo
  rw [heq, ← MaxContactStep.coverTriple_mult T h.valid]
  refine coSupport_concat_top_eq_empty (stepTwoLoopFull T h.valid hinv A)
    (remarkedSeq (MaxContactStep.coverTriple T h.valid) (stepTwoLoopFull T h.valid hinv A) hft
      [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)]
      (MaxContactStep.coverTriple T h.valid).boundary.length
      (A 0 (stepTwoCallTriple T h.valid hinv A hft)) hmk) hinv
    (MaxContactStep.coverTriple T h.valid).mult ?_ ?_
  · rintro i rfl
    refine Eq.trans (hcs (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq.length
      (le_refl _)) ?_
    rw [← MaxContactStep.callTriple_mult (MaxContactStep.coverTriple T h.valid)
      (stepTwoLoopFull T h.valid hinv A) hft
      [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)]
      (MaxContactStep.coverTriple T h.valid).boundary.length]
    exact hlow _ rfl
  · intro hz i hi
    subst hi
    refine coSupport_eq_empty_of_comap
      (BlowupData.ofSeq (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq).isoZero
      _ _ ?_
    refine Eq.trans (hcs 0 (Nat.zero_le _)) ?_
    rw [← MaxContactStep.callTriple_mult (MaxContactStep.coverTriple T h.valid)
      (stepTwoLoopFull T h.valid hinv A) hft
      [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)]
      (MaxContactStep.coverTriple T h.valid).boundary.length]
    exact hlow 0 hz.symm

private theorem comap_ne_top_of_surjective_base {X Y : Scheme.{u}} (f : Y ⟶ X)
    (hf : ∀ x : ↥X, ∃ y : ↥Y, f.base y = x) (J : X.IdealSheafData) (hJ : J ≠ ⊤) :
    J.comap f ≠ ⊤ := by
  intro htop
  refine hJ ((Scheme.IdealSheafData.eq_top_iff_support_eq_empty J).2 ?_)
  have h0 : ((J.comap f).support : Set ↥Y) = ∅ :=
    (Scheme.IdealSheafData.eq_top_iff_support_eq_empty (J.comap f)).1 htop
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨y, hy⟩ := hf x
  have h1 : (1 : ℕ∞) ≤ orderAt J (f.base y) := by
    rw [hy]
    exact (one_le_orderAt_iff_mem_support J x).2 hx
  have h2 : y ∈ ((J.comap f).support : Set ↥Y) :=
    (one_le_orderAt_iff_mem_support (J.comap f) y).1
      (le_trans h1 (orderAt_le_orderAt_comap f J y))
  rw [h0] at h2
  exact (Set.mem_empty_iff_false y).1 h2

private theorem exists_base_eqToHom_eq {X Y : Scheme.{u}} (h : X = Y) (x : ↥Y) :
    ∃ y : ↥X, (CategoryTheory.eqToHom h).base y = x := by
  subst h
  refine ⟨x, ?_⟩
  simp

private theorem exists_base_iso_inv_eq {X Y : Scheme.{u}} (e : X ≅ Y) (x : ↥X) :
    ∃ y : ↥Y, e.inv.base y = x := by
  refine ⟨e.hom.base x, ?_⟩
  exact congrArg (fun f : X ⟶ X => f.base x) e.hom_inv_id

private theorem length_pos_of_eq_cons {α : Type*} {L : List α} {a : α} {M : List α}
    (h : L = a :: M) : 0 < L.length := by
  subst h
  exact Nat.succ_pos _

private theorem center_concat_ne_top {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupData p I m E)
    (t : MarkedBlowupData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IsoInvariance.{u})
    (hs : ∀ i < s.length, s.center i ≠ ⊤)
    (ht : ∀ i < t.length, t.center i ≠ ⊤) :
    ∀ i < (s.concat t hinv).length, (s.concat t hinv).center i ≠ ⊤ := by
  intro i hi
  rw [MarkedBlowupData.concat_length] at hi
  rw [MarkedBlowupData.concat_toBlowupData]
  rcases lt_trichotomy i s.length with hlt | hmid | hgt
  · rw [MarkedBlowupData.concatData_center_lt s t hlt]
    exact comap_ne_top_of_surjective_base _ (exists_base_eqToHom_eq _) _ (hs i hlt)
  · subst hmid
    rw [MarkedBlowupData.concatData_center_junction s t]
    refine comap_ne_top_of_surjective_base _ (exists_base_eqToHom_eq _) _ ?_
    refine comap_ne_top_of_surjective_base _ (exists_base_iso_inv_eq _) _ ?_
    exact ht 0 (by omega)
  · rw [MarkedBlowupData.concatData_center_gt s t hgt]
    exact comap_ne_top_of_surjective_base _ (exists_base_eqToHom_eq _) _ (ht _ (by omega))

theorem center_coverSeq_ne_top (hstar : StarFacts.{u}) (hinv : IsoInvariance.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → Principalization.{u})
    (B : Principalization.{u}) (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (T : MarkedTriple.{u}) (h : MaxContactFunctor.Hyp P T) :
    ∀ i < (MaxContactStep.coverSeq T h.valid hinv (MaxContactFunctor.lowerFamily A T)).length,
      (MaxContactStep.coverSeq T h.valid hinv (MaxContactFunctor.lowerFamily A T)).center i
        ≠ ⊤ := by
  obtain ⟨hft, hVc, hP, hmk, heq, _⟩ :=
    stepTwo_eq_concat hstar hinv P hmono A B hspec T h
  have hV : (MaxContactStep.coverTriple T h.valid).Valid := valid_coverTriple hstar P T h
  have hO := orderAt_coverTriple_ideal_le hstar P T h
  have hOB : (stepTwoCallTriple T h.valid hinv A hft).OrderBounded :=
    CallStep.orderBounded_callTriple hstar (MaxContactStep.coverTriple T h.valid) hV
      hV.one_le_mult hO (stepTwoLoopFull T h.valid hinv A) hft
      [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)]
      (MaxContactStep.coverTriple T h.valid).boundary.length hVc
  have hDB : (stepTwoCallTriple T h.valid hinv A hft).DBalanced hVc.locallyOfFiniteType :=
    CallStep.dBalanced_callTriple hstar (MaxContactStep.coverTriple T h.valid) hV
      hV.one_le_mult hO (stepTwoLoopFull T h.valid hinv A) hft
      [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)]
      (MaxContactStep.coverTriple T h.valid).boundary.length hVc
  have hb : (stepTwoCallTriple T h.valid hinv A hft).boundary =
      MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
          (MaxContactStep.coverContact T h.valid) ::
        ((stepTwoLoopFull T h.valid hinv A).boundary
          (stepTwoLoopFull T h.valid hinv A).length).drop
            (MaxContactStep.coverTriple T h.valid).boundary.length :=
    MaxContactStep.callTriple_boundary (MaxContactStep.coverTriple T h.valid)
      (stepTwoLoopFull T h.valid hinv A) hft
      [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)]
      (MaxContactStep.coverTriple T h.valid).boundary.length
  have hbd : 0 < (stepTwoCallTriple T h.valid hinv A hft).boundary.length :=
    length_pos_of_eq_cons hb
  have hcn := (hspec 0).center_nonempty (stepTwoCallTriple T h.valid hinv A hft) hVc hP hOB hDB hbd
  have hfacts := stepTwoLoopInvariant_stepTwoLoopSeq hstar hinv P hmono A B hspec T h
    (MaxContactStep.coverTriple T h.valid).boundary.length (le_refl _)
  rw [heq]
  refine center_concat_ne_top _ _ _ (And.left (And.right hfacts)) ?_
  intro i hi htop
  have hi' : i < (A 0 (stepTwoCallTriple T h.valid hinv A hft)).length := hi
  exact (hcn i hi').ne_empty
    ((Scheme.IdealSheafData.eq_top_iff_support_eq_empty _).1 htop)

end MaxContactStepTwo

end Hironaka

end
