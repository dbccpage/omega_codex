import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Charts.CoordChart
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.Derivations.SmoothDerivBaseChange
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.MaximalContact.AdmissibleHypersurface
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.MaximalContact.MaxContact
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.ConcatCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.ConcatTailEquiv
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallStrictPullback
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CompareSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CorrectnessGeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CoverContactCharts
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.DivisorRedIndependence
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBoundarySeparation
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactCoverTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStepTwo
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StrictPullbackDatum
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.TrackedHypersurface
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ComponentsAlongSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqLevels
import Gln.AlgebraicGeometry.Resolution.Resolution.SeqEquiv
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem maxContactIdeal_comap (k : Type u) [Field k] {P Y : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ) :
    maxContactIdeal k (g ≫ p) (A.comap g) μ = (maxContactIdeal k p A μ).comap g := by
  unfold maxContactIdeal
  exact derivIdealSheafIter_comap k p g (μ - 1) A

private theorem restrictIdeal_comap_of_le {P Y : Scheme.{u}} (g : Y ⟶ P) (J : P.IdealSheafData)
    (U : P.Opens) (V : Y.Opens) (hVU : V ≤ (TopologicalSpace.Opens.map g.base).obj U) :
    restrictIdeal (J.comap g) V =
      (restrictIdeal J U).comap (Y.homOfLE hVU ≫ morphismRestrict g U) := by
  have key : V.ι ≫ g = (Y.homOfLE hVU ≫ morphismRestrict g U) ≫ U.ι := by
    rw [Category.assoc, AlgebraicGeometry.morphismRestrict_ι, ← Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  unfold Hironaka.restrictIdeal
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, key]

private theorem coordIdeal_comapEtale_restrict {k : Type u} [Field k] {P Y : Scheme.{u}}
    {p : P ⟶ Spec (CommRingCat.of k)} (g : Y ⟶ P) [AlgebraicGeometry.Etale g]
    {U : P.Opens} {V : Y.Opens} (hVU : V ≤ (TopologicalSpace.Opens.map g.base).obj U) {n : ℕ}
    (c : EtaleChart p U n) (j : Fin n) :
    ((EtaleChart.comapEtale g c).restrict hVU).coordIdeal {j} =
      (c.coordIdeal {j}).comap (Y.homOfLE hVU ≫ morphismRestrict g U) := by
  unfold Hironaka.EtaleChart.coordIdeal
  simp [EtaleChart.restrict_map, EtaleChart.comapEtale_map]

theorem IsAdmissibleHypersurface.comap_of_etale (k : Type u) [Field k] [CharZero k]
    {P Y : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (g : Y ⟶ P) [AlgebraicGeometry.Etale g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A H : P.IdealSheafData) (μ : ℕ)
    (h : IsAdmissibleHypersurface k p A μ H) :
    IsAdmissibleHypersurface k (g ≫ p) (A.comap g) μ (H.comap g) := by
  rw [isAdmissibleHypersurface_iff] at h ⊢
  intro y
  obtain ⟨U, hUaff, hyU, hcase⟩ := h (g.base y)
  have hyU2 : y ∈ (TopologicalSpace.Opens.map g.base).obj U := hyU
  obtain ⟨V, hVaff, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset hyU2
  refine ⟨V, hVaff, hyV, ?_⟩
  rcases hcase with ⟨hdisj, htop⟩ | ⟨n, c, j, hcoord, hmc⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [coSupport_comap k p g A μ, Set.disjoint_left]
      intro a ha haV
      have ha' : g.base a ∈ coSupport A μ := ha
      exact Set.disjoint_left.mp hdisj ha' (hVU haV)
    · rw [restrictIdeal_comap_of_le g H U V hVU, htop, Scheme.IdealSheafData.comap_top]
  · refine Or.inr ⟨n, (EtaleChart.comapEtale g c).restrict hVU, j, ?_, ?_⟩
    · rw [restrictIdeal_comap_of_le g H U V hVU, hcoord, coordIdeal_comapEtale_restrict g hVU c j]
    · refine (isMaxContactCoord_iff _ _ _ _ _ j).mpr ?_
      rw [maxContactIdeal_comap k p g A μ,
        restrictIdeal_comap_of_le g (maxContactIdeal k p A μ) U V hVU,
        coordIdeal_comapEtale_restrict g hVU c j]
      exact Scheme.IdealSheafData.comap_mono _ ((isMaxContactCoord_iff _ _ _ _ c j).mp hmc)

namespace StepTwoBaseChange₂

def TunedMaxContactInvariant : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ → MaxOrderEq A μ →
      IsMaxContactInvariant k p (tuned k p A μ) (tuneExp μ)

def SmoothAdmissiblePullback : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (Y : Scheme.{u}) (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ →
      ∀ H : P.IdealSheafData, IsAdmissibleHypersurface k p A μ H →
        IsAdmissibleHypersurface k (g ≫ p) (A.comap g) μ (H.comap g)

theorem isLocallyNoetherian_obj (_hstar : StarFacts.{u}) (S : MarkedTriple.{u}) (hV : S.Valid)
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary) :
    ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i) := by
  intro i hi
  have hnoeth : AlgebraicGeometry.IsNoetherian (s.toMarkedSeq.obj i) :=
    MarkedBlowupSeq.isNoetherian_obj effectiveCartierNoComponent hV s.toMarkedSeq i
      (s.le_toBlowupSeq_length hi)
  show AlgebraicGeometry.IsLocallyNoetherian (s.toMarkedSeq.obj i)
  infer_instance

theorem valid_callTriple_nil (hstar : StarFacts.{u}) (S : MarkedTriple.{u}) (hV : S.Valid)
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap)) :
    (MaxContactStep.callTriple S s hft ([] : List (s.obj s.length).IdealSheafData) 0).Valid := by
  refine MaxContactStepTwo.valid_callTriple hstar S hV s hft [] 0 ?_
  have hlev : (S.level s.toMarkedSeq s.length).Valid :=
    MarkedTriple.Valid.level effectiveCartierNoComponent hV s.toMarkedSeq s.length
      (s.le_toBlowupSeq_length (le_refl s.length))
  have h := hlev.snc
  rw [MarkedTriple.level_structMap, MarkedTriple.level_boundary,
    MarkedBlowupSeq.stageMap_eq, MarkedBlowupData.toMarkedSeq_structMap] at h
  exact h

theorem sep_take_zero (S : MarkedTriple.{u})
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary) :
    ∀ D ∈ (s.boundary s.length).take 0,
      coSupport (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅ := by
  intro D hD
  simp at hD

private theorem exists_index_of_mem_take {α : Type*} :
    ∀ (L : List α) (n : ℕ) (D : α), D ∈ L.take n →
      ∃ i, ∃ hi : i < L.length, i < n ∧ L.get ⟨i, hi⟩ = D := by
  intro L
  induction L with
  | nil =>
    intro n D hD
    simp at hD
  | cons a t ih =>
    intro n D hD
    cases n with
    | zero => simp at hD
    | succ m =>
      have hD' : D ∈ a :: t.take m := hD
      rcases List.mem_cons.mp hD' with rfl | hD''
      · exact ⟨0, by simp, Nat.succ_pos m, rfl⟩
      · obtain ⟨i, hi, hin, hget⟩ := ih m D hD''
        exact ⟨i + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hin, hget⟩

theorem sep_take_of_topSep (S : MarkedTriple.{u})
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary) (n : ℕ)
    (h : MaxContactStepTwo.TopSep S s n) :
    ∀ D ∈ (s.boundary s.length).take n,
      coSupport (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅ := by
  intro D hD
  obtain ⟨i, hi, hin, hget⟩ := exists_index_of_mem_take (s.boundary s.length) n D hD
  have key := h i hin hi
  rw [hget] at key
  exact key

theorem lt_length_callBoundary (S : MarkedTriple.{u})
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary) (j : ℕ)
    (hj : j < S.boundary.length) :
    j < (([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0).length := by
  have h1 : s.bdry S.boundary s.length = s.boundary s.length :=
    MarkedBlowupData.bdry_eq s s.length le_rfl
  have h2 : s.bdry S.boundary s.length
      = S.boundary.map (s.toBlowupData.transport s.length) ++
        s.bdry ([] : List S.scheme.IdealSheafData) s.length :=
    BlowupData.bdry_eq_map_transport_append s.toBlowupData S.boundary s.length
  have h5 : S.boundary.length ≤ (s.boundary s.length).length := by
    rw [← h1, h2]
    simp only [List.length_append, List.length_map]
    omega
  simp only [List.nil_append, List.drop_zero]
  omega

theorem orderAt_pbTriple_le (S : MarkedTriple.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    [AlgebraicGeometry.Smooth q] (hV : S.Valid)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞)) :
    ∀ x : ↥(CallStep.pbTriple S q).scheme,
      orderAt (CallStep.pbTriple S q).ideal x ≤ (((CallStep.pbTriple S q).mult : ℕ) : ℕ∞) := by
  have : CharZero S.base := hV.charZero
  have : AlgebraicGeometry.Smooth S.structMap := hV.smooth
  intro x
  have h : orderAt (S.ideal.comap q) x = orderAt S.ideal (q x) :=
    orderAt_comap S.base S.structMap q S.ideal x
  exact le_trans (le_of_eq h) (hO (q x))

abbrev stepTwoLoopSeq (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (A : ℕ → Principalization.{u}) (S : MarkedTriple.{u}) (n : ℕ) :
    MarkedBlowupData S.structMap S.ideal S.mult S.boundary :=
  MaxContactBody.stepTwoLoop hinv T (fun S' _ i => A i S') S n

theorem stepTwoLoopInvariant_stepTwoLoopSeq (hstar : StarFacts.{u}) (hinv : IsoInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → Principalization.{u})
    (B : Principalization.{u}) (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (T : MarkedTriple.{u}) (hPT : P T.dim) (S : MarkedTriple.{u}) (hV : S.Valid)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞)) (hdimS : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData) (hH : CoordinatesDef2 S.structMap [H])
    (j : ℕ) (hj : j ≤ S.boundary.length) :
    MaxContactStepTwo.StepTwoLoopInvariant S H (stepTwoLoopSeq hinv T A S j) j := by
  revert hj
  induction j with
  | zero =>
      intro _
      show MaxContactStepTwo.StepTwoLoopInvariant S H (stepTwoLoopSeq hinv T A S 0) 0
      have h0 : stepTwoLoopSeq hinv T A S 0
          = emptyMarkedData S.structMap S.ideal S.mult S.boundary :=
        MaxContactStep.stepTwoLoop_zero hinv T (fun S' _ i => A i S') S
      have h1 : (stepTwoLoopSeq hinv T A S 0).toBlowupData = BlowupData.empty S.scheme :=
        Eq.trans
          (congrArg
            (fun s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary => s.toBlowupData) h0)
          (emptyMarkedData_toBlowupData_empty S.structMap S.ideal S.mult S.boundary)
      have hlen : (stepTwoLoopSeq hinv T A S 0).length = 0 :=
        Eq.trans (congrArg (fun d : BlowupData S.scheme => d.length) h1)
          (BlowupData.empty_length S.scheme)
      refine And.intro ?_ (And.intro ?_ ?_)
      · intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · intro i hi
        exact absurd hi (by omega)
      · exact MaxContactStepTwo.orderReduction_lemma15 S (stepTwoLoopSeq hinv T A S 0) H hH
  | succ n ih =>
      intro hj
      show MaxContactStepTwo.StepTwoLoopInvariant S H (stepTwoLoopSeq hinv T A S (n + 1)) (n + 1)
      have hjn : n < S.boundary.length := Nat.lt_of_succ_le hj
      have key : MaxContactStepTwo.StepTwoLoopInvariant S H
          (MaxContactBody.callStep hinv T (fun S' _ i => A i S') S
            (stepTwoLoopSeq hinv T A S n) [] 0 n) (n + 1) :=
        MaxContactStepTwo.stepTwoLoopInvariant_callStep hstar hinv P hmono A B hspec T hPT S hV hO
          hdimS H hH (stepTwoLoopSeq hinv T A S n) n hjn (ih (Nat.le_of_succ_le hj))
      have hstep : stepTwoLoopSeq hinv T A S (n + 1)
          = MaxContactBody.callStep hinv T (fun S' _ i => A i S') S
              (stepTwoLoopSeq hinv T A S n) [] 0 n :=
        MaxContactStep.stepTwoLoop_succ hinv T (fun S' _ i => A i S') S n
      rw [hstep]
      exact key

private theorem isStrictPullbackSeq_of_lengths_zero {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : BlowupSeq X') (s : BlowupSeq X) (ht : t.length = 0) (hs : s.length = 0) :
    IsStrictPullbackSeq g t s :=
  StrictPullbackSeq.isStrictPullbackSeq
    { comp := fun i hi =>
        eqToHom (congrArg t.obj (by omega : i = 0)) ≫ t.isoZero.hom ≫ g ≫ s.isoZero.inv ≫
          eqToHom (congrArg s.obj (by omega : (0 : ℕ) = i))
      comp_zero := by simp
      pullback := fun i hi => absurd hi (by omega)
      length_eq := by rw [ht, hs]
      center_eq := fun i hi => absurd hi (by omega) }

private theorem stepTwoLoopSeq_zero_length (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (A : ℕ → Principalization.{u}) (S : MarkedTriple.{u}) :
    (stepTwoLoopSeq hinv T A S 0).toMarkedSeq.toBlowupSeq.length = 0 := by
  have h0 : stepTwoLoopSeq hinv T A S 0 = emptyMarkedData S.structMap S.ideal S.mult S.boundary :=
    MaxContactStep.stepTwoLoop_zero hinv T (fun S' _ i => A i S') S
  have h1 : (stepTwoLoopSeq hinv T A S 0).toBlowupData = BlowupData.empty S.scheme :=
    Eq.trans
      (congrArg
        (fun s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary => s.toBlowupData) h0)
      (emptyMarkedData_toBlowupData_empty S.structMap S.ideal S.mult S.boundary)
  have hlen : (stepTwoLoopSeq hinv T A S 0).length = 0 :=
    Eq.trans (congrArg (fun d : BlowupData S.scheme => d.length) h1)
      (BlowupData.empty_length S.scheme)
  exact hlen

private theorem dim_callTriple_le (hstar : StarFacts.{u}) (S : MarkedTriple.{u})
    (hV : S.Valid) (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (MaxContactStep.callTriple S s hft extra keep).dim ≤ S.dim := by
  have h : schemeDim (s.toMarkedSeq.obj s.length) ≤ S.dim :=
    hstar.schemeDim_level_le S hV s.toMarkedSeq s.length
      (s.le_toBlowupSeq_length (le_refl s.length))
  show schemeDim (MaxContactStep.callTriple S s hft extra keep).scheme ≤ S.dim
  rw [MaxContactStep.callTriple_scheme]
  exact h

private theorem boundary_length_pbTriple (S : MarkedTriple.{u}) {X' : Scheme.{u}}
    (g : X' ⟶ S.scheme) : (CallStep.pbTriple S g).boundary.length = S.boundary.length := by
  show (List.map (fun D : S.scheme.IdealSheafData => D.comap g) S.boundary).length
      = S.boundary.length
  simp

private theorem boundary_pullbackAlong_eq (U : MarkedTriple.{u}) {Y : Scheme.{u}}
    (qq : Y ⟶ Spec (CommRingCat.of U.base)) (h : Y ⟶ U.scheme)
    (L : List U.scheme.IdealSheafData) (hL : U.boundary = L) :
    (U.pullbackAlong Y qq h).boundary = L.map (fun Dv => Dv.comap h) := by
  subst hL
  rfl

private theorem valid_withBoundary_of_eq (U : MarkedTriple.{u}) (hU : U.Valid)
    (L : List U.scheme.IdealSheafData) (hL : U.boundary = L) : (U.withBoundary L).Valid := by
  subst hL
  exact hU

private theorem length_toMarkedData_eq_zero {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData)
    (b : BlowupSeq X) (h : (BlowupData.ofSeq b).IsMarked p I m E) (hb : b.length = 0) :
    ((BlowupData.ofSeq b).toMarkedData p I m E h).length = 0 := hb

private theorem orderAt_le_of_orderBounded (T : MarkedTriple.{u}) (h : T.OrderBounded) :
    ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞) := h

private theorem isAdmissibleHypersurface_callTriple (S : MarkedTriple.{u})
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (E : (s.obj s.length).IdealSheafData)
    (inst : AlgebraicGeometry.LocallyOfFiniteType
      (MaxContactStep.callTriple S s hft extra keep).structMap)
    (h : @IsAdmissibleHypersurface S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.structMap) hft (CallStep.tunedTop S s hft) (tuneExp S.mult) E) :
    @IsAdmissibleHypersurface (MaxContactStep.callTriple S s hft extra keep).base
      (MaxContactStep.callTriple S s hft extra keep).instField
      (MaxContactStep.callTriple S s hft extra keep).scheme
      (MaxContactStep.callTriple S s hft extra keep).structMap inst
      (MaxContactStep.callTriple S s hft extra keep).ideal
      (MaxContactStep.callTriple S s hft extra keep).mult E := h

private theorem isAdmissibleHypersurface_finalTracked (hstar : StarFacts.{u})
    (S : MarkedTriple.{u})
    (hV : S.Valid) (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (Hs : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structMap],
      IsAdmissibleHypersurface S.base S.structMap S.ideal S.mult Hs)
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap)) :
    @IsAdmissibleHypersurface S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.structMap) hft (CallStep.tunedTop S s hft) (tuneExp S.mult)
      (MaxContactBody.finalTracked s Hs) := by
  have := hV.charZero
  have := hV.smooth
  have := hV.locallyOfFiniteType
  have := MaxContactStepTwo.smooth_proj_comp hstar S hV s s.length (le_refl s.length)
  have := hft
  have h1 : IsAdmissibleHypersurface S.base (s.proj s.length ≫ S.structMap) (s.ideal s.length)
      S.mult (MaxContactBody.trackedIdeal s Hs s.length) :=
    isAdmissibleHypersurface_trackedIdeal hstar S hV hO Hs hH s s.length (le_refl s.length)
  rw [CallStep.tunedTop_eq, MaxContactBody.finalTracked_eq]
  exact MaxContactStepTwo.isAdmissibleHypersurface_tuned hstar S.base
    (s.proj s.length ≫ S.structMap) (s.ideal s.length) S.mult hV.one_le_mult
    (fun x => CallStep.orderAt_ideal_top_le hstar S hV hO s x)
    (MaxContactBody.trackedIdeal s Hs s.length) h1

private theorem isAdmissibleHypersurface_comap_pbTopMap (hAdm : SmoothAdmissiblePullback.{u})
    (hstar : StarFacts.{u}) (S : MarkedTriple.{u}) (hV : S.Valid)
    {X' : Scheme.{u}} (g : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth g]
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (t : MarkedBlowupData (CallStep.pbTriple S g).structMap (CallStep.pbTriple S g).ideal
      (CallStep.pbTriple S g).mult (CallStep.pbTriple S g).boundary)
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (hftS : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (hftT : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (CallStep.pbTriple S g).structMap))
    (Hs : (s.obj s.length).IdealSheafData)
    (h : @IsAdmissibleHypersurface S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.structMap) hftS (CallStep.tunedTop S s hftS) (tuneExp S.mult) Hs)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (MaxContactStep.callTriple S s hftS extra keep).Valid) :
    @IsAdmissibleHypersurface (CallStep.pbTriple S g).base (CallStep.pbTriple S g).instField
      (t.obj t.length) (t.proj t.length ≫ (CallStep.pbTriple S g).structMap) hftT
      (CallStep.tunedTop (CallStep.pbTriple S g) t hftT)
      (tuneExp (CallStep.pbTriple S g).mult) (Hs.comap D.topMap) := by
  have := hV.charZero
  have := MaxContactStepTwo.smooth_proj_comp hstar S hV s s.length (le_refl s.length)
  have := hftS
  have hsm : AlgebraicGeometry.Smooth (CallStep.pbTopMap S g s t D) :=
    CallStep.smooth_pbTopMap S g s t D
  have hftg : AlgebraicGeometry.LocallyOfFiniteType
      (CallStep.pbTopMap S g s t D ≫ (s.proj s.length ≫ S.structMap)) := by
    rw [CallStep.pbTopMap_comp_pbStructMap S g s t D]
    exact hftT
  have key := hAdm S.base (s.obj s.length) (s.proj s.length ≫ S.structMap) (t.obj t.length)
    (CallStep.pbTopMap S g s t D) (CallStep.tunedTop S s hftS) (tuneExp S.mult)
    (one_le_tuneExp S.mult) Hs h
  exact @isAdmissibleHypersurface_of_eq S.base S.instField (t.obj t.length)
    (CallStep.pbTopMap S g s t D ≫ (s.proj s.length ≫ S.structMap))
    (t.proj t.length ≫ (CallStep.pbTriple S g).structMap) hftg hftT
    ((CallStep.tunedTop S s hftS).comap (CallStep.pbTopMap S g s t D))
    (CallStep.tunedTop (CallStep.pbTriple S g) t hftT)
    (Hs.comap (CallStep.pbTopMap S g s t D)) (Hs.comap (CallStep.pbTopMap S g s t D))
    (tuneExp S.mult)
    (CallStep.pbTopMap_comp_pbStructMap S g s t D)
    (CallStep.pbTopMap_tunedTop S g s t D hftS hftT extra keep hVc) rfl key

private theorem valid_callTriple_pbTriple (hin : OrderRed.CorrectnessInputs.{u})
    (S : MarkedTriple.{u}) {X' : Scheme.{u}} (g : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] (hV' : (CallStep.pbTriple S g).Valid)
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (t : MarkedBlowupData (CallStep.pbTriple S g).structMap (CallStep.pbTriple S g).ideal
      (CallStep.pbTriple S g).mult (CallStep.pbTriple S g).boundary)
    (D : StrictPullbackSeq g t.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (hNs : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hNt : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (hftS : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (hftT : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (CallStep.pbTriple S g).structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (MaxContactStep.callTriple S s hftS extra keep).Valid) :
    (MaxContactStep.callTriple (CallStep.pbTriple S g) t hftT
      (CallStep.pbExtra S g s t D extra) keep).Valid := by
  have hsm : AlgebraicGeometry.Smooth (CallStep.pbTopMap S g s t D) :=
    CallStep.smooth_pbTopMap S g s t D
  have hlev : ((CallStep.pbTriple S g).level t.toMarkedSeq t.length).Valid :=
    MarkedTriple.Valid.level effectiveCartierNoComponent hV' t.toMarkedSeq t.length
      (t.le_toBlowupSeq_length (le_refl t.length))
  have hqc0 := hlev.quasiCompact
  rw [MarkedTriple.level_structMap, MarkedBlowupSeq.stageMap_eq,
    MarkedBlowupData.toMarkedSeq_structMap] at hqc0
  have hqcA : AlgebraicGeometry.QuasiCompact
      (CallStep.pbTopMap S g s t D ≫ (s.proj s.length ≫ S.structMap)) := by
    rw [CallStep.pbTopMap_comp_pbStructMap S g s t D]
    exact hqc0
  have hpb := @OrderRed.CorrectnessInputs.valid_pullbackAlong hin
    (MaxContactStep.callTriple S s hftS extra keep) hVc (t.obj t.length)
    (CallStep.pbTopMap S g s t D ≫ (MaxContactStep.callTriple S s hftS extra keep).structMap)
    (CallStep.pbTopMap S g s t D) hsm hqcA rfl
  have hbd1 : ((MaxContactStep.callTriple S s hftS extra keep).pullbackAlong (t.obj t.length)
      (CallStep.pbTopMap S g s t D ≫ (MaxContactStep.callTriple S s hftS extra keep).structMap)
      (CallStep.pbTopMap S g s t D)).boundary
      = (extra ++ (s.boundary s.length).drop keep).map
          (fun Dv => Dv.comap (CallStep.pbTopMap S g s t D)) :=
    boundary_pullbackAlong_eq (MaxContactStep.callTriple S s hftS extra keep)
      (CallStep.pbTopMap S g s t D ≫ (MaxContactStep.callTriple S s hftS extra keep).structMap)
      (CallStep.pbTopMap S g s t D) _
      (MaxContactStep.callTriple_boundary S s hftS extra keep)
  have hbd2 : (extra ++ (s.boundary s.length).drop keep).map
        (fun Dv => Dv.comap (CallStep.pbTopMap S g s t D))
      = CallStep.pbExtra S g s t D extra ++ (t.boundary t.length).drop keep := by
    rw [List.map_append, List.map_drop, CallStep.pbTopMap_boundary S g s t D hNs hNt]
  rw [← CallStep.pbTriple_callTriple S g s t D hftS hftT extra keep hVc]
  exact valid_withBoundary_of_eq _ hpb _ (hbd1.trans hbd2)

private theorem equiv_callStep_of_admissible_head (hstar : StarFacts.{u})
    (hin : OrderRed.CorrectnessInputs.{u}) (hMC : TunedMaxContactInvariant.{u})
    (hinv : IsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → Principalization.{u}) (B : Principalization.{u})
    (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (T : MarkedTriple.{u}) (hPT : P T.dim) (S : MarkedTriple.{u}) (hV : S.Valid)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞)) (hdimS : S.dim ≤ T.dim)
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (keep : ℕ) (E1 E2 : (s.obj s.length).IdealSheafData)
    (hV1 : (MaxContactStep.callTriple S s hft [E1] keep).Valid)
    (hV2 : (MaxContactStep.callTriple S s hft [E2] keep).Valid)
    (hR1 : @IsAdmissibleHypersurface S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.structMap) hft (CallStep.tunedTop S s hft) (tuneExp S.mult) E1)
    (hR2 : @IsAdmissibleHypersurface S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.structMap) hft (CallStep.tunedTop S s hft) (tuneExp S.mult) E2)
    (hsep : ∀ Dv ∈ (s.boundary s.length).take keep,
      coSupport (s.ideal s.length) S.mult ∩ (Dv.support : Set ↥(s.obj s.length)) = ∅) :
    (MaxContactBody.callStep hinv T (fun S' _ i => A i S') S s [E1] keep
        0).toMarkedSeq.toBlowupSeq.Equiv
      (MaxContactBody.callStep hinv T (fun S' _ i => A i S') S s [E2] keep
        0).toMarkedSeq.toBlowupSeq := by
  classical
  have hdim1 : (MaxContactStep.callTriple S s hft [E1] keep).dim ≤ T.dim :=
    le_trans (dim_callTriple_le hstar S hV s hft [E1] keep) hdimS
  have hdim2 : (MaxContactStep.callTriple S s hft [E2] keep).dim ≤ T.dim :=
    le_trans (dim_callTriple_le hstar S hV s hft [E2] keep) hdimS
  have hj1 : 0 < ([E1] ++ (s.boundary s.length).drop keep).length := by simp
  have hj2 : 0 < ([E2] ++ (s.boundary s.length).drop keep).length := by simp
  obtain ⟨hmk1, hc1, -⟩ := CallStep.callStep_eq_concat hstar hinv T P A B 0 (hspec 0)
    (fun S' _ i => A i S') (fun _ _ _ => rfl) S hV hV.one_le_mult hO s [E1] keep hft hdim1
    (hmono _ _ hdim1 hPT) hV1 hj1 hsep
  obtain ⟨hmk2, hc2, -⟩ := CallStep.callStep_eq_concat hstar hinv T P A B 0 (hspec 0)
    (fun S' _ i => A i S') (fun _ _ _ => rfl) S hV hV.one_le_mult hO s [E2] keep hft hdim2
    (hmono _ _ hdim2 hPT) hV2 hj2 hsep
  rw [hc1, hc2]
  by_cases hne : (coSupport (s.ideal s.length) S.mult).Nonempty
  · have := hV.charZero
    have := MaxContactStepTwo.smooth_proj_comp hstar S hV s s.length (le_refl s.length)
    have := hft
    have hmax : MaxOrderEq (s.ideal s.length) S.mult :=
      CallStep.maxOrderEq_ideal_top hstar S hV hO s hne
    have hbdT : (MaxContactStep.callTriple S s hft [E1] keep).boundary
        = E1 :: (s.boundary s.length).drop keep :=
      MaxContactStep.callTriple_boundary S s hft [E1] keep
    have hA1 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (MaxContactStep.callTriple S s hft [E1] keep).structMap],
        IsAdmissibleHypersurface (MaxContactStep.callTriple S s hft [E1] keep).base
          (MaxContactStep.callTriple S s hft [E1] keep).structMap
          (MaxContactStep.callTriple S s hft [E1] keep).ideal
          (MaxContactStep.callTriple S s hft [E1] keep).mult E1 := by
      intro inst
      exact isAdmissibleHypersurface_callTriple S s hft [E1] keep E1 inst hR1
    have hA2 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (MaxContactStep.callTriple S s hft [E1] keep).structMap],
        IsAdmissibleHypersurface (MaxContactStep.callTriple S s hft [E1] keep).base
          (MaxContactStep.callTriple S s hft [E1] keep).structMap
          (MaxContactStep.callTriple S s hft [E1] keep).ideal
          (MaxContactStep.callTriple S s hft [E1] keep).mult E2 := by
      intro inst
      exact isAdmissibleHypersurface_callTriple S s hft [E1] keep E2 inst hR2
    have hMCinv : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (MaxContactStep.callTriple S s hft [E1] keep).structMap],
        IsMaxContactInvariant (MaxContactStep.callTriple S s hft [E1] keep).base
          (MaxContactStep.callTriple S s hft [E1] keep).structMap
          (MaxContactStep.callTriple S s hft [E1] keep).ideal
          (MaxContactStep.callTriple S s hft [E1] keep).mult := by
      intro inst
      rw [MaxContactStep.callTriple_mult, CallStep.ideal_callTriple, CallStep.tunedTop_eq]
      exact hMC S.base (s.obj s.length) (s.proj s.length ≫ S.structMap) (s.ideal s.length)
        S.mult hV.one_le_mult hmax
    have hEq := DivisorRedIndep.equiv_of_admissible_head hin P hmono (A 0) B (hspec 0)
      (MaxContactStep.callTriple S s hft [E1] keep) hV1 (hmono _ _ hdim1 hPT)
      (orderAt_le_of_orderBounded _
        (CallStep.orderBounded_callTriple hstar S hV hV.one_le_mult hO s hft [E1] keep hV1))
      (fun _ => CallStep.dBalanced_callTriple hstar S hV hV.one_le_mult hO s hft [E1] keep hV1)
      hMCinv ((s.boundary s.length).drop keep) E1 E2 hbdT hV2 hA1 hA2
    refine MarkedBlowupData.concat_equiv_of_tail_equiv s _ _ hinv ?_
    exact BlowupSeq.Equiv.trans
      (BlowupData.ofSeq_toSeq_equiv
        (A 0 (MaxContactStep.callTriple S s hft [E1] keep)).toBlowupSeq)
      (BlowupSeq.Equiv.trans hEq
        (BlowupSeq.Equiv.symm
          (BlowupData.ofSeq_toSeq_equiv
            (A 0 (MaxContactStep.callTriple S s hft [E2] keep)).toBlowupSeq)))
  · have hempty : coSupport (s.ideal s.length) S.mult = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    have hl1 : (A 0 (MaxContactStep.callTriple S s hft [E1] keep)).length = 0 :=
      CallStep.call_length_eq_zero hstar P 0 (A 0) B (hspec 0) S hV hV.one_le_mult hO s hft
        [E1] keep (hmono _ _ hdim1 hPT) hV1 hj1 hempty
    have hl2 : (A 0 (MaxContactStep.callTriple S s hft [E2] keep)).length = 0 :=
      CallStep.call_length_eq_zero hstar P 0 (A 0) B (hspec 0) S hV hV.one_le_mult hO s hft
        [E2] keep (hmono _ _ hdim2 hPT) hV2 hj2 hempty
    have e1 := MarkedBlowupData.concat_equiv_of_length_zero s _ hinv
      (length_toMarkedData_eq_zero (s.proj s.length ≫ S.structMap) (s.ideal s.length) S.mult
        (s.boundary s.length) (A 0 (MaxContactStep.callTriple S s hft [E1] keep)).toBlowupSeq
        hmk1 hl1)
    have e2 := MarkedBlowupData.concat_equiv_of_length_zero s _ hinv
      (length_toMarkedData_eq_zero (s.proj s.length ≫ S.structMap) (s.ideal s.length) S.mult
        (s.boundary s.length) (A 0 (MaxContactStep.callTriple S s hft [E2] keep)).toBlowupSeq
        hmk2 hl2)
    exact BlowupSeq.Equiv.trans e1 (BlowupSeq.Equiv.symm e2)

theorem isStrictPullbackSeq_stepTwo (hstar : StarFacts.{u}) (hin : OrderRed.CorrectnessInputs.{u})
    (hMC : TunedMaxContactInvariant.{u}) (hAdm : SmoothAdmissiblePullback.{u})
    (hinv : IsoInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → Principalization.{u}) (B : Principalization.{u})
    (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (T : MarkedTriple.{u}) (hPT : P T.dim)
    (S : MarkedTriple.{u}) (hV : S.Valid)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞)) (hdimS : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structMap],
      IsAdmissibleHypersurface S.base S.structMap S.ideal S.mult H)
    (hHsnc : CoordinatesDef2 S.structMap [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.Flat q] [AlgebraicGeometry.Surjective q]
    (hV' : (CallStep.pbTriple S q).Valid) (hdim' : (CallStep.pbTriple S q).dim ≤ T.dim)
    (H' : (CallStep.pbTriple S q).scheme.IdealSheafData)
    (hH' : ∀ [AlgebraicGeometry.LocallyOfFiniteType (CallStep.pbTriple S q).structMap],
      IsAdmissibleHypersurface (CallStep.pbTriple S q).base (CallStep.pbTriple S q).structMap
        (CallStep.pbTriple S q).ideal (CallStep.pbTriple S q).mult H')
    (hH'snc : CoordinatesDef2 (CallStep.pbTriple S q).structMap [H']) :
    IsStrictPullbackSeq q
      (MaxContactBody.stepTwo hinv T (fun S' _ i => A i S') (CallStep.pbTriple S q)
        H').toMarkedSeq.toBlowupSeq
      (MaxContactBody.stepTwo hinv T (fun S' _ i => A i S') S H).toMarkedSeq.toBlowupSeq := by
  classical
  have hO' := orderAt_pbTriple_le S q hV hO
  have hLen : (CallStep.pbTriple S q).boundary.length = S.boundary.length :=
    boundary_length_pbTriple S q
  have key : ∀ n : ℕ, n ≤ S.boundary.length →
      IsStrictPullbackSeq q
        (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) n).toMarkedSeq.toBlowupSeq
        (stepTwoLoopSeq hinv T A S n).toMarkedSeq.toBlowupSeq := by
    intro n
    induction n with
    | zero =>
        intro _
        exact isStrictPullbackSeq_of_lengths_zero q _ _
          (stepTwoLoopSeq_zero_length hinv T A (CallStep.pbTriple S q))
          (stepTwoLoopSeq_zero_length hinv T A S)
    | succ m ih =>
        intro hm
        have hm' : m < S.boundary.length := lt_of_lt_of_le (Nat.lt_succ_self m) hm
        have D := (ih (le_of_lt hm')).toStrictPullbackSeq
        have hftS := MaxContactStepTwo.locallyOfFiniteType_proj_comp hstar S hV
          (stepTwoLoopSeq hinv T A S m) (stepTwoLoopSeq hinv T A S m).length le_rfl
        have hftT := MaxContactStepTwo.locallyOfFiniteType_proj_comp hstar
          (CallStep.pbTriple S q) hV' (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) m)
          (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) m).length le_rfl
        have hdim : (MaxContactStep.callTriple S (stepTwoLoopSeq hinv T A S m) hftS
            ([] : List ((stepTwoLoopSeq hinv T A S m).obj
              (stepTwoLoopSeq hinv T A S m).length).IdealSheafData) 0).dim ≤ T.dim :=
          le_trans (dim_callTriple_le hstar S hV (stepTwoLoopSeq hinv T A S m) hftS [] 0) hdimS
        have hdimb : (MaxContactStep.callTriple (CallStep.pbTriple S q)
            (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) m) hftT
            ([] : List ((stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) m).obj
              (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) m).length).IdealSheafData)
            0).dim ≤ T.dim :=
          le_trans (dim_callTriple_le hstar (CallStep.pbTriple S q) hV'
            (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) m) hftT [] 0) hdim'
        have hres := CallStep.isStrictPullbackSeq_callStep S q (stepTwoLoopSeq hinv T A S m)
          (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) m) D hstar hinv T P A B m (hspec m)
          (fun S' _ i => A i S') (fun _ _ _ => rfl) [] 0 hftS hftT hV hV.one_le_mult hO
          (isLocallyNoetherian_obj hstar S hV (stepTwoLoopSeq hinv T A S m)) hV' hO'
          (isLocallyNoetherian_obj hstar (CallStep.pbTriple S q) hV'
            (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) m))
          hdim (hmono _ _ hdim hPT)
          (valid_callTriple_nil hstar S hV (stepTwoLoopSeq hinv T A S m) hftS)
          (lt_length_callBoundary S (stepTwoLoopSeq hinv T A S m) m hm')
          (sep_take_zero S (stepTwoLoopSeq hinv T A S m))
          hdimb (hmono _ _ hdimb hPT)
          (valid_callTriple_nil hstar (CallStep.pbTriple S q) hV'
            (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) m) hftT)
          (lt_length_callBoundary (CallStep.pbTriple S q)
            (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) m) m (by rw [hLen]; exact hm'))
          (sep_take_zero (CallStep.pbTriple S q)
            (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) m))
        have e1 : stepTwoLoopSeq hinv T A S (m + 1)
            = MaxContactBody.callStep hinv T (fun S' _ i => A i S') S
              (stepTwoLoopSeq hinv T A S m) [] 0 m :=
          MaxContactStep.stepTwoLoop_succ hinv T (fun S' _ i => A i S') S m
        have e2 : stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) (m + 1)
            = MaxContactBody.callStep hinv T (fun S' _ i => A i S') (CallStep.pbTriple S q)
              (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) m) [] 0 m :=
          MaxContactStep.stepTwoLoop_succ hinv T (fun S' _ i => A i S') (CallStep.pbTriple S q) m
        rw [e1, e2]
        exact hres.elim fun D' => D'.isStrictPullbackSeq
  have hftS2 := MaxContactStepTwo.locallyOfFiniteType_proj_comp hstar S hV
    (stepTwoLoopSeq hinv T A S S.boundary.length)
    (stepTwoLoopSeq hinv T A S S.boundary.length).length le_rfl
  have hftT2 := MaxContactStepTwo.locallyOfFiniteType_proj_comp hstar (CallStep.pbTriple S q) hV'
    (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) S.boundary.length)
    (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) S.boundary.length).length le_rfl
  have hTS := stepTwoLoopInvariant_stepTwoLoopSeq hstar hinv P hmono A B hspec T hPT S hV hO
    hdimS H hHsnc S.boundary.length le_rfl
  have hTS' := stepTwoLoopInvariant_stepTwoLoopSeq hstar hinv P hmono A B hspec T hPT
    (CallStep.pbTriple S q) hV' hO' hdim' H' hH'snc (CallStep.pbTriple S q).boundary.length le_rfl
  rw [hLen] at hTS'
  have hsncF0 := orderReduction_lemma14 hstar S hV hO H
    (@hH hV.locallyOfFiniteType) (stepTwoLoopSeq hinv T A S S.boundary.length) hTS.2.2
    (stepTwoLoopSeq hinv T A S S.boundary.length).length le_rfl
  rw [← MaxContactBody.finalTracked_eq] at hsncF0
  have hVcF := MaxContactStepTwo.valid_callTriple hstar S hV
    (stepTwoLoopSeq hinv T A S S.boundary.length) hftS2
    [MaxContactBody.finalTracked (stepTwoLoopSeq hinv T A S S.boundary.length) H]
    S.boundary.length hsncF0
  have hsncF0' := orderReduction_lemma14 hstar (CallStep.pbTriple S q) hV' hO' H'
    (@hH' hV'.locallyOfFiniteType)
    (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) S.boundary.length) hTS'.2.2
    (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) S.boundary.length).length le_rfl
  rw [← MaxContactBody.finalTracked_eq, hLen] at hsncF0'
  have hVcF' := MaxContactStepTwo.valid_callTriple hstar (CallStep.pbTriple S q) hV'
    (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) S.boundary.length) hftT2
    [MaxContactBody.finalTracked
      (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) S.boundary.length) H']
    S.boundary.length hsncF0'
  rw [MaxContactStep.stepTwo_eq_callStep, MaxContactStep.stepTwo_eq_callStep, hLen]
  have D := (key S.boundary.length le_rfl).toStrictPullbackSeq
  have hdimF : (MaxContactStep.callTriple S (stepTwoLoopSeq hinv T A S S.boundary.length) hftS2
      [MaxContactBody.finalTracked (stepTwoLoopSeq hinv T A S S.boundary.length) H]
      S.boundary.length).dim ≤ T.dim :=
    le_trans (dim_callTriple_le hstar S hV (stepTwoLoopSeq hinv T A S S.boundary.length) hftS2
      [MaxContactBody.finalTracked (stepTwoLoopSeq hinv T A S S.boundary.length) H]
      S.boundary.length) hdimS
  have hVcF2 := valid_callTriple_pbTriple hin S q hV'
    (stepTwoLoopSeq hinv T A S S.boundary.length)
    (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) S.boundary.length) D
    (isLocallyNoetherian_obj hstar S hV (stepTwoLoopSeq hinv T A S S.boundary.length))
    (isLocallyNoetherian_obj hstar (CallStep.pbTriple S q) hV'
      (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) S.boundary.length))
    hftS2 hftT2
    [MaxContactBody.finalTracked (stepTwoLoopSeq hinv T A S S.boundary.length) H]
    S.boundary.length hVcF
  have hdimF' : (MaxContactStep.callTriple (CallStep.pbTriple S q)
      (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) S.boundary.length) hftT2
      (CallStep.pbExtra S q (stepTwoLoopSeq hinv T A S S.boundary.length)
        (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) S.boundary.length) D
        [MaxContactBody.finalTracked (stepTwoLoopSeq hinv T A S S.boundary.length) H])
      S.boundary.length).dim ≤ T.dim :=
    le_trans (dim_callTriple_le hstar (CallStep.pbTriple S q) hV'
      (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) S.boundary.length) hftT2 _
      S.boundary.length) hdim'
  have hfinal := CallStep.isStrictPullbackSeq_callStep S q
      (stepTwoLoopSeq hinv T A S S.boundary.length)
      (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) S.boundary.length) D hstar hinv T P A B 0
      (hspec 0) (fun S' _ i => A i S') (fun _ _ _ => rfl)
      [MaxContactBody.finalTracked (stepTwoLoopSeq hinv T A S S.boundary.length) H]
      S.boundary.length
      hftS2 hftT2 hV hV.one_le_mult hO
      (isLocallyNoetherian_obj hstar S hV (stepTwoLoopSeq hinv T A S S.boundary.length)) hV' hO'
      (isLocallyNoetherian_obj hstar (CallStep.pbTriple S q) hV'
        (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) S.boundary.length))
      hdimF (hmono _ _ hdimF hPT) hVcF (by simp)
      (sep_take_of_topSep S (stepTwoLoopSeq hinv T A S S.boundary.length) S.boundary.length hTS.1)
      hdimF' (hmono _ _ hdimF' hPT) hVcF2 (by simp)
      (sep_take_of_topSep (CallStep.pbTriple S q)
        (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) S.boundary.length) S.boundary.length
        hTS'.1)
  have hrawS := isAdmissibleHypersurface_finalTracked hstar S hV hO H hH
    (stepTwoLoopSeq hinv T A S S.boundary.length) hftS2
  have hrawT := isAdmissibleHypersurface_finalTracked hstar (CallStep.pbTriple S q) hV' hO' H' hH'
    (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) S.boundary.length) hftT2
  have hrawC := isAdmissibleHypersurface_comap_pbTopMap hAdm hstar S hV q
    (stepTwoLoopSeq hinv T A S S.boundary.length)
    (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) S.boundary.length) D hftS2 hftT2
    (MaxContactBody.finalTracked (stepTwoLoopSeq hinv T A S S.boundary.length) H) hrawS
    [MaxContactBody.finalTracked (stepTwoLoopSeq hinv T A S S.boundary.length) H]
    S.boundary.length hVcF
  have he := equiv_callStep_of_admissible_head hstar hin hMC hinv P hmono A B hspec T hPT
    (CallStep.pbTriple S q) hV' hO' hdim'
    (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) S.boundary.length) hftT2 S.boundary.length
    ((MaxContactBody.finalTracked (stepTwoLoopSeq hinv T A S S.boundary.length) H).comap D.topMap)
    (MaxContactBody.finalTracked
      (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) S.boundary.length) H')
    hVcF2 hVcF' hrawC hrawT
    (sep_take_of_topSep (CallStep.pbTriple S q)
      (stepTwoLoopSeq hinv T A (CallStep.pbTriple S q) S.boundary.length) S.boundary.length hTS'.1)
  exact hfinal.elim fun D' => IsStrictPullbackSeq.equiv_upper D'.isStrictPullbackSeq he

end StepTwoBaseChange₂

end Hironaka

end
