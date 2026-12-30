import Mathlib
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.CertIsoChart
import Gln.AlgebraicGeometry.Resolution.Principalization.CertOpenLocal
import Gln.AlgebraicGeometry.Resolution.Principalization.Certificates
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.StageData
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.StageGood
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.BlowupBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBoundarySeparation
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactCoverTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStepTwo
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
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

def StageCertOne {k : Type u} [Field k] (D : StageData.{u} k) : Prop :=
  OrderCert D.amb D.structMap D.ideal 1 D.memberLocus D.center

theorem isoInvariantStage_stageCertOne (k : Type u) [Field k] :
    IsoInvariantStage (fun D : StageData.{u} k => StageCertOne D) := by
  intro D A e hD
  show OrderCert (D.transport e).amb (D.transport e).structMap (D.transport e).ideal 1
      (D.transport e).memberLocus (D.transport e).center
  rw [StageData.transport_structMap, StageData.transport_ideal, StageData.transport_center,
    StageData.memberLocus_transport]
  exact OrderCert.iso_transport e hD

namespace MaxContactStepTwo

def StepTwoCallCert (hinv : IsoInvariance.{u}) (A : ℕ → Principalization.{u}) (P : ℕ → Prop)
    (T : MarkedTriple.{u}) (h : MaxContactFunctor.Hyp P T) : Prop :=
  ∀ hft : AlgebraicGeometry.LocallyOfFiniteType
      ((stepTwoLoopFull T h.valid hinv A).proj (stepTwoLoopFull T h.valid hinv A).length ≫
        (MaxContactStep.coverTriple T h.valid).structMap),
    ∀ hmk : (BlowupData.ofSeq (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq).IsMarked
        ((stepTwoLoopFull T h.valid hinv A).proj (stepTwoLoopFull T h.valid hinv A).length ≫
          (MaxContactStep.coverTriple T h.valid).structMap)
        ((stepTwoLoopFull T h.valid hinv A).ideal (stepTwoLoopFull T h.valid hinv A).length)
        (MaxContactStep.coverTriple T h.valid).mult
        ((stepTwoLoopFull T h.valid hinv A).boundary (stepTwoLoopFull T h.valid hinv A).length),
      ∀ i < (A 0 (stepTwoCallTriple T h.valid hinv A hft)).length,
        StageCertOne
          ((remarkedSeq (MaxContactStep.coverTriple T h.valid)
              (stepTwoLoopFull T h.valid hinv A) hft
              [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
                (MaxContactStep.coverContact T h.valid)]
              (MaxContactStep.coverTriple T h.valid).boundary.length
              (A 0 (stepTwoCallTriple T h.valid hinv A hft)) hmk).stage i)

private theorem mem_boundary_zero_of_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : MarkedBlowupData p I m E) (D : (u.obj 0).IdealSheafData) (C : X.IdealSheafData)
    (hC : C ∈ E) (hD : D = C.comap u.toBlowupData.isoZero.hom) :
    D ∈ u.boundary 0 := by
  subst hD
  rw [u.boundary_zero]
  exact List.mem_map.2 ⟨C, hC, rfl⟩

private theorem boundary_mem_succ {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : MarkedBlowupData p I m E)
    (hN : ∀ i ≤ u.length, AlgebraicGeometry.IsLocallyNoetherian (u.obj i))
    {t : ℕ} (ht : t < u.length) (x : ↥(u.obj (t + 1)))
    (hx : ∃ J ∈ u.boundary t, (u.map t) x ∈ (J.support : Set ↥(u.obj t))) :
    ∃ J ∈ u.boundary (t + 1), x ∈ (J.support : Set ↥(u.obj (t + 1))) := by
  obtain ⟨J, hJ, hJx⟩ := hx
  have h1 : x ∈ ⇑(u.map t) ⁻¹' (⋃ C ∈ u.boundary t, (C.support : Set ↥(u.obj t))) := by
    simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
    exact ⟨J, hJ, hJx⟩
  have h2 := u.preimage_iUnion_support_subset hN ht h1
  simp only [Set.mem_iUnion, exists_prop] at h2
  exact h2

private theorem dchain_mem {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : MarkedBlowupData p I m E)
    (hN : ∀ i ≤ u.length, AlgebraicGeometry.IsLocallyNoetherian (u.obj i))
    (D : ∀ t : ℕ, (u.obj t).IdealSheafData)
    (hD0 : D 0 ∈ u.boundary 0)
    (hstep : ∀ t, t < u.length → ∀ x : ↥(u.obj (t + 1)),
      x ∈ ((D (t + 1)).support : Set ↥(u.obj (t + 1))) →
        (u.map t) x ∈ ((D t).support : Set ↥(u.obj t))) :
    ∀ t, t ≤ u.length → ∀ x : ↥(u.obj t), x ∈ ((D t).support : Set ↥(u.obj t)) →
      ∃ J ∈ u.boundary t, x ∈ (J.support : Set ↥(u.obj t)) := by
  intro t
  induction t with
  | zero =>
      intro _ x hx
      exact ⟨D 0, hD0, hx⟩
  | succ n ih =>
      intro hn x hx
      have hn' : n < u.length := hn
      exact boundary_mem_succ u hN hn' x (ih (le_of_lt hn') _ (hstep n hn' x hx))

private theorem block_stageCertOne {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : MarkedBlowupData p I m E)
    (hN : ∀ i ≤ u.length, AlgebraicGeometry.IsLocallyNoetherian (u.obj i))
    (D : ∀ t : ℕ, (u.obj t).IdealSheafData)
    (hD0 : D 0 ∈ u.boundary 0)
    (hstep : ∀ t, t < u.length → ∀ x : ↥(u.obj (t + 1)),
      x ∈ ((D (t + 1)).support : Set ↥(u.obj (t + 1))) →
        (u.map t) x ∈ ((D t).support : Set ↥(u.obj t)))
    (descentField1 : ∀ t, t < u.length →
      ((u.center t).support : Set ↥(u.obj t)) ⊆ ((D t).support : Set ↥(u.obj t))) :
    ∀ i < u.length, StageCertOne (u.stage i) := by
  intro i hi
  refine OrderCert.memory ?_
  intro x hx
  have hx' : x ∈ ((u.center i).support : Set ↥(u.obj i)) := hx
  obtain ⟨J, hJ, hJx⟩ := dchain_mem u hN D hD0 hstep i (le_of_lt hi) x (descentField1 i hi hx')
  exact (StageData.mem_memberLocus_iff (u.stage i) x).2 ⟨J, hJ, hJx⟩

private theorem callStep_cert (hstar : StarFacts.{u}) (hinv : IsoInvariance.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → Principalization.{u})
    (B : Principalization.{u}) (j : ℕ) (hspec : IsDivisorRedSpec P j (A j) B)
    (T S : MarkedTriple.{u}) (hV : S.Valid) (hdim : S.dim ≤ T.dim) (hPT : P T.dim)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hj : j < S.boundary.length)
    (hs : ∀ i < s.length, StageCertOne (s.stage i)) :
    ∀ i < (MaxContactBody.callStep hinv T (MaxContactFunctor.lowerFamily A T) S s [] 0 j).length,
      StageCertOne
        ((MaxContactBody.callStep hinv T (MaxContactFunctor.lowerFamily A T) S s [] 0
          j).stage i) := by
  have hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap) :=
    locallyOfFiniteType_proj_comp hstar S hV s s.length le_rfl
  have hsnc0 : CoordinatesDef2 (s.proj s.length ≫ S.structMap) (s.boundary s.length) := by
    have h0 := (hstar.valid_level S hV s.toMarkedSeq s.length le_rfl).snc
    rw [MarkedTriple.level_structMap, MarkedTriple.level_boundary,
      MarkedBlowupData.toMarkedSeq_stageMap, MarkedBlowupData.toMarkedSeq_boundary] at h0
    exact h0
  have hsnc : CoordinatesDef2 (s.proj s.length ≫ S.structMap)
      ([] ++ (s.boundary s.length).drop 0) := by
    rw [List.nil_append, List.drop_zero]
    exact hsnc0
  have hVc : (MaxContactStep.callTriple S s hft [] 0).Valid :=
    valid_callTriple hstar S hV s hft [] 0 hsnc
  have hdimC : (MaxContactStep.callTriple S s hft [] 0).dim ≤ T.dim :=
    hstar.callTriple_dim_le hV s hft [] 0 hdim
  have hPC : P (MaxContactStep.callTriple S s hft [] 0).dim := hmono _ _ hdimC hPT
  have hbl : (s.boundary s.length).length = S.boundary.length + s.length :=
    MarkedBlowupData.boundary_length s s.length le_rfl
  have hjC : j < ([] ++ (s.boundary s.length).drop 0).length := by
    simp only [List.nil_append, List.drop_zero, hbl]
    omega
  have hsep : ∀ C ∈ (s.boundary s.length).take 0,
      coSupport (s.ideal s.length) S.mult ∩ (C.support : Set ↥(s.obj s.length)) = ∅ := by
    intro C hC
    simp at hC
  have hOB := CallStep.orderBounded_callTriple hstar S hV hV.one_le_mult hO s hft [] 0 hVc
  have hDB := CallStep.dBalanced_callTriple hstar S hV hV.one_le_mult hO s hft [] 0 hVc
  have hjS : j < (MaxContactStep.callTriple S s hft [] 0).boundary.length := by
    rw [MaxContactStep.callTriple_boundary]
    exact hjC
  obtain ⟨Dv, bv, -, hD0, descentField1, hbt, hDst, -, -⟩ :=
    hspec.shape (MaxContactStep.callTriple S s hft [] 0) hVc hPC hOB hDB hjS
  obtain ⟨hmk, heq, -⟩ :=
    CallStep.callStep_eq_concat hstar hinv T P A B j hspec
      (MaxContactFunctor.lowerFamily A T) (fun _ _ _ => rfl) S hV hV.one_le_mult hO s [] 0 hft
      hdimC hPC hVc hjC hsep
  rw [heq]
  intro i hi
  refine MarkedBlowupData.concat_stage_of_forall s _ hinv (fun Dd => StageCertOne Dd)
    (isoInvariantStage_stageCertOne S.base) hs ?_ i hi
  have hbeq : (MaxContactStep.callTriple S s hft [] 0).boundary = s.boundary s.length := by
    rw [MaxContactStep.callTriple_boundary]
    simp
  have hmemE : (MaxContactStep.callTriple S s hft [] 0).boundary.get ⟨j, hjS⟩ ∈
      s.boundary s.length := by
    rw [← hbeq]
    exact List.getElem_mem hjS
  refine block_stageCertOne _ ?_ Dv ?_ ?_ ?_
  · intro n hn
    exact isLocallyNoetherian_callSeq_obj hstar S hV s hft [] 0 hVc
      (A j (MaxContactStep.callTriple S s hft [] 0)) n hn
  · exact mem_boundary_zero_of_eq
      ((BlowupData.ofSeq (A j (MaxContactStep.callTriple S s hft [] 0)).toBlowupSeq).toMarkedData
        (s.proj s.length ≫ S.structMap) (s.ideal s.length) S.mult (s.boundary s.length) hmk)
      (Dv 0) ((MaxContactStep.callTriple S s hft [] 0).boundary.get ⟨j, hjS⟩) hmemE hD0
  · intro n hn x hx
    by_cases hb0 : bv = true ∧ n = 0
    · have hD1' : Dv (n + 1) = (Dv n).comap
          ((A j (MaxContactStep.callTriple S s hft [] 0)).blowupMap n) := by
        obtain ⟨hbtrue, rfl⟩ := hb0
        exact (hbt hbtrue).2.2
      rw [hD1'] at hx
      have hx2 : x ∈ ((Dv n).comap
          ((A j (MaxContactStep.callTriple S s hft [] 0)).blowupMap n)).support := hx
      exact (mem_comap_support_iff_base_mem_support _ _ x).1 hx2
    · rw [hDst n hn hb0] at hx
      exact support_strictTransform_subset_preimage _ _ _ hx
  · exact descentField1

theorem orderCert_coverSeq (hstar : StarFacts.{u}) (hinv : IsoInvariance.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → Principalization.{u})
    (B : Principalization.{u}) (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (T : MarkedTriple.{u}) (h : MaxContactFunctor.Hyp P T)
    (hcert : StepTwoCallCert hinv A P T h) (_hmult : T.mult = 1) (t : ℕ)
    (ht : t <
      (MaxContactStep.coverSeq T h.valid hinv (MaxContactFunctor.lowerFamily A T)).length) :
    OrderCert
      ((MaxContactStep.coverSeq T h.valid hinv
        (MaxContactFunctor.lowerFamily A T)).toMarkedSeq.obj t)
      ((MaxContactStep.coverSeq T h.valid hinv
          (MaxContactFunctor.lowerFamily A T)).toMarkedSeq.structMap t ≫
        (MaxContactStep.coverTriple T h.valid).structMap)
      ((MaxContactStep.coverSeq T h.valid hinv
        (MaxContactFunctor.lowerFamily A T)).toMarkedSeq.ideal t) 1
      ((MaxContactStep.coverSeq T h.valid hinv
        (MaxContactFunctor.lowerFamily A T)).toMarkedSeq.boundaryLocus t)
      ((MaxContactStep.coverSeq T h.valid hinv
        (MaxContactFunctor.lowerFamily A T)).toMarkedSeq.center t) := by
  have hV : (MaxContactStep.coverTriple T h.valid).Valid := valid_coverTriple hstar P T h
  have hO := orderAt_coverTriple_ideal_le hstar P T h
  have hdimS : (MaxContactStep.coverTriple T h.valid).dim ≤ T.dim :=
    hstar.coverTriple_dim_le T h.valid
  have main : ∀ j : ℕ, j ≤ (MaxContactStep.coverTriple T h.valid).boundary.length →
      ∀ i < (MaxContactBody.stepTwoLoop hinv T (MaxContactFunctor.lowerFamily A T)
          (MaxContactStep.coverTriple T h.valid) j).length,
        StageCertOne ((MaxContactBody.stepTwoLoop hinv T (MaxContactFunctor.lowerFamily A T)
          (MaxContactStep.coverTriple T h.valid) j).stage i) := by
    intro j
    induction j with
    | zero =>
        intro _ i hi
        rw [MaxContactStep.stepTwoLoop_zero] at hi
        exact absurd hi (Nat.not_lt_zero i)
    | succ n ih =>
        intro hn
        have hnlt : n < (MaxContactStep.coverTriple T h.valid).boundary.length := hn
        rw [MaxContactStep.stepTwoLoop_succ]
        exact callStep_cert hstar hinv P hmono A B n (hspec n) T
          (MaxContactStep.coverTriple T h.valid) hV hdimS h.dim_prop hO _ hnlt
          (ih (le_of_lt hnlt))
  obtain ⟨hft, -, -, hmk, heq, -⟩ := stepTwo_eq_concat hstar hinv P hmono A B hspec T h
  have key : ∀ i < (MaxContactStep.coverSeq T h.valid hinv
      (MaxContactFunctor.lowerFamily A T)).length,
      StageCertOne ((MaxContactStep.coverSeq T h.valid hinv
        (MaxContactFunctor.lowerFamily A T)).stage i) := by
    rw [heq]
    intro i hi
    exact MarkedBlowupData.concat_stage_of_forall _ _ hinv (fun Dd => StageCertOne Dd)
      (isoInvariantStage_stageCertOne (MaxContactStep.coverTriple T h.valid).base)
      (main _ le_rfl) (hcert hft hmk) i hi
  have hk := key t ht
  unfold StageCertOne at hk
  rw [MarkedBlowupData.memberLocus_stage] at hk
  rw [MarkedBlowupData.toMarkedSeq_structMap]
  exact hk

end MaxContactStepTwo

end Hironaka

end
