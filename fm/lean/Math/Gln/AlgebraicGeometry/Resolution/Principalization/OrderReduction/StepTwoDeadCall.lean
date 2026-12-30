import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReductionSteps
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackCases
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocalCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLoopBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.BlowupBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CompareSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoTrimmed
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqBookkeeping
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace OrderReductionPart1

private theorem apply_congr {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g) (x : ↥A) : f x = g x := by
  subst h; rfl

private theorem mem_congr {A : Scheme.{u}} {M : A.IdealSheafData} {x y : ↥A} (h : x = y)
    (hx : y ∈ M.support) : x ∈ M.support := by
  subst h; exact hx

private theorem proj_zero_inv_pt {W : Scheme.{u}} (n : Hironaka.BlowupData W) (w : ↥W) :
    (n.proj 0) (n.isoZero.inv w) = w := by
  have h1 := apply_congr (Hironaka.BlowupData.proj_zero n) (n.isoZero.inv w)
  exact h1.trans (Scheme.inv_hom_apply n.isoZero w)

private theorem notMem_support_of_eq_top {A : Scheme.{u}} {M : A.IdealSheafData} (h : M = ⊤)
    (x : ↥A) : x ∉ M.support := by
  have h2 : (↑M.support : Set ↥A) = ∅ :=
    (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_eq_empty M).mp h
  intro hx
  have hx' : x ∈ (↑M.support : Set ↥A) := hx
  rw [h2] at hx'
  exact hx'

private theorem false_of_mem_support_comp {X' Y W Z : Scheme.{u}} (q : X' ⟶ Y) (pr : W ⟶ Y)
    (M : W.IdealSheafData)
    (KEY : ∀ y : ↥W, y ∈ M.support → ∀ x : ↥X', q x ≠ pr y)
    (g : Z ⟶ W) (z : ↥Z) (x : ↥X') (hx : q x = (g ≫ pr) z)
    (hz : g z ∈ M.support) : False :=
  KEY (g z) hz x hx

private theorem false_of_mem_support_comp_comp {X' Y W Z Z' : Scheme.{u}} (q : X' ⟶ Y)
    (pr : W ⟶ Y) (M : W.IdealSheafData)
    (KEY : ∀ y : ↥W, y ∈ M.support → ∀ x : ↥X', q x ≠ pr y)
    (g : Z ⟶ Z') (h : Z' ⟶ W) (z : ↥Z) (x : ↥X') (hx : q x = (g ≫ (h ≫ pr)) z)
    (hz : h (g z) ∈ M.support) : False :=
  KEY (h (g z)) hz x hx

theorem nonempty_deadCallPullback
    (P : ℕ → Prop) (Aop : ℕ → Principalization.{u}) (Bop : Principalization.{u}) (j₁ : ℕ)
    (S : MarkedTriple.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (s' : MarkedBlowupData (StepTwoTrim.trimTriple S q).structMap
      (StepTwoTrim.trimTriple S q).ideal (StepTwoTrim.trimTriple S q).mult
      (StepTwoTrim.trimTriple S q).boundary)
    (D : PullbackComparison q s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (hstar : StarFacts.{u}) (hspec : IsDivisorRedSpec P j₁ (Aop j₁) Bop)
    (hV : S.Valid) (hm : 1 ≤ S.mult)
    (hO : ∀ x : S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hP : P (MaxContactStep.callTriple S s hft [] 0).dim)
    (hVc : (MaxContactStep.callTriple S s hft [] 0).Valid)
    (hj : j₁ < (s.boundary s.length).length)
    (hdead : ((s.boundary s.length).get ⟨j₁, hj⟩).comap D.topMap = ⊤)
    (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (hdim : (MaxContactStep.callTriple S s hft [] 0).dim ≤ T.dim) :
    Nonempty (PullbackComparison q s'.toMarkedSeq.toBlowupSeq
      (MaxContactBody.callStep hinv T (fun S' _ i => Aop i S') S s [] 0
        j₁).toMarkedSeq.toBlowupSeq) := by
  classical
  set TopDegree := (s.boundary s.length).get ⟨j₁, hj⟩ with hDtopDef
  have hmapeq : s.toMarkedSeq.structMap s.toMarkedSeq.length = s.toBlowupData.proj s.length :=
    Hironaka.BlowupData.toSeq_structMap s.toBlowupData s.length
  have KEY : ∀ y : ↥(s.obj s.length), y ∈ TopDegree.support →
      ∀ x'' : ↥X', q x'' ≠ (s.toBlowupData.proj s.length) y := by
    intro y hy x'' hxy
    have hpb := D.topMap_isPullback
    have hcomm : (s.toMarkedSeq.structMap s.toMarkedSeq.length) y = q x'' :=
      (apply_congr hmapeq y).trans hxy.symm
    obtain ⟨w, hw1, -⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback y x'' hcomm
    have h3 := apply_congr hpb.isoPullback_inv_fst w
    have h1 : D.topMap (hpb.isoPullback.inv w) = y := h3.trans hw1
    have h4 : (hpb.isoPullback.inv w) ∈ (TopDegree.comap D.topMap).support :=
      Scheme.IdealSheafData.mem_support_comap.mpr (mem_congr h1 hy)
    exact notMem_support_of_eq_top hdead _ h4
  have hb : (Hironaka.MaxContactStep.callTriple S s hft [] 0).boundary = s.boundary s.length := by
    rw [Hironaka.MaxContactStep.callTriple_boundary]
    simp
  have hj' : j₁ < (Hironaka.MaxContactStep.callTriple S s hft [] 0).boundary.length := by
    rw [hb]; exact hj
  have hget : (Hironaka.MaxContactStep.callTriple S s hft [] 0).boundary.get ⟨j₁, hj'⟩ = TopDegree := by
    rw [hDtopDef]
    have hgen : ∀ (L L' : List (s.obj s.length).IdealSheafData), L = L' →
        ∀ (h1 : j₁ < L.length) (h2 : j₁ < L'.length), L.get ⟨j₁, h1⟩ = L'.get ⟨j₁, h2⟩ := by
      rintro L L' rfl h1 h2
      rfl
    exact hgen _ _ hb hj' hj
  have hOB := Hironaka.CallStep.orderBounded_callTriple hstar S hV hm hO s hft [] 0 hVc
  have hDB := Hironaka.CallStep.dBalanced_callTriple hstar S hV hm hO s hft [] 0 hVc
  obtain ⟨Dv, bb, -, hD0, descentField1, hbtrue, hstrictD, -, -⟩ :=
    hspec.shape (Hironaka.MaxContactStep.callTriple S s hft [] 0) hVc hP hOB hDB hj'
  have hIND : ∀ r : ℕ,
      r ≤ (Aop j₁ (Hironaka.MaxContactStep.callTriple S s hft [] 0)).length →
      ∀ z : ↥((Aop j₁ (Hironaka.MaxContactStep.callTriple S s hft [] 0)).obj r),
        z ∈ (Dv r).support →
        ((Aop j₁ (Hironaka.MaxContactStep.callTriple S s hft [] 0)).structMap r) z
          ∈ TopDegree.support := by
    intro r
    induction r with
    | zero =>
      intro _ z hz
      rw [hD0, hget] at hz
      exact mem_congr (apply_congr (Hironaka.BlowupSeq.structMap_zero _) z)
        (Scheme.IdealSheafData.mem_support_comap.mp hz)
    | succ r ih =>
      intro hr z hz
      have hrlt : r < (Aop j₁ (Hironaka.MaxContactStep.callTriple S s hft [] 0)).length := hr
      have hmem : ((Aop j₁ (Hironaka.MaxContactStep.callTriple S s hft [] 0)).blowupMap r) z
          ∈ (Dv r).support := by
        by_cases hc : bb = true ∧ r = 0
        · obtain ⟨hb1, hb2⟩ := hc
          subst hb2
          obtain ⟨-, -, hD1⟩ := hbtrue hb1
          have hz' : z ∈ (Dv 1).support := hz
          rw [hD1] at hz'
          exact Scheme.IdealSheafData.mem_support_comap.mp hz'
        · rw [hstrictD r hrlt hc] at hz
          exact Hironaka.support_strictTransform_subset_preimage _ _ _ hz
      have hnext := ih (le_of_lt hrlt) _ hmem
      exact mem_congr (apply_congr (Hironaka.BlowupSeq.structMap_succ _ r) z) hnext
  have hcent : ∀ nn : Hironaka.BlowupData (s.obj s.length),
      nn = Hironaka.BlowupData.ofSeq
        (Aop j₁ (Hironaka.MaxContactStep.callTriple S s hft [] 0)).toBlowupSeq →
      ∀ (r : ℕ) (z : ↥(nn.obj r)), z ∈ (nn.center r).support → r < nn.length →
        (nn.proj r) z ∈ TopDegree.support := by
    rintro nn rfl r z hz hr
    have hr' : r < (Aop j₁ (Hironaka.MaxContactStep.callTriple S s hft [] 0)).length := hr
    have hz2 : z ∈ ((Aop j₁ (Hironaka.MaxContactStep.callTriple S s hft [] 0)).center r).support :=
      hz
    have hmem := hIND r (le_of_lt hr') z (descentField1 r hr' hz2)
    exact mem_congr (apply_congr (Hironaka.BlowupData.ofSeq_proj
      (Aop j₁ (Hironaka.MaxContactStep.callTriple S s hft [] 0)).toBlowupSeq r) z) hmem
  have c : Hironaka.PullbackComparison q s'.toSeq s.toSeq := by
    rw [← Hironaka.MarkedBlowupData.toMarkedSeq_toBlowupSeq s,
        ← Hironaka.MarkedBlowupData.toMarkedSeq_toBlowupSeq s']
    exact D
  have hcd : ∀ (tt : Hironaka.MarkedBlowupData (s.proj s.length ≫ S.structMap)
      (s.ideal s.length) S.mult (s.boundary s.length)),
      (s.concat tt hinv).toSeq = (s.toBlowupData.concat tt.toBlowupData).toSeq := fun tt =>
    congrArg Hironaka.BlowupData.toSeq
      ((Hironaka.MarkedBlowupData.concat_toBlowupData s tt hinv).trans rfl)
  have main : ∀ (tt : Hironaka.MarkedBlowupData (s.proj s.length ≫ S.structMap)
        (s.ideal s.length) S.mult (s.boundary s.length)),
      tt.toBlowupData = Hironaka.BlowupData.ofSeq
        (Aop j₁ (Hironaka.MaxContactStep.callTriple S s hft [] 0)).toBlowupSeq →
      Nonempty (Hironaka.PullbackComparison q s'.toMarkedSeq.toBlowupSeq
        (s.concat tt hinv).toMarkedSeq.toBlowupSeq) := by
    intro tt htt
    have hcn := hcent tt.toBlowupData htt
    rw [Hironaka.MarkedBlowupData.toMarkedSeq_toBlowupSeq s',
        Hironaka.MarkedBlowupData.toMarkedSeq_toBlowupSeq (s.concat tt hinv), hcd tt]
    refine Hironaka.PullbackComparison.nonempty_concatSkip q s'.toBlowupData s.toBlowupData
      tt.toBlowupData c ?_
    intro i hi1 hi2 z hz x'' hx
    rcases eq_or_lt_of_le hi1 with he | hlt
    · subst he
      rw [Hironaka.BlowupData.concat_center_junction] at hz
      rw [Hironaka.BlowupData.concat_proj_le _ _ (le_refl _)] at hx
      have hz1 := Scheme.IdealSheafData.mem_support_comap.mp hz
      have hz2 := Scheme.IdealSheafData.mem_support_comap.mp hz1
      have hy := hcn 0 _ hz2 (by omega)
      exact false_of_mem_support_comp q (s.toBlowupData.proj s.length) TopDegree KEY _ z x'' hx
        (mem_congr (proj_zero_inv_pt _ _).symm hy)
    · rw [Hironaka.BlowupData.concat_center_gt _ _ hlt] at hz
      rw [Hironaka.BlowupData.concat_proj_gt _ _ hlt] at hx
      have hz1 := Scheme.IdealSheafData.mem_support_comap.mp hz
      have hy := hcn (i - s.toBlowupData.length) _ hz1 (by omega)
      exact false_of_mem_support_comp_comp q (s.toBlowupData.proj s.length) TopDegree KEY _
        (tt.toBlowupData.proj (i - s.toBlowupData.length)) z x'' hx hy
  obtain ⟨hmk, heq, -⟩ := Hironaka.CallStep.callStep_eq_concat hstar hinv T P Aop Bop j₁ hspec
      (fun S' _ i => Aop i S') (fun _ _ _ => rfl) S hV hm hO s [] 0 hft hdim hP hVc
      (by simpa using hj) (fun Dx hDx => Hironaka.StepTwoBaseChange₂.sep_take_zero S s Dx hDx)
  rw [heq]
  exact main _ (Hironaka.BlowupData.toMarkedData_toBlowupData _ _ _ _ _ _)

def orderReductionDef1
    (P : ℕ → Prop) (Aop : ℕ → Principalization.{u}) (Bop : Principalization.{u}) (j₁ : ℕ)
    (S : MarkedTriple.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (s' : MarkedBlowupData (StepTwoTrim.trimTriple S q).structMap
      (StepTwoTrim.trimTriple S q).ideal (StepTwoTrim.trimTriple S q).mult
      (StepTwoTrim.trimTriple S q).boundary)
    (D : PullbackComparison q s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (hstar : StarFacts.{u}) (hspec : IsDivisorRedSpec P j₁ (Aop j₁) Bop)
    (hV : S.Valid) (hm : 1 ≤ S.mult)
    (hO : ∀ x : S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hP : P (MaxContactStep.callTriple S s hft [] 0).dim)
    (hVc : (MaxContactStep.callTriple S s hft [] 0).Valid)
    (hj : j₁ < (s.boundary s.length).length)
    (hdead : ((s.boundary s.length).get ⟨j₁, hj⟩).comap D.topMap = ⊤)
    (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (hdim : (MaxContactStep.callTriple S s hft [] 0).dim ≤ T.dim) :
    PullbackComparison q s'.toMarkedSeq.toBlowupSeq
      (MaxContactBody.callStep hinv T (fun S' _ i => Aop i S') S s [] 0
        j₁).toMarkedSeq.toBlowupSeq :=
  (nonempty_deadCallPullback P Aop Bop j₁ S q s s' D hft hstar hspec hV hm hO hP hVc hj hdead
    hinv T hdim).some

end OrderReductionPart1

end Hironaka

end
