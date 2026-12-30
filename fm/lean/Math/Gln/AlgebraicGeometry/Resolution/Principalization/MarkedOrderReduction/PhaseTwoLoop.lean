import Mathlib
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Certificates
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.GeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.MaxOrderArith
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.MonomialSplitCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReductionSteps
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PhaseOneLoop
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PhaseOneSplitting
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PhaseTwoSplitting
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.StageData
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.StageGood
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocal
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialSplit
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

section AuxTriple

abbrev phaseTwoTriple (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) : MarkedTriple.{u} :=
  topTriple T s (phaseTwoIdeal T s) (T.mult * phaseTwoInv T s)

theorem orderAt_topNonMonomial_le_phaseTwoInv (hG : GeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : T.Valid) (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) :
    ∀ x ∈ coSupport (s.ideal s.length) T.mult,
      orderAt (topNonMonomial T s) x ≤ ((phaseTwoInv T s : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ := exists_orderAt_topNonMonomial_le hG hT s
  intro x hx
  have h := orderAt_le_maxOrderOnNat (topNonMonomial T s) hB
    (coSupport (s.ideal s.length) T.mult) hx
  exact h

theorem orderAt_phaseTwoIdeal_le (hG : GeomInputs.{u}) {T : MarkedTriple.{u}} (hT : T.Valid)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) (hcont : PhaseTwoCont T s) :
    ∀ x : ↥(s.obj s.length),
      orderAt (phaseTwoIdeal T s) x ≤ ((T.mult * phaseTwoInv T s : ℕ) : ℕ∞) := by
  have hs : 1 ≤ phaseTwoInv T s := (phaseTwoCont_iff T s).mp hcont
  have hT' : (topTriple T s (s.ideal s.length) T.mult).Valid := topTriple_valid hG hT s
  have hord := orderAt_topNonMonomial_le_phaseTwoInv hG hT s
  intro x
  exact (valid_withNonMonomial_pow_sup_pow hT' hs hord).2 x

theorem phaseTwoTriple_valid (hG : GeomInputs.{u}) {T : MarkedTriple.{u}} (hT : T.Valid)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) (hcont : PhaseTwoCont T s) :
    (phaseTwoTriple T s).Valid := by
  have h1 : (topTriple T s (s.ideal s.length) T.mult).Valid := topTriple_valid hG hT s
  have hv : 1 ≤ phaseTwoInv T s := (phaseTwoCont_iff T s).mp hcont
  have hord : ∀ x ∈ coSupport (s.ideal s.length) T.mult,
      orderAt (topNonMonomial T s) x ≤ ((phaseTwoInv T s : ℕ) : ℕ∞) :=
    orderAt_topNonMonomial_le_phaseTwoInv hG hT s
  exact (valid_withNonMonomial_pow_sup_pow h1 hv hord).1

theorem orderAt_comap_eqToHom {A B : Scheme.{u}} (h : A = B) (J : B.IdealSheafData) (x : ↥A) :
    orderAt (J.comap (eqToHom h)) x = orderAt J ((eqToHom h).base x) := by
  subst h
  simp

end AuxTriple

section Round

theorem isMarked_phaseTwoCall (hG : GeomInputs.{u}) {T : MarkedTriple.{u}} (hT : T.Valid)
    (A : Principalization.{u}) (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (hcont : PhaseTwoCont T s) :
    (MarkedBlowupData.ofMarkedSeq
          (callSeq T (recCall T A) s (phaseTwoIdeal T s) (T.mult * phaseTwoInv T s)
            (topTriple_dim_le hG hT s _ _))).toBlowupData.IsMarked
      (s.proj s.length ≫ T.structMap) (s.ideal s.length) T.mult (s.boundary s.length) := by
  have hs : 1 ≤ phaseTwoInv T s := (phaseTwoCont_iff T s).mp hcont
  have hT' : (topTriple T s (s.ideal s.length) T.mult).Valid := topTriple_valid hG hT s
  have hsplit := isMonomialSplitting_topNonMonomial hG hT s
  have hord := orderAt_topNonMonomial_le_phaseTwoInv hG hT s
  exact isMarked_toBlowupData_ofMarkedSeq_phaseTwo hG hT' hsplit hs hord
    (callSeq T (recCall T A) s (phaseTwoIdeal T s) (T.mult * phaseTwoInv T s)
      (topTriple_dim_le hG hT s _ _))

def phaseTwoTail (hG : GeomInputs.{u}) {T : MarkedTriple.{u}} (hT : T.Valid)
    (A : Principalization.{u}) (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (hcont : PhaseTwoCont T s) :
    MarkedBlowupData (s.proj s.length ≫ T.structMap) (s.ideal s.length) T.mult
      (s.boundary s.length) :=
  BlowupData.toMarkedData
    (MarkedBlowupData.ofMarkedSeq
        (callSeq T (recCall T A) s (phaseTwoIdeal T s) (T.mult * phaseTwoInv T s)
          (topTriple_dim_le hG hT s _ _))).toBlowupData
    (s.proj s.length ≫ T.structMap) (s.ideal s.length) T.mult (s.boundary s.length)
    (isMarked_phaseTwoCall hG hT A s hcont)

@[simp]
theorem phaseTwoTail_length (hG : GeomInputs.{u}) {T : MarkedTriple.{u}} (hT : T.Valid)
    (A : Principalization.{u}) (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (hcont : PhaseTwoCont T s) :
    (phaseTwoTail hG hT A s hcont).length =
      (callSeq T (recCall T A) s (phaseTwoIdeal T s) (T.mult * phaseTwoInv T s)
        (topTriple_dim_le hG hT s _ _)).length :=
  rfl

private theorem coSupport_eq_empty_of_comap_iso {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (e : Y ≅ X) (J : X.IdealSheafData) (c : ℕ)
    (hJ : coSupport (J.comap e.hom) c = ∅) : coSupport J c = ∅ := by
  have hhom : AlgebraicGeometry.Smooth e.hom := inferInstance
  have hinv : AlgebraicGeometry.Smooth e.inv := inferInstance
  have hp : AlgebraicGeometry.Smooth (e.hom ≫ p) := inferInstance
  have hcomp : (J.comap e.hom).comap e.inv = J := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have key := image_coSupport_comap_subset k (e.hom ≫ p) e.inv (J.comap e.hom) c
  rw [hcomp, hJ] at key
  exact Set.image_eq_empty.mp (Set.subset_empty_iff.mp key)

theorem phaseTwoCall_length_pos (hG : GeomInputs.{u}) {n : ℕ} {A B : Principalization.{u}}
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) {T : MarkedTriple.{u}} (hT : T.Valid)
    (hdim : T.dim ≤ n) (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (hcont : PhaseTwoCont T s) :
    0 < (callSeq T (recCall T A) s (phaseTwoIdeal T s) (T.mult * phaseTwoInv T s)
      (topTriple_dim_le hG hT s _ _)).length := by
  have hv : 1 ≤ phaseTwoInv T s := (phaseTwoCont_iff T s).mp hcont
  have hm : 1 ≤ T.mult := hT.one_le_mult
  have hSvalid : (phaseTwoTriple T s).Valid := phaseTwoTriple_valid hG hT s hcont
  have hSdim : (phaseTwoTriple T s).dim ≤ n :=
    le_trans (topTriple_dim_le hG hT s (phaseTwoIdeal T s) (T.mult * phaseTwoInv T s)) hdim
  have hSob : (phaseTwoTriple T s).OrderBounded :=
    (MarkedTriple.orderBounded_iff _).mpr (orderAt_phaseTwoIdeal_le hG hT s hcont)
  have hcall : callSeq T (recCall T A) s (phaseTwoIdeal T s) (T.mult * phaseTwoInv T s)
      (topTriple_dim_le hG hT s (phaseTwoIdeal T s) (T.mult * phaseTwoInv T s)) =
      A (phaseTwoTriple T s) := rfl
  rw [hcall]
  rcases Nat.eq_zero_or_pos (A (phaseTwoTriple T s)).length with h0 | hpos
  · exfalso
    have hcz : CharZero T.base := hT.charZero
    have hsm : AlgebraicGeometry.Smooth (s.proj s.length ≫ T.structMap) := hSvalid.smooth
    have hres := (MarkedBlowupSeq.resolves_iff (A (phaseTwoTriple T s))).mp
      (hspec.resolves (phaseTwoTriple T s) hSvalid hSdim hSob)
    rw [MarkedBlowupSeq.finalIdeal_eq, h0, MarkedBlowupSeq.ideal_zero] at hres
    have hempty : coSupport (phaseTwoIdeal T s) (T.mult * phaseTwoInv T s) = ∅ :=
      coSupport_eq_empty_of_comap_iso (s.proj s.length ≫ T.structMap)
        (A (phaseTwoTriple T s)).isoZero (phaseTwoIdeal T s) (T.mult * phaseTwoInv T s) hres
    have hforall := (coSupport_pow_sup_pow_eq_empty_iff T.base (s.proj s.length ≫ T.structMap)
      (topNonMonomial T s) (s.ideal s.length) hm hv).mp hempty
    obtain ⟨Bd, hBd⟩ := exists_orderAt_topNonMonomial_le hG hT s
    have hlt := maxOrderOnNat_lt_of_forall_lt (topNonMonomial T s) hBd
      (coSupport (s.ideal s.length) T.mult) hv hforall
    have hpi : phaseTwoInv T s =
        maxOrderOnNat (topNonMonomial T s) (coSupport (s.ideal s.length) T.mult) := rfl
    rw [hpi] at hlt
    exact lt_irrefl _ hlt
  · exact hpos

theorem phaseTwoStep_eq_concat (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    {T : MarkedTriple.{u}} (hT : T.Valid) (A : Principalization.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) (hcont : PhaseTwoCont T s) :
    phaseTwoStep hinv T (recCall T A) s =
      s.concat (phaseTwoTail hG hT A s hcont) hinv := by
  exact callStep_eq_concat hinv T (recCall T A) s (phaseTwoIdeal T s)
    (T.mult * phaseTwoInv T s) (topTriple_dim_le hG hT s _ _)
    (isMarked_phaseTwoCall hG hT A s hcont)

private noncomputable def stageNonMonomialMaxOrder {k : Type u} [Field k] (μ : ℕ)
    (D : StageData k) : ℕ :=
  maxOrderOnNat (nonMonomialPart D.boundary D.ideal) (coSupport D.ideal μ)

private theorem stageNonMonomialMaxOrder_transport {k : Type u} [Field k] (μ : ℕ)
    (D : StageData k) {A : Scheme.{u}} (h : A = D.amb) :
    stageNonMonomialMaxOrder μ (D.transport (eqToIso h)) = stageNonMonomialMaxOrder μ D := by
  subst h
  exact congrArg (stageNonMonomialMaxOrder μ) (StageData.transport_refl D)

private noncomputable def phaseTwoRecursiveCallSeq (hG : GeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : T.Valid) (A : Principalization.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) :
    MarkedBlowupSeq (s.proj s.length ≫ T.structMap) (phaseTwoIdeal T s)
      (T.mult * phaseTwoInv T s) (s.boundary s.length) :=
  callSeq T (recCall T A) s (phaseTwoIdeal T s) (T.mult * phaseTwoInv T s)
    (topTriple_dim_le hG hT s _ _)

private theorem phaseTwoTail_ideal_eq (hG : GeomInputs.{u}) {T : MarkedTriple.{u}} (hT : T.Valid)
    (A : Principalization.{u}) (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (hcont : PhaseTwoCont T s) : ∀ i : ℕ,
    (phaseTwoTail hG hT A s hcont).ideal i
      = MarkedBlowupSeq.ctrlTransform (phaseTwoRecursiveCallSeq hG hT A s) (s.ideal s.length)
          T.mult i := by
  intro i
  induction i with
  | zero => rfl
  | succ j ih =>
      rw [MarkedBlowupSeq.ctrlTransform_succ, ← ih]
      rfl

theorem phaseTwoInv_phaseTwoStep_lt (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u}) {n : ℕ}
    {A B : Principalization.{u}} (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    {T : MarkedTriple.{u}} (hT : T.Valid) (hdim : T.dim ≤ n)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) (hcont : PhaseTwoCont T s) :
    phaseTwoInv T (phaseTwoStep hinv T (recCall T A) s) < phaseTwoInv T s := by
  have hs1 : 1 ≤ phaseTwoInv T s := (phaseTwoCont_iff T s).mp hcont
  have ht : 0 < (phaseTwoTail hG hT A s hcont).length :=
    phaseTwoCall_length_pos hG hspec hT hdim s hcont
  have hT2 : (topTriple T s (s.ideal s.length) T.mult).Valid := topTriple_valid hG hT s
  have hsplit := isMonomialSplitting_topNonMonomial hG hT s
  have hord := orderAt_topNonMonomial_le_phaseTwoInv hG hT s
  have r5 : (phaseTwoTail hG hT A s hcont).boundary (phaseTwoTail hG hT A s hcont).length
      = (phaseTwoRecursiveCallSeq hG hT A s).boundary
          (phaseTwoRecursiveCallSeq hG hT A s).length := by
    exact bdry_eq_boundary (phaseTwoRecursiveCallSeq hG hT A s)
      (phaseTwoRecursiveCallSeq hG hT A s).length le_rfl
  have r6 : (phaseTwoTail hG hT A s hcont).ideal (phaseTwoTail hG hT A s hcont).length
      = MarkedBlowupSeq.ctrlTransform (phaseTwoRecursiveCallSeq hG hT A s) (s.ideal s.length)
          T.mult (phaseTwoRecursiveCallSeq hG hT A s).length := by
    exact phaseTwoTail_ideal_eq hG hT A s hcont (phaseTwoTail hG hT A s hcont).length
  have r6' : (phaseTwoTail hG hT A s hcont).ideal (phaseTwoTail hG hT A s hcont).length
      = MarkedBlowupSeq.ctrlTransform (phaseTwoRecursiveCallSeq hG hT A s)
          (topTriple T s (s.ideal s.length) T.mult).ideal
          (topTriple T s (s.ideal s.length) T.mult).mult
          (phaseTwoRecursiveCallSeq hG hT A s).length := by
    exact r6
  have hempty : coSupport ((phaseTwoRecursiveCallSeq hG hT A s).ideal
      (phaseTwoRecursiveCallSeq hG hT A s).length) (T.mult * phaseTwoInv T s) = ∅ := by
    have hres := hspec.resolves (phaseTwoTriple T s) (phaseTwoTriple_valid hG hT s hcont)
      (le_trans (topTriple_dim_le hG hT s (phaseTwoIdeal T s) (T.mult * phaseTwoInv T s)) hdim)
      ((MarkedTriple.orderBounded_iff _).mpr (orderAt_phaseTwoIdeal_le hG hT s hcont))
    have h2 := (MarkedBlowupSeq.resolves_iff _).mp hres
    rw [MarkedBlowupSeq.finalIdeal_eq] at h2
    exact h2
  have hlt0 := orderAt_ctrlNonMon_final_lt hG hT2 hsplit hs1 hord
    (phaseTwoRecursiveCallSeq hG hT A s) hempty
  have hlt : ∀ x ∈ coSupport (MarkedBlowupSeq.ctrlTransform (phaseTwoRecursiveCallSeq hG hT A s)
        (s.ideal s.length) T.mult (phaseTwoRecursiveCallSeq hG hT A s).length) T.mult,
      orderAt (MarkedBlowupSeq.ctrlNonMon (phaseTwoRecursiveCallSeq hG hT A s)
        (topNonMonomial T s) (phaseTwoInv T s)
        (phaseTwoRecursiveCallSeq hG hT A s).length) x
        < ((phaseTwoInv T s : ℕ) : ℕ∞) := by
    exact hlt0
  have hsp := (phaseTwoSplitting_level hG hT2 hsplit hs1 hord (phaseTwoRecursiveCallSeq hG hT A s)
    (phaseTwoRecursiveCallSeq hG hT A s).length le_rfl).2.1
  have hsp' : IsMonomialSplitting
      ((phaseTwoTail hG hT A s hcont).boundary (phaseTwoTail hG hT A s hcont).length)
      ((phaseTwoTail hG hT A s hcont).ideal (phaseTwoTail hG hT A s hcont).length)
      (MarkedBlowupSeq.ctrlMon (phaseTwoRecursiveCallSeq hG hT A s)
        (monomialPart (s.boundary s.length) (s.ideal s.length)) T.mult (phaseTwoInv T s)
        (phaseTwoRecursiveCallSeq hG hT A s).length)
      (MarkedBlowupSeq.ctrlNonMon (phaseTwoRecursiveCallSeq hG hT A s) (topNonMonomial T s)
        (phaseTwoInv T s) (phaseTwoRecursiveCallSeq hG hT A s).length) := by
    rw [r5, r6']
    exact hsp
  have hT' := topTriple_valid hG hT2 (phaseTwoTail hG hT A s hcont)
  have hNM0 := hG.nonMonomialPart_eq _ hT' _ _ hsp'
  have hNM : nonMonomialPart
      ((phaseTwoTail hG hT A s hcont).boundary (phaseTwoTail hG hT A s hcont).length)
      ((phaseTwoTail hG hT A s hcont).ideal (phaseTwoTail hG hT A s hcont).length)
      = MarkedBlowupSeq.ctrlNonMon (phaseTwoRecursiveCallSeq hG hT A s) (topNonMonomial T s)
          (phaseTwoInv T s) (phaseTwoRecursiveCallSeq hG hT A s).length := by
    exact hNM0
  obtain ⟨Bd, hBd⟩ := exists_orderAt_topNonMonomial_le hG hT2 (phaseTwoTail hG hT A s hcont)
  have hBd3 : ∀ x : ↥((phaseTwoRecursiveCallSeq hG hT A s).obj
        (phaseTwoRecursiveCallSeq hG hT A s).length),
      orderAt (MarkedBlowupSeq.ctrlNonMon (phaseTwoRecursiveCallSeq hG hT A s)
        (topNonMonomial T s) (phaseTwoInv T s)
        (phaseTwoRecursiveCallSeq hG hT A s).length) x ≤ (Bd : ℕ∞) := by
    intro x
    have h0 : orderAt (nonMonomialPart
        ((phaseTwoTail hG hT A s hcont).boundary (phaseTwoTail hG hT A s hcont).length)
        ((phaseTwoTail hG hT A s hcont).ideal (phaseTwoTail hG hT A s hcont).length)) x
          ≤ (Bd : ℕ∞) := hBd x
    rw [hNM] at h0
    exact h0
  have key : phaseTwoInv T (s.concat (phaseTwoTail hG hT A s hcont) hinv)
      = stageNonMonomialMaxOrder T.mult
        ((phaseTwoTail hG hT A s hcont).stage (phaseTwoTail hG hT A s hcont).length) := by
    have h1 : phaseTwoInv T (s.concat (phaseTwoTail hG hT A s hcont) hinv)
        = stageNonMonomialMaxOrder T.mult ((s.concat (phaseTwoTail hG hT A s hcont) hinv).stage
            (s.concat (phaseTwoTail hG hT A s hcont) hinv).length) := rfl
    rw [h1, MarkedBlowupData.concat_stage_top s (phaseTwoTail hG hT A s hcont) hinv ht]
    exact stageNonMonomialMaxOrder_transport T.mult
      ((phaseTwoTail hG hT A s hcont).stage (phaseTwoTail hG hT A s hcont).length) _
  rw [phaseTwoStep_eq_concat hG hinv hT A s hcont, key]
  show maxOrderOnNat (nonMonomialPart
      ((phaseTwoTail hG hT A s hcont).boundary (phaseTwoTail hG hT A s hcont).length)
      ((phaseTwoTail hG hT A s hcont).ideal (phaseTwoTail hG hT A s hcont).length))
      (coSupport ((phaseTwoTail hG hT A s hcont).ideal (phaseTwoTail hG hT A s hcont).length)
        T.mult) < phaseTwoInv T s
  rw [hNM, r6]
  exact maxOrderOnNat_lt_of_forall_lt _ hBd3 _ hs1 hlt

private theorem support_comap_nonempty {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : Y.IdealSheafData) (h : (J.support : Set ↥Y).Nonempty) :
    ((J.comap e.hom).support : Set ↥X).Nonempty := by
  obtain ⟨y, hy⟩ := h
  refine ⟨e.inv y, ?_⟩
  have hy2 : e.hom (e.inv y) ∈ J.support := by
    rw [Scheme.inv_hom_apply]
    exact hy
  exact (mem_comap_support_iff_base_mem_support e.hom J (e.inv y)).mpr hy2

private theorem isoInvariantStage_goodStage_of_two_le {k : Type u} [Field k] {μ : ℕ}
    (hμ : 2 ≤ μ) : IsoInvariantStage (fun D : StageData.{u} k => GoodStage μ D) := by
  intro D A e hD
  exact ⟨support_comap_nonempty e D.center hD.center_nonempty,
    PrincCert.of_two_le _ _ _ _ _ _ hμ⟩

theorem goodStage_phaseTwoStep (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u}) {n : ℕ}
    {A B : Principalization.{u}} (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    {T : MarkedTriple.{u}} (hT : T.Valid) (hdim : T.dim ≤ n)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) (hcont : PhaseTwoCont T s)
    (hm : 2 ≤ T.mult) (hs : ∀ i < s.length, GoodStage T.mult (s.stage i)) (i : ℕ)
    (hi : i < (phaseTwoStep hinv T (recCall T A) s).length) :
    GoodStage T.mult ((phaseTwoStep hinv T (recCall T A) s).stage i) := by
  have hval : (phaseTwoTriple T s).Valid := phaseTwoTriple_valid hG hT s hcont
  have hd : (phaseTwoTriple T s).dim ≤ n :=
    le_trans (topTriple_dim_le hG hT s (phaseTwoIdeal T s) (T.mult * phaseTwoInv T s)) hdim
  have hob : (phaseTwoTriple T s).OrderBounded :=
    (MarkedTriple.orderBounded_iff (phaseTwoTriple T s)).mpr
      (orderAt_phaseTwoIdeal_le hG hT s hcont)
  have ht : ∀ j < (phaseTwoTail hG hT A s hcont).length,
      GoodStage T.mult ((phaseTwoTail hG hT A s hcont).stage j) := by
    intro j hj
    exact ⟨hspec.center_nonempty (phaseTwoTriple T s) hval hd hob j hj,
      PrincCert.of_two_le _ _ _ _ _ _ hm⟩
  rw [phaseTwoStep_eq_concat hG hinv hT A s hcont] at hi ⊢
  exact MarkedBlowupData.concat_stage_of_forall s (phaseTwoTail hG hT A s hcont) hinv
    (fun D => GoodStage T.mult D) (isoInvariantStage_goodStage_of_two_le hm) hs ht i hi

end Round

section Loop

theorem phaseTwoCont_of_phaseTwoCont_phaseTwoLoop (hinv : IsoInvariance.{u})
    (T : MarkedTriple.{u}) (rc : (S : MarkedTriple.{u}) → S.dim ≤ T.dim → S.Seq)
    (s₀ : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) (f : ℕ)
    (h : PhaseTwoCont T (phaseTwoLoop hinv T rc s₀ f)) : PhaseTwoCont T s₀ := by
  revert h
  induction f with
  | zero =>
      intro h
      rwa [phaseTwoLoop_zero] at h
  | succ n ih =>
      intro h
      by_cases hc : PhaseTwoCont T (phaseTwoLoop hinv T rc s₀ n)
      · exact ih hc
      · rw [phaseTwoLoop_succ_of_not_cont hinv T rc s₀ n hc] at h
        exact ih h

theorem two_le_mult_of_phaseTwoCont_phaseOne (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    {n : ℕ} {A B : Principalization.{u}} (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    {T : MarkedTriple.{u}} (hT : T.Valid) (hdim : T.dim ≤ n)
    (hcont : PhaseTwoCont T (phaseOne hinv T (recCall T A))) : 2 ≤ T.mult := by
  have hv : 1 ≤ phaseTwoInv T (phaseOne hinv T (recCall T A)) :=
    (phaseTwoCont_iff T (phaseOne hinv T (recCall T A))).mp hcont
  obtain ⟨Bd, hBd⟩ := exists_orderAt_topNonMonomial_le hG hT (phaseOne hinv T (recCall T A))
  have hlt : maxOrderOnNat (topNonMonomial T (phaseOne hinv T (recCall T A)))
      (coSupport ((phaseOne hinv T (recCall T A)).ideal
        (phaseOne hinv T (recCall T A)).length) T.mult) < T.mult :=
    maxOrderOnNat_lt_of_forall_lt (topNonMonomial T (phaseOne hinv T (recCall T A))) hBd
      (coSupport ((phaseOne hinv T (recCall T A)).ideal
        (phaseOne hinv T (recCall T A)).length) T.mult) hT.one_le_mult
      (fun x _ => orderAt_topNonMonomial_phaseOne_lt hG hinv hspec hT hdim x)
  have hpi : phaseTwoInv T (phaseOne hinv T (recCall T A)) =
      maxOrderOnNat (topNonMonomial T (phaseOne hinv T (recCall T A)))
        (coSupport ((phaseOne hinv T (recCall T A)).ideal
          (phaseOne hinv T (recCall T A)).length) T.mult) := rfl
  rw [← hpi] at hlt
  omega

theorem phaseTwoInv_phaseTwoLoop_add_le (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u}) {n : ℕ}
    {A B : Principalization.{u}} (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    {T : MarkedTriple.{u}} (hT : T.Valid) (hdim : T.dim ≤ n)
    (s₀ : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) (f : ℕ)
    (h : PhaseTwoCont T (phaseTwoLoop hinv T (recCall T A) s₀ f)) :
    phaseTwoInv T (phaseTwoLoop hinv T (recCall T A) s₀ f) + f ≤ phaseTwoInv T s₀ := by
  revert h
  induction f with
  | zero =>
      intro h
      rw [phaseTwoLoop_zero]
      omega
  | succ m ih =>
      intro h
      by_cases hc : PhaseTwoCont T (phaseTwoLoop hinv T (recCall T A) s₀ m)
      · have hstep := phaseTwoLoop_succ_of_cont hinv T (recCall T A) s₀ m hc
        have hlt : phaseTwoInv T (phaseTwoLoop hinv T (recCall T A) s₀ (m + 1)) <
            phaseTwoInv T (phaseTwoLoop hinv T (recCall T A) s₀ m) := by
          rw [hstep]
          exact phaseTwoInv_phaseTwoStep_lt hG hinv hspec hT hdim
            (phaseTwoLoop hinv T (recCall T A) s₀ m) hc
        have hih := ih hc
        omega
      · exfalso
        rw [phaseTwoLoop_succ_of_not_cont hinv T (recCall T A) s₀ m hc] at h
        exact hc h

theorem goodStage_phaseTwoLoop (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u}) {n : ℕ}
    {A B : Principalization.{u}} (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    {T : MarkedTriple.{u}} (hT : T.Valid) (hdim : T.dim ≤ n) (f : ℕ) (i : ℕ)
    (hi : i <
      (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) f).length) :
    GoodStage T.mult
      ((phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) f).stage i) := by
  revert i
  induction f with
  | zero =>
      intro i hi
      rw [phaseTwoLoop_zero] at hi ⊢
      exact goodStage_phaseOne hG hinv hspec hT hdim i hi
  | succ m ih =>
      intro i hi
      by_cases hc : PhaseTwoCont T
          (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) m)
      · have hcont0 : PhaseTwoCont T (phaseOne hinv T (recCall T A)) :=
          phaseTwoCont_of_phaseTwoCont_phaseTwoLoop hinv T (recCall T A)
            (phaseOne hinv T (recCall T A)) m hc
        have hm : 2 ≤ T.mult :=
          two_le_mult_of_phaseTwoCont_phaseOne hG hinv hspec hT hdim hcont0
        rw [phaseTwoLoop_succ_of_cont hinv T (recCall T A)
          (phaseOne hinv T (recCall T A)) m hc] at hi ⊢
        exact goodStage_phaseTwoStep hG hinv hspec hT hdim
          (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) m) hc hm
          (fun j hj => ih j hj) i hi
      · rw [phaseTwoLoop_succ_of_not_cont hinv T (recCall T A)
          (phaseOne hinv T (recCall T A)) m hc] at hi ⊢
        exact ih i hi

theorem not_phaseTwoCont_phaseTwo (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u}) {n : ℕ}
    {A B : Principalization.{u}} (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    {T : MarkedTriple.{u}} (hT : T.Valid) (hdim : T.dim ≤ n) :
    ¬ PhaseTwoCont T (phaseTwo hinv T (recCall T A)) := by
  intro h
  rw [phaseTwo_eq hinv T (recCall T A)] at h
  have hle := phaseTwoInv_phaseTwoLoop_add_le hG hinv hspec hT hdim
    (phaseOne hinv T (recCall T A)) (phaseTwoInv T (phaseOne hinv T (recCall T A)) + 1) h
  omega

theorem goodStage_phaseTwo (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u}) {n : ℕ}
    {A B : Principalization.{u}} (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    {T : MarkedTriple.{u}} (hT : T.Valid) (hdim : T.dim ≤ n) (i : ℕ)
    (hi : i < (phaseTwo hinv T (recCall T A)).length) :
    GoodStage T.mult ((phaseTwo hinv T (recCall T A)).stage i) := by
  rw [phaseTwo_eq hinv T (recCall T A)] at hi ⊢
  exact goodStage_phaseTwoLoop hG hinv hspec hT hdim
    (phaseTwoInv T (phaseOne hinv T (recCall T A)) + 1) i hi

theorem orderAt_topNonMonomial_phaseTwo_eq_zero (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    {n : ℕ} {A B : Principalization.{u}} (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    {T : MarkedTriple.{u}} (hT : T.Valid) (hdim : T.dim ≤ n) :
    ∀ x ∈ coSupport ((phaseTwo hinv T (recCall T A)).ideal
        (phaseTwo hinv T (recCall T A)).length) T.mult,
      orderAt (topNonMonomial T (phaseTwo hinv T (recCall T A))) x = 0 := by
  have hnc := not_phaseTwoCont_phaseTwo hG hinv hspec hT hdim
  have hzero : phaseTwoInv T (phaseTwo hinv T (recCall T A)) = 0 := by
    by_contra hne
    exact hnc ((phaseTwoCont_iff T (phaseTwo hinv T (recCall T A))).mpr
      (Nat.one_le_iff_ne_zero.mpr hne))
  obtain ⟨Bd, hBd⟩ := exists_orderAt_topNonMonomial_le hG hT (phaseTwo hinv T (recCall T A))
  have hpi : phaseTwoInv T (phaseTwo hinv T (recCall T A)) =
      maxOrderOnNat (topNonMonomial T (phaseTwo hinv T (recCall T A)))
        (coSupport ((phaseTwo hinv T (recCall T A)).ideal
          (phaseTwo hinv T (recCall T A)).length) T.mult) := rfl
  rw [hpi] at hzero
  exact (maxOrderOnNat_eq_zero_iff (topNonMonomial T (phaseTwo hinv T (recCall T A))) hBd
    (coSupport ((phaseTwo hinv T (recCall T A)).ideal
      (phaseTwo hinv T (recCall T A)).length) T.mult)).mp hzero

private theorem foldr_ofFn_mul_eq_prod {X : Scheme.{u}} (m : ℕ)
    (g : Fin m → X.IdealSheafData) :
    (List.ofFn g).foldr (· * ·) ⊤ = ∏ i, g i := by
  induction m with
  | zero =>
      have h1 : List.ofFn g = [] := by simp
      rw [h1, List.foldr_nil, Fin.prod_univ_zero]
      exact Scheme.IdealSheafData.one_eq_top.symm
  | succ p ih =>
      rw [List.ofFn_succ, List.foldr_cons, ih, Fin.prod_univ_succ]

theorem isLocallyMonomialTriple_topTriple_phaseTwo (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    {n : ℕ} {A B : Principalization.{u}} (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    {T : MarkedTriple.{u}} (hT : T.Valid) (hdim : T.dim ≤ n) :
    MonomialStep.IsLocallyMonomialTriple
      (topTriple T (phaseTwo hinv T (recCall T A))
        ((phaseTwo hinv T (recCall T A)).ideal (phaseTwo hinv T (recCall T A)).length) T.mult) := by
  refine ⟨topTriple_valid hG hT (phaseTwo hinv T (recCall T A)), ?_⟩
  intro x hx
  have hx' : x ∈ coSupport ((phaseTwo hinv T (recCall T A)).ideal
      (phaseTwo hinv T (recCall T A)).length) T.mult := hx
  have hzero := orderAt_topNonMonomial_phaseTwo_eq_zero hG hinv hspec hT hdim x hx'
  obtain ⟨U, e, hxU, hU⟩ :=
    (isMonomialSplitting_topNonMonomial hG hT
      (phaseTwo hinv T (recCall T A))).exists_monomial_of_orderAt_eq_zero hzero
  exact ⟨U, hxU, e, hU.trans (foldr_ofFn_mul_eq_prod _ _).symm⟩

end Loop

end Hironaka

end
