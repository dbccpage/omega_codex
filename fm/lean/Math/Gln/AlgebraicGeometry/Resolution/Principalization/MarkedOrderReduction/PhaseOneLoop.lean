import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.CertIsoChart
import Gln.AlgebraicGeometry.Resolution.Principalization.Certificates
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.GeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.MaxOrderArith
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.MonomialSplitCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReductionSteps
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PhaseOneSplitting
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.StageData
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.StageGood
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialSplit
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ComponentsAlongSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.OneStep
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqLevels
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

section Transport

theorem list_map_comap_id (B : Scheme.{u}) (E : List B.IdealSheafData) :
    List.map (fun D : B.IdealSheafData => D.comap (𝟙 B)) E = E := by
  have h : ∀ D : B.IdealSheafData, D.comap (𝟙 B) = D := fun D => by simp
  induction E with
  | nil => rfl
  | cons D E ih => rw [List.map_cons, h D, ih]

theorem coSupport_comap_eqToHom {A B : Scheme.{u}} (h : A = B) (J : B.IdealSheafData) (c : ℕ) :
    coSupport (J.comap (eqToHom h)) c = (eqToHom h).base ⁻¹' coSupport J c := by
  subst h
  simp

theorem valid_congr {k : Type u} [Field k] {A : Scheme.{u}}
    {p q : A ⟶ Spec (CommRingCat.of k)} {I J : A.IdealSheafData} {m n : ℕ}
    {E F : List A.IdealSheafData} (hp : p = q) (hI : I = J) (hm : m = n) (hE : E = F)
    (h : (MarkedTriple.mk k A p I m E).Valid) :
    (MarkedTriple.mk k A q J n F).Valid := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem bdry_eq_boundary {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSeq p I m E) (i : ℕ) (hi : i ≤ s.length) :
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData.bdry E i = s.boundary i := by
  revert hi
  induction i with
  | zero =>
      intro _
      rw [BlowupData.bdry_zero]
      exact s.boundary_zero.symm
  | succ i ih =>
      intro hi
      have hlt : i < s.length := hi
      rw [BlowupData.bdry_succ, ih (Nat.le_of_lt hlt)]
      exact (s.boundary_succ i hlt).symm

end Transport

section TopFacts

abbrev recCall (T : MarkedTriple.{u}) (A : Principalization.{u}) :
    (S : MarkedTriple.{u}) → S.dim ≤ T.dim → S.Seq :=
  fun S _ => A S

private theorem quasiCompact_of_isNoetherian {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : AlgebraicGeometry.IsNoetherian X) : AlgebraicGeometry.QuasiCompact f := by
  have := h
  infer_instance

private theorem locallyOfFiniteType_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : AlgebraicGeometry.Smooth f) : AlgebraicGeometry.LocallyOfFiniteType f := by
  have := h
  infer_instance

theorem topTriple_valid (_hG : GeomInputs.{u}) {T : MarkedTriple.{u}} (hT : T.Valid)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) :
    (topTriple T s (s.ideal s.length) T.mult).Valid := by
  have hlen : s.length ≤ s.toMarkedSeq.length :=
    le_of_eq (MarkedBlowupData.toMarkedSeq_length s).symm
  have hsm : Smooth (s.proj s.length ≫ T.structMap) := by
    have h := MarkedBlowupSeq.smooth_stageMap effectiveCartierNoComponent hT s.toMarkedSeq
      s.length hlen
    rwa [MarkedBlowupData.toMarkedSeq_stageMap] at h
  have hnz : NonzeroOnComponents (s.ideal s.length) := by
    have h := MarkedBlowupSeq.nonzeroOnComponents_ideal effectiveCartierNoComponent hT
      s.toMarkedSeq s.length hlen
    rwa [MarkedBlowupData.toMarkedSeq_ideal] at h
  have hsnc : CoordinatesDef2 (s.proj s.length ≫ T.structMap) (s.boundary s.length) := by
    have h := MarkedBlowupSeq.seq_lemma7 effectiveCartierNoComponent hT s.toMarkedSeq
      s.length hlen
    rwa [MarkedBlowupData.toMarkedSeq_stageMap, MarkedBlowupData.toMarkedSeq_boundary] at h
  have hno : AlgebraicGeometry.IsNoetherian (s.obj s.length) := by
    have h := MarkedBlowupSeq.isNoetherian_obj effectiveCartierNoComponent hT s.toMarkedSeq
      s.length hlen
    rwa [MarkedBlowupData.toMarkedSeq_obj] at h
  exact ⟨hT.charZero, locallyOfFiniteType_of_smooth _ hsm, hnz, hT.one_le_mult,
    quasiCompact_of_isNoetherian _ hno, hsm, hsnc⟩

theorem topTriple_dim_le (hG : GeomInputs.{u}) {T : MarkedTriple.{u}} (hT : T.Valid)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    (topTriple T s J μ).dim ≤ T.dim := by
  rw [topTriple_dim]
  have hlen : s.length ≤ s.toMarkedSeq.length :=
    le_of_eq (MarkedBlowupData.toMarkedSeq_length s).symm
  have h := hG.monomialInputs.level_schemeDim_le T hT s.toMarkedSeq s.length hlen
  rwa [MarkedBlowupData.toMarkedSeq_obj] at h

theorem isMonomialSplitting_topNonMonomial (hG : GeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : T.Valid) (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) :
    IsMonomialSplitting (s.boundary s.length) (s.ideal s.length)
      (monomialPart (s.boundary s.length) (s.ideal s.length)) (topNonMonomial T s) := by
  have h := hG.isMonomialSplitting_parts (topTriple T s (s.ideal s.length) T.mult)
    (topTriple_valid hG hT s)
  exact h

theorem exists_orderAt_topNonMonomial_le (hG : GeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : T.Valid) (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) :
    ∃ B : ℕ, ∀ x : ↥(s.obj s.length), orderAt (topNonMonomial T s) x ≤ (B : ℕ∞) := by
  have hv := topTriple_valid hG hT s
  have hnz : NonzeroOnComponents (s.ideal s.length) := hv.nonzeroOnComponents
  have hsplit := isMonomialSplitting_topNonMonomial hG hT s
  have hnz' : NonzeroOnComponents (topNonMonomial T s) :=
    hsplit.nonzeroOnComponents_nonMonomial hnz
  exact hG.monomialInputs.orderAt_bounded (topTriple T s (s.ideal s.length) T.mult) hv
    (topNonMonomial T s) hnz'

theorem orderAt_topNonMonomial_le_phaseOneInv (hG : GeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : T.Valid) (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (x : ↥(s.obj s.length)) :
    orderAt (topNonMonomial T s) x ≤ ((phaseOneInv T s : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ := exists_orderAt_topNonMonomial_le hG hT s
  have h : phaseOneInv T s = maxOrderNat (topNonMonomial T s) := rfl
  rw [h]
  exact orderAt_le_maxOrderNat (topNonMonomial T s) hB x

abbrev phaseOneTriple (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) : MarkedTriple.{u} :=
  topTriple T s (topNonMonomial T s) (phaseOneInv T s)

theorem phaseOneTriple_valid (hG : GeomInputs.{u}) {T : MarkedTriple.{u}} (hT : T.Valid)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) (hcont : PhaseOneCont T s) :
    (phaseOneTriple T s).Valid := by
  have hbase : (topTriple T s (s.ideal s.length) T.mult).Valid := topTriple_valid hG hT s
  have hsplit : IsMonomialSplitting (s.boundary s.length) (s.ideal s.length)
      (monomialPart (s.boundary s.length) (s.ideal s.length)) (topNonMonomial T s) :=
    isMonomialSplitting_topNonMonomial hG hT s
  have hnz0 : NonzeroOnComponents (s.ideal s.length) := hbase.nonzeroOnComponents
  have hnz : NonzeroOnComponents (topNonMonomial T s) :=
    hsplit.nonzeroOnComponents_nonMonomial hnz0
  have hmult : 1 ≤ phaseOneInv T s :=
    le_trans hT.one_le_mult ((phaseOneCont_iff T s).1 hcont).1
  exact ⟨hbase.charZero, hbase.locallyOfFiniteType, hnz, hmult, hbase.quasiCompact, hbase.smooth,
    hbase.snc⟩

end TopFacts

section Round

theorem isMarked_phaseOneCall (hG : GeomInputs.{u}) {n : ℕ} {A B : Principalization.{u}}
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) {T : MarkedTriple.{u}} (hT : T.Valid)
    (hdim : T.dim ≤ n) (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (hcont : PhaseOneCont T s) :
    (MarkedBlowupData.ofMarkedSeq
          (callSeq T (recCall T A) s (topNonMonomial T s) (phaseOneInv T s)
            (topTriple_dim_le hG hT s _ _))).toBlowupData.IsMarked
      (s.proj s.length ≫ T.structMap) (s.ideal s.length) T.mult (s.boundary s.length) := by
  have hμ : T.mult ≤ phaseOneInv T s := ((phaseOneCont_iff T s).1 hcont).1
  have hTop : (topTriple T s (s.ideal s.length) T.mult).Valid := topTriple_valid hG hT s
  have haux : (phaseOneTriple T s).Valid := phaseOneTriple_valid hG hT s hcont
  have hsplit : IsMonomialSplitting (s.boundary s.length) (s.ideal s.length)
      (monomialPart (s.boundary s.length) (s.ideal s.length)) (topNonMonomial T s) :=
    isMonomialSplitting_topNonMonomial hG hT s
  have hdim' : (phaseOneTriple T s).dim ≤ n :=
    le_trans (topTriple_dim_le hG hT s (topNonMonomial T s) (phaseOneInv T s)) hdim
  have hob : (phaseOneTriple T s).OrderBounded :=
    (MarkedTriple.orderBounded_iff (phaseOneTriple T s)).2 fun x =>
      orderAt_topNonMonomial_le_phaseOneInv hG hT s x
  have hord := hspec.order_le (phaseOneTriple T s) haux hdim' hob
  exact isMarked_toBlowupData_ofMarkedSeq hG hTop hsplit hμ
    (callSeq T (recCall T A) s (topNonMonomial T s) (phaseOneInv T s)
      (topTriple_dim_le hG hT s (topNonMonomial T s) (phaseOneInv T s))) hord

def phaseOneTail (hG : GeomInputs.{u}) {n : ℕ} {A B : Principalization.{u}}
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) {T : MarkedTriple.{u}} (hT : T.Valid)
    (hdim : T.dim ≤ n) (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (hcont : PhaseOneCont T s) :
    MarkedBlowupData (s.proj s.length ≫ T.structMap) (s.ideal s.length) T.mult
      (s.boundary s.length) :=
  BlowupData.toMarkedData
    (MarkedBlowupData.ofMarkedSeq
        (callSeq T (recCall T A) s (topNonMonomial T s) (phaseOneInv T s)
          (topTriple_dim_le hG hT s _ _))).toBlowupData
    (s.proj s.length ≫ T.structMap) (s.ideal s.length) T.mult (s.boundary s.length)
    (isMarked_phaseOneCall hG hspec hT hdim s hcont)

@[simp]
theorem phaseOneTail_length (hG : GeomInputs.{u}) {n : ℕ} {A B : Principalization.{u}}
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) {T : MarkedTriple.{u}} (hT : T.Valid)
    (hdim : T.dim ≤ n) (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (hcont : PhaseOneCont T s) :
    (phaseOneTail hG hspec hT hdim s hcont).length =
      (callSeq T (recCall T A) s (topNonMonomial T s) (phaseOneInv T s)
        (topTriple_dim_le hG hT s _ _)).length := by
  exact MarkedBlowupData.ofMarkedSeq_length
    (callSeq T (recCall T A) s (topNonMonomial T s) (phaseOneInv T s)
      (topTriple_dim_le hG hT s _ _))

private theorem coSupport_comap_iso_nonempty {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    (hp : AlgebraicGeometry.Smooth p) (e : Y ≅ X) (N : X.IdealSheafData) (c : ℕ)
    (hne : (coSupport N c).Nonempty) :
    (coSupport (N.comap e.hom) c).Nonempty := by
  have := hp
  have : AlgebraicGeometry.Smooth e.inv := inferInstance
  obtain ⟨x, hx⟩ := hne
  have hcomp : (N.comap e.hom).comap e.inv = N := by
    rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id]
    simp
  have hsub := image_coSupport_comap_subset k p e.inv (N.comap e.hom) c
  rw [hcomp] at hsub
  exact ⟨_, hsub (Set.mem_image_of_mem _ hx)⟩

theorem phaseOneCall_length_pos (hG : GeomInputs.{u}) {n : ℕ} {A B : Principalization.{u}}
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) {T : MarkedTriple.{u}} (hT : T.Valid)
    (hdim : T.dim ≤ n) (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (hcont : PhaseOneCont T s) :
    0 < (callSeq T (recCall T A) s (topNonMonomial T s) (phaseOneInv T s)
      (topTriple_dim_le hG hT s _ _)).length := by
  have haux : (phaseOneTriple T s).Valid := phaseOneTriple_valid hG hT s hcont
  have hdim' : (phaseOneTriple T s).dim ≤ n :=
    le_trans (topTriple_dim_le hG hT s (topNonMonomial T s) (phaseOneInv T s)) hdim
  have hob : (phaseOneTriple T s).OrderBounded :=
    (MarkedTriple.orderBounded_iff (phaseOneTriple T s)).2 fun x =>
      orderAt_topNonMonomial_le_phaseOneInv hG hT s x
  have key : 0 < (A (phaseOneTriple T s)).length := by
    by_contra hzero
    have hlen : (A (phaseOneTriple T s)).length = 0 := by omega
    have hres := hspec.resolves (phaseOneTriple T s) haux hdim' hob
    rw [MarkedBlowupSeq.resolves_iff] at hres
    rw [MarkedBlowupSeq.finalIdeal_eq] at hres
    rw [hlen] at hres
    rw [MarkedBlowupSeq.ideal_zero] at hres
    have := haux.charZero
    have hsm0 : AlgebraicGeometry.Smooth ((A (phaseOneTriple T s)).stageMap 0) :=
      MarkedBlowupSeq.smooth_stageMap effectiveCartierNoComponent haux
        (A (phaseOneTriple T s)) 0 (Nat.zero_le _)
    have hne : (coSupport ((phaseOneTriple T s).ideal.comap
        (A (phaseOneTriple T s)).isoZero.hom) (phaseOneTriple T s).mult).Nonempty :=
      coSupport_comap_iso_nonempty ((A (phaseOneTriple T s)).stageMap 0) hsm0
        (A (phaseOneTriple T s)).isoZero (phaseOneTriple T s).ideal
        (phaseOneTriple T s).mult (((phaseOneCont_iff T s).1 hcont).2)
    exact absurd hres (Set.nonempty_iff_ne_empty.mp hne)
  exact key

theorem phaseOneStep_eq_concat (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u}) {n : ℕ}
    {A B : Principalization.{u}} (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    {T : MarkedTriple.{u}} (hT : T.Valid) (hdim : T.dim ≤ n)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) (hcont : PhaseOneCont T s) :
    phaseOneStep hinv T (recCall T A) s =
      s.concat (phaseOneTail hG hspec hT hdim s hcont) hinv := by
  have h := callStep_eq_concat hinv T (recCall T A) s (topNonMonomial T s) (phaseOneInv T s)
    (topTriple_dim_le hG hT s (topNonMonomial T s) (phaseOneInv T s))
    (isMarked_phaseOneCall hG hspec hT hdim s hcont)
  exact h

private theorem nonMonomialPart_comap_eqToHom {A B : Scheme.{u}} (hAB : A = B)
    (F : List B.IdealSheafData) (J : B.IdealSheafData) :
    nonMonomialPart (List.map (fun D : B.IdealSheafData => D.comap (eqToHom hAB)) F)
        (J.comap (eqToHom hAB)) = (nonMonomialPart F J).comap (eqToHom hAB) := by
  subst hAB
  simp only [eqToHom_refl]
  rw [list_map_comap_id]
  simp

theorem topNonMonomial_concat (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (t : MarkedBlowupData (s.proj s.length ≫ T.structMap) (s.ideal s.length) T.mult
      (s.boundary s.length))
    (ht : 0 < t.length)
    (h : (s.concat t hinv).obj (s.concat t hinv).length = t.obj t.length) :
    topNonMonomial T (s.concat t hinv) =
      (nonMonomialPart (t.boundary t.length) (t.ideal t.length)).comap (eqToHom h) := by
  have key : ∀ D : StageData.{u} T.base,
      D = (s.concat t hinv).stage (s.concat t hinv).length →
      ∀ hh : D.amb = t.obj t.length,
        nonMonomialPart D.boundary D.ideal =
          (nonMonomialPart (t.boundary t.length) (t.ideal t.length)).comap (eqToHom hh) := by
    intro D hD
    subst hD
    rw [MarkedBlowupData.concat_stage_top s t hinv ht]
    intro hh
    simp only [StageData.transport_ideal, StageData.transport_boundary]
    exact nonMonomialPart_comap_eqToHom hh (t.boundary t.length) (t.ideal t.length)
  exact key ((s.concat t hinv).stage (s.concat t hinv).length) rfl h

private def stageNonMonomialOrder {k : Type u} [Field k] (D : StageData.{u} k) : ℕ :=
  maxOrderNat (nonMonomialPart D.boundary D.ideal)

private theorem stageNonMonomialOrder_transport {k : Type u} [Field k] (D : StageData.{u} k)
    {Y : Scheme.{u}} (hY : Y = D.amb) :
    stageNonMonomialOrder (D.transport (eqToIso hY)) = stageNonMonomialOrder D := by
  subst hY
  rw [eqToIso_refl, StageData.transport_refl]

private theorem isMonomialSplitting_of_boundary_ideal_eq {X : Scheme.{u}}
    {E F : List X.IdealSheafData} {I J M N : X.IdealSheafData} (hE : E = F) (hI : I = J)
    (h : IsMonomialSplitting F J M N) : IsMonomialSplitting E I M N := by
  subst hE
  subst hI
  exact h

private theorem ctrlIdeal_toBlowupData_ofMarkedSeq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSeq p I m E) (J : X.IdealSheafData) (c : ℕ) (i : ℕ) :
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ctrlIdeal J c i
      = MarkedBlowupSeq.ctrlTransform s J c i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      exact congrArg
        (fun Z : (s.obj i).IdealSheafData =>
          twist (Z.comap (s.blowupMap i)) (s.exceptional i) c) ih

private theorem phaseOneTail_length_pos (hG : GeomInputs.{u}) {n : ℕ} {A B : Principalization.{u}}
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) {T : MarkedTriple.{u}} (hT : T.Valid)
    (hdim : T.dim ≤ n) (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (hcont : PhaseOneCont T s) :
    0 < (phaseOneTail hG hspec hT hdim s hcont).length := by
  rw [phaseOneTail_length hG hspec hT hdim s hcont]
  exact phaseOneCall_length_pos hG hspec hT hdim s hcont

private theorem phaseOneTail_boundary_top (hG : GeomInputs.{u}) {n : ℕ}
    {A B : Principalization.{u}}
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) {T : MarkedTriple.{u}} (hT : T.Valid)
    (hdim : T.dim ≤ n) (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (hcont : PhaseOneCont T s) :
    (phaseOneTail hG hspec hT hdim s hcont).boundary
        (phaseOneTail hG hspec hT hdim s hcont).length
      = (A (phaseOneTriple T s)).boundary (A (phaseOneTriple T s)).length :=
  bdry_eq_boundary (A (phaseOneTriple T s)) (A (phaseOneTriple T s)).length le_rfl

private theorem phaseOneTail_ideal_top (hG : GeomInputs.{u}) {n : ℕ} {A B : Principalization.{u}}
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) {T : MarkedTriple.{u}} (hT : T.Valid)
    (hdim : T.dim ≤ n) (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (hcont : PhaseOneCont T s) :
    (phaseOneTail hG hspec hT hdim s hcont).ideal (phaseOneTail hG hspec hT hdim s hcont).length
      = MarkedBlowupSeq.ctrlTransform (A (phaseOneTriple T s))
          (topTriple T s (s.ideal s.length) T.mult).ideal
          (topTriple T s (s.ideal s.length) T.mult).mult
          (A (phaseOneTriple T s)).length :=
  ctrlIdeal_toBlowupData_ofMarkedSeq
    (callSeq T (recCall T A) s (topNonMonomial T s) (phaseOneInv T s)
      (topTriple_dim_le hG hT s (topNonMonomial T s) (phaseOneInv T s)))
    (s.ideal s.length) T.mult
    (callSeq T (recCall T A) s (topNonMonomial T s) (phaseOneInv T s)
      (topTriple_dim_le hG hT s (topNonMonomial T s) (phaseOneInv T s))).length

private theorem nonMonomialPart_phaseOneTail_top (hG : GeomInputs.{u}) {n : ℕ}
    {A B : Principalization.{u}}
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) {T : MarkedTriple.{u}} (hT : T.Valid)
    (hdim : T.dim ≤ n) (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (hcont : PhaseOneCont T s) :
    nonMonomialPart
        ((phaseOneTail hG hspec hT hdim s hcont).boundary
          (phaseOneTail hG hspec hT hdim s hcont).length)
        ((phaseOneTail hG hspec hT hdim s hcont).ideal
          (phaseOneTail hG hspec hT hdim s hcont).length)
      = (A (phaseOneTriple T s)).ideal (A (phaseOneTriple T s)).length := by
  have hmu : T.mult ≤ phaseOneInv T s := ((phaseOneCont_iff T s).1 hcont).1
  have hTop : (topTriple T s (s.ideal s.length) T.mult).Valid := topTriple_valid hG hT s
  have haux : (phaseOneTriple T s).Valid := phaseOneTriple_valid hG hT s hcont
  have hsplit : IsMonomialSplitting (s.boundary s.length) (s.ideal s.length)
      (monomialPart (s.boundary s.length) (s.ideal s.length)) (topNonMonomial T s) :=
    isMonomialSplitting_topNonMonomial hG hT s
  have hdim' : (phaseOneTriple T s).dim ≤ n :=
    le_trans (topTriple_dim_le hG hT s (topNonMonomial T s) (phaseOneInv T s)) hdim
  have hob : (phaseOneTriple T s).OrderBounded :=
    (MarkedTriple.orderBounded_iff (phaseOneTriple T s)).2 fun x =>
      orderAt_topNonMonomial_le_phaseOneInv hG hT s x
  have hordA := hspec.order_le (phaseOneTriple T s) haux hdim' hob
  have hsp := (phaseOneSplitting hG hTop hsplit hmu (A (phaseOneTriple T s)) hordA
      (A (phaseOneTriple T s)).length le_rfl).1
  have hvalid := topTriple_valid hG hTop (phaseOneTail hG hspec hT hdim s hcont)
  exact hG.nonMonomialPart_eq _ hvalid _ _
    (isMonomialSplitting_of_boundary_ideal_eq (phaseOneTail_boundary_top hG hspec hT hdim s hcont)
      (phaseOneTail_ideal_top hG hspec hT hdim s hcont) hsp)

private theorem maxOrderNat_final_lt_phaseOneInv (hG : GeomInputs.{u}) {n : ℕ}
    {A B : Principalization.{u}}
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) {T : MarkedTriple.{u}} (hT : T.Valid)
    (hdim : T.dim ≤ n) (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (hcont : PhaseOneCont T s) :
    maxOrderNat ((A (phaseOneTriple T s)).ideal (A (phaseOneTriple T s)).length)
      < phaseOneInv T s := by
  have hmu : T.mult ≤ phaseOneInv T s := ((phaseOneCont_iff T s).1 hcont).1
  have hmu1 : 1 ≤ phaseOneInv T s := le_trans hT.one_le_mult hmu
  have haux : (phaseOneTriple T s).Valid := phaseOneTriple_valid hG hT s hcont
  have hdim' : (phaseOneTriple T s).dim ≤ n :=
    le_trans (topTriple_dim_le hG hT s (topNonMonomial T s) (phaseOneInv T s)) hdim
  have hob : (phaseOneTriple T s).OrderBounded :=
    (MarkedTriple.orderBounded_iff (phaseOneTriple T s)).2 fun x =>
      orderAt_topNonMonomial_le_phaseOneInv hG hT s x
  have hres := hspec.resolves (phaseOneTriple T s) haux hdim' hob
  rw [MarkedBlowupSeq.resolves_iff, MarkedBlowupSeq.finalIdeal_eq] at hres
  exact maxOrderNat_final_lt (A (phaseOneTriple T s))
    (hspec.order_le (phaseOneTriple T s) haux hdim' hob) hres hmu1

theorem phaseOneInv_phaseOneStep_lt (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u}) {n : ℕ}
    {A B : Principalization.{u}} (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    {T : MarkedTriple.{u}} (hT : T.Valid) (hdim : T.dim ≤ n)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) (hcont : PhaseOneCont T s) :
    phaseOneInv T (phaseOneStep hinv T (recCall T A) s) < phaseOneInv T s := by
  have ht : 0 < (phaseOneTail hG hspec hT hdim s hcont).length :=
    phaseOneTail_length_pos hG hspec hT hdim s hcont
  have hconv : phaseOneInv T (s.concat (phaseOneTail hG hspec hT hdim s hcont) hinv)
      = maxOrderNat (nonMonomialPart
          ((phaseOneTail hG hspec hT hdim s hcont).boundary
            (phaseOneTail hG hspec hT hdim s hcont).length)
          ((phaseOneTail hG hspec hT hdim s hcont).ideal
            (phaseOneTail hG hspec hT hdim s hcont).length)) := by
    show stageNonMonomialOrder ((s.concat (phaseOneTail hG hspec hT hdim s hcont) hinv).stage
      (s.concat (phaseOneTail hG hspec hT hdim s hcont) hinv).length) = _
    rw [MarkedBlowupData.concat_stage_top s (phaseOneTail hG hspec hT hdim s hcont) hinv ht]
    exact stageNonMonomialOrder_transport _ _
  rw [phaseOneStep_eq_concat hG hinv hspec hT hdim s hcont, hconv,
    nonMonomialPart_phaseOneTail_top hG hspec hT hdim s hcont]
  exact maxOrderNat_final_lt_phaseOneInv hG hspec hT hdim s hcont

end Round

section LoopOutput

private theorem phaseOneInv_emptyMarkedData (T : MarkedTriple.{u}) :
    phaseOneInv T (emptyMarkedData T.structMap T.ideal T.mult T.boundary) =
      maxOrderNat (nonMonomialPart T.boundary T.ideal) := by
  rfl

private theorem phaseOneInv_phaseOneLoop_add_le_of_forall (hG : GeomInputs.{u})
    (hinv : IsoInvariance.{u}) {n : ℕ}
    {A B : Principalization.{u}} (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    {T : MarkedTriple.{u}} (hT : T.Valid) (hdim : T.dim ≤ n) (N : ℕ)
    (hall : ∀ f : ℕ, f ≤ N → PhaseOneCont T (phaseOneLoop hinv T (recCall T A) f)) (f : ℕ) :
    f ≤ N →
      phaseOneInv T (phaseOneLoop hinv T (recCall T A) f) + f ≤
        maxOrderNat (nonMonomialPart T.boundary T.ideal) := by
  induction f with
  | zero =>
      intro _
      have h0 : phaseOneInv T (phaseOneLoop hinv T (recCall T A) 0) =
          maxOrderNat (nonMonomialPart T.boundary T.ideal) := by
        rw [phaseOneLoop_zero hinv T (recCall T A)]
        exact phaseOneInv_emptyMarkedData T
      omega
  | succ f ih =>
      intro hf
      have hf' : f ≤ N := by omega
      have hc := hall f hf'
      have hstep := phaseOneLoop_succ_of_cont hinv T (recCall T A) f hc
      have hlt := phaseOneInv_phaseOneStep_lt hG hinv hspec hT hdim
        (phaseOneLoop hinv T (recCall T A) f) hc
      have hih := ih hf'
      rw [hstep]
      omega

theorem phaseOneCont_of_phaseOneCont_phaseOneLoop (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : (S : MarkedTriple.{u}) → S.dim ≤ T.dim → S.Seq) {f g : ℕ} (hgf : g ≤ f)
    (h : PhaseOneCont T (phaseOneLoop hinv T rc f)) :
    PhaseOneCont T (phaseOneLoop hinv T rc g) := by
  by_contra hn
  have he := phaseOneLoop_eq_of_not_cont hinv T rc g hn f hgf
  rw [he] at h
  exact hn h

theorem phaseOneInv_phaseOneLoop_add_le (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u}) {n : ℕ}
    {A B : Principalization.{u}} (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    {T : MarkedTriple.{u}} (hT : T.Valid) (hdim : T.dim ≤ n) (f : ℕ)
    (hcont : PhaseOneCont T (phaseOneLoop hinv T (recCall T A) f)) :
    phaseOneInv T (phaseOneLoop hinv T (recCall T A) f) + f ≤
      maxOrderNat (nonMonomialPart T.boundary T.ideal) :=
  phaseOneInv_phaseOneLoop_add_le_of_forall hG hinv hspec hT hdim f
    (fun _g hg => phaseOneCont_of_phaseOneCont_phaseOneLoop hinv T (recCall T A) hg hcont) f le_rfl

theorem not_phaseOneCont_phaseOne (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u}) {n : ℕ}
    {A B : Principalization.{u}} (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    {T : MarkedTriple.{u}} (hT : T.Valid) (hdim : T.dim ≤ n) :
    ¬ PhaseOneCont T (phaseOne hinv T (recCall T A)) := by
  intro hcont
  rw [phaseOne_eq hinv T (recCall T A)] at hcont
  have hall : ∀ f : ℕ, f ≤ maxOrderNat (nonMonomialPart T.boundary T.ideal) + 1 →
      PhaseOneCont T (phaseOneLoop hinv T (recCall T A) f) := by
    intro f hf
    by_contra hnc
    have he := phaseOneLoop_eq_of_not_cont hinv T (recCall T A) f hnc
      (maxOrderNat (nonMonomialPart T.boundary T.ideal) + 1) hf
    rw [he] at hcont
    exact hnc hcont
  have hfin := phaseOneInv_phaseOneLoop_add_le_of_forall hG hinv hspec hT hdim
    (maxOrderNat (nonMonomialPart T.boundary T.ideal) + 1) hall
    (maxOrderNat (nonMonomialPart T.boundary T.ideal) + 1) le_rfl
  omega

theorem phaseOneLoop_eq_phaseOne_of_le (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u}) {n : ℕ}
    {A B : Principalization.{u}} (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    {T : MarkedTriple.{u}} (hT : T.Valid) (hdim : T.dim ≤ n) (g : ℕ)
    (hg : maxOrderNat (nonMonomialPart T.boundary T.ideal) + 1 ≤ g) :
    phaseOneLoop hinv T (recCall T A) g = phaseOne hinv T (recCall T A) := by
  have hnc : ¬ PhaseOneCont T (phaseOneLoop hinv T (recCall T A)
      (maxOrderNat (nonMonomialPart T.boundary T.ideal) + 1)) := by
    rw [← phaseOne_eq hinv T (recCall T A)]
    exact not_phaseOneCont_phaseOne hG hinv hspec hT hdim
  rw [phaseOne_eq hinv T (recCall T A)]
  exact phaseOneLoop_eq_of_not_cont hinv T (recCall T A)
    (maxOrderNat (nonMonomialPart T.boundary T.ideal) + 1) hnc g hg

private theorem goodStage_of_princCert {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (t : MarkedBlowupData p I m E) (μ i : ℕ)
    (hne : (↑(t.center i).support : Set ↥(t.obj i)).Nonempty)
    (hcert : PrincCert (t.obj i) (t.proj i ≫ p) (t.ideal i) μ
      (t.toMarkedSeq.boundaryLocus i) (t.center i)) :
    GoodStage μ (t.stage i) := by
  refine ⟨hne, ?_⟩
  rw [MarkedBlowupData.memberLocus_stage]
  exact hcert

private theorem goodStage_phaseOneTail (hG : GeomInputs.{u}) {n : ℕ} {A B : Principalization.{u}}
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) {T : MarkedTriple.{u}} (hT : T.Valid)
    (hdim : T.dim ≤ n) (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (hcont : PhaseOneCont T s) (i : ℕ)
    (hi : i < (phaseOneTail hG hspec hT hdim s hcont).length) :
    GoodStage T.mult ((phaseOneTail hG hspec hT hdim s hcont).stage i) := by
  have haux : (phaseOneTriple T s).Valid := phaseOneTriple_valid hG hT s hcont
  have hdim' : (phaseOneTriple T s).dim ≤ n :=
    le_trans (topTriple_dim_le hG hT s (topNonMonomial T s) (phaseOneInv T s)) hdim
  have hob : (phaseOneTriple T s).OrderBounded :=
    (MarkedTriple.orderBounded_iff (phaseOneTriple T s)).2 fun x =>
      orderAt_topNonMonomial_le_phaseOneInv hG hT s x
  have hmu : T.mult ≤ phaseOneInv T s := ((phaseOneCont_iff T s).1 hcont).1
  have hTop : (topTriple T s (s.ideal s.length) T.mult).Valid := topTriple_valid hG hT s
  have hsplit := isMonomialSplitting_topNonMonomial hG hT s
  have hord := hspec.order_le (phaseOneTriple T s) haux hdim' hob
  have hcertA := hspec.cert (phaseOneTriple T s) haux hdim' hob
  have hne := hspec.center_nonempty (phaseOneTriple T s) haux hdim' hob
  rw [phaseOneTail_length hG hspec hT hdim s hcont] at hi
  have hprinc := princCert_ctrlTransform hG hTop hsplit hmu
    (callSeq T (recCall T A) s (topNonMonomial T s) (phaseOneInv T s)
      (topTriple_dim_le hG hT s (topNonMonomial T s) (phaseOneInv T s))) hord hcertA i hi
  have hidl : (phaseOneTail hG hspec hT hdim s hcont).ideal i =
      MarkedBlowupSeq.ctrlTransform
        (callSeq T (recCall T A) s (topNonMonomial T s) (phaseOneInv T s)
          (topTriple_dim_le hG hT s (topNonMonomial T s) (phaseOneInv T s)))
        (s.ideal s.length) T.mult i :=
    ctrlIdeal_toBlowupData_ofMarkedSeq
      (callSeq T (recCall T A) s (topNonMonomial T s) (phaseOneInv T s)
        (topTriple_dim_le hG hT s (topNonMonomial T s) (phaseOneInv T s)))
      (s.ideal s.length) T.mult i
  have hproj : (phaseOneTail hG hspec hT hdim s hcont).proj i =
      (callSeq T (recCall T A) s (topNonMonomial T s) (phaseOneInv T s)
        (topTriple_dim_le hG hT s (topNonMonomial T s) (phaseOneInv T s))).structMap i :=
    BlowupData.ofSeq_proj
      (callSeq T (recCall T A) s (topNonMonomial T s) (phaseOneInv T s)
        (topTriple_dim_le hG hT s (topNonMonomial T s) (phaseOneInv T s))).toBlowupSeq i
  have hbd : (phaseOneTail hG hspec hT hdim s hcont).toMarkedSeq.boundary i =
      (callSeq T (recCall T A) s (topNonMonomial T s) (phaseOneInv T s)
        (topTriple_dim_le hG hT s (topNonMonomial T s) (phaseOneInv T s))).boundary i := by
    rw [MarkedBlowupData.toMarkedSeq_boundary]
    exact bdry_eq_boundary
      (callSeq T (recCall T A) s (topNonMonomial T s) (phaseOneInv T s)
        (topTriple_dim_le hG hT s (topNonMonomial T s) (phaseOneInv T s))) i (le_of_lt hi)
  have hloc : (phaseOneTail hG hspec hT hdim s hcont).toMarkedSeq.boundaryLocus i =
      (callSeq T (recCall T A) s (topNonMonomial T s) (phaseOneInv T s)
        (topTriple_dim_le hG hT s (topNonMonomial T s) (phaseOneInv T s))).boundaryLocus i := by
    apply Set.ext
    intro x
    rw [MarkedBlowupSeq.mem_boundaryLocus_iff
      (phaseOneTail hG hspec hT hdim s hcont).toMarkedSeq i x]
    constructor
    · intro hx
      rw [hbd] at hx
      exact (MarkedBlowupSeq.mem_boundaryLocus_iff
        (callSeq T (recCall T A) s (topNonMonomial T s) (phaseOneInv T s)
          (topTriple_dim_le hG hT s (topNonMonomial T s) (phaseOneInv T s))) i x).2 hx
    · intro hx
      have hx' := (MarkedBlowupSeq.mem_boundaryLocus_iff
        (callSeq T (recCall T A) s (topNonMonomial T s) (phaseOneInv T s)
          (topTriple_dim_le hG hT s (topNonMonomial T s) (phaseOneInv T s))) i x).1 hx
      rw [← hbd] at hx'
      exact hx'
  refine goodStage_of_princCert (phaseOneTail hG hspec hT hdim s hcont) T.mult i (hne i hi) ?_
  rw [hproj, hidl, hloc]
  exact hprinc

private theorem goodStage_phaseOneLoop (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u}) {n : ℕ}
    {A B : Principalization.{u}} (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    {T : MarkedTriple.{u}} (hT : T.Valid) (hdim : T.dim ≤ n) (f : ℕ) :
    ∀ i < (phaseOneLoop hinv T (recCall T A) f).length,
      GoodStage T.mult ((phaseOneLoop hinv T (recCall T A) f).stage i) := by
  induction f with
  | zero =>
      intro i hi
      rw [phaseOneLoop_zero hinv T (recCall T A)] at hi
      rw [emptyMarkedData_length] at hi
      exact absurd hi (Nat.not_lt_zero i)
  | succ f ih =>
      by_cases hc : PhaseOneCont T (phaseOneLoop hinv T (recCall T A) f)
      · have he : phaseOneLoop hinv T (recCall T A) (f + 1) =
            (phaseOneLoop hinv T (recCall T A) f).concat
              (phaseOneTail hG hspec hT hdim (phaseOneLoop hinv T (recCall T A) f) hc) hinv := by
          rw [phaseOneLoop_succ_of_cont hinv T (recCall T A) f hc,
            phaseOneStep_eq_concat hG hinv hspec hT hdim (phaseOneLoop hinv T (recCall T A) f) hc]
        rw [he]
        intro i hi
        exact MarkedBlowupData.concat_stage_of_forall _ _ hinv
          (fun D => GoodStage T.mult D)
          (isoInvariantStage_goodStage hG.maxContactTransport T.mult) ih
          (fun j hj => goodStage_phaseOneTail hG hspec hT hdim _ hc j hj) i hi
      · rw [phaseOneLoop_succ_of_not_cont hinv T (recCall T A) f hc]
        exact ih

theorem goodStage_phaseOne (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u}) {n : ℕ}
    {A B : Principalization.{u}} (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    {T : MarkedTriple.{u}} (hT : T.Valid) (hdim : T.dim ≤ n) (i : ℕ)
    (hi : i < (phaseOne hinv T (recCall T A)).length) :
    GoodStage T.mult ((phaseOne hinv T (recCall T A)).stage i) := by
  rw [phaseOne_eq hinv T (recCall T A)] at hi ⊢
  exact goodStage_phaseOneLoop hG hinv hspec hT hdim _ i hi

theorem orderAt_topNonMonomial_phaseOne_lt (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u}) {n : ℕ}
    {A B : Principalization.{u}} (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    {T : MarkedTriple.{u}} (hT : T.Valid) (hdim : T.dim ≤ n)
    (x : ↥((phaseOne hinv T (recCall T A)).obj (phaseOne hinv T (recCall T A)).length)) :
    orderAt (topNonMonomial T (phaseOne hinv T (recCall T A))) x < ((T.mult : ℕ) : ℕ∞) := by
  have hB : ∀ y : ↥((phaseOne hinv T (recCall T A)).obj (phaseOne hinv T (recCall T A)).length),
      orderAt (topNonMonomial T (phaseOne hinv T (recCall T A))) y ≤
        ((phaseOneInv T (phaseOne hinv T (recCall T A)) : ℕ) : ℕ∞) :=
    fun y => orderAt_topNonMonomial_le_phaseOneInv hG hT (phaseOne hinv T (recCall T A)) y
  have : Nonempty
      ↥((phaseOne hinv T (recCall T A)).obj (phaseOne hinv T (recCall T A)).length) := ⟨x⟩
  have hne : (coSupport (topNonMonomial T (phaseOne hinv T (recCall T A)))
      (maxOrderNat (topNonMonomial T (phaseOne hinv T (recCall T A))))).Nonempty :=
    coSupport_maxOrderNat_nonempty (topNonMonomial T (phaseOne hinv T (recCall T A))) hB
  have hnc : ¬ PhaseOneCont T (phaseOne hinv T (recCall T A)) :=
    not_phaseOneCont_phaseOne hG hinv hspec hT hdim
  rw [phaseOneCont_iff] at hnc
  have hmax : phaseOneInv T (phaseOne hinv T (recCall T A)) =
      maxOrderNat (topNonMonomial T (phaseOne hinv T (recCall T A))) := rfl
  have hlt : maxOrderNat (topNonMonomial T (phaseOne hinv T (recCall T A))) < T.mult := by
    by_contra hle
    push Not at hle
    exact hnc ⟨by rw [hmax]; exact hle, by rw [hmax]; exact hne⟩
  exact orderAt_lt_of_maxOrderNat_lt (topNonMonomial T (phaseOne hinv T (recCall T A))) hB hlt x

end LoopOutput

end Hironaka

end
