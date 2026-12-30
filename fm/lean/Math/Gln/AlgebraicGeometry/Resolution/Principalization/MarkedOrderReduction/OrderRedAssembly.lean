import Mathlib
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.CertIsoChart
import Gln.AlgebraicGeometry.Resolution.Principalization.Certificates
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.ConcatCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.GeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReductionSteps
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PhaseOneLoop
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PhaseTwoLoop
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.StageData
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.StageGood
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocal
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

structure MonomialAlgFacts (hinv : IsoInvariance.{u}) : Prop where
  cert : ∀ T : MarkedTriple.{u}, MonomialStep.IsLocallyMonomialTriple T →
    ∀ i < (monomialPrincipalization hinv T).length,
      PrincCert ((monomialPrincipalization hinv T).obj i)
        ((monomialPrincipalization hinv T).stageMap i)
        ((monomialPrincipalization hinv T).ideal i) T.mult
        ((monomialPrincipalization hinv T).boundaryLocus i)
        ((monomialPrincipalization hinv T).center i)
  center_nonempty : ∀ T : MarkedTriple.{u}, MonomialStep.IsLocallyMonomialTriple T →
    ∀ i < (monomialPrincipalization hinv T).length,
      (((monomialPrincipalization hinv T).center i).support :
        Set ↥((monomialPrincipalization hinv T).obj i)).Nonempty
  resolves : ∀ T : MarkedTriple.{u}, MonomialStep.IsLocallyMonomialTriple T →
    MarkedBlowupSeq.Resolves (monomialPrincipalization hinv T)
  trivial_of_coSupport_empty : ∀ T : MarkedTriple.{u}, MonomialStep.IsLocallyMonomialTriple T →
    coSupport T.ideal T.mult = ∅ → (monomialPrincipalization hinv T).length = 0

theorem coSupport_comap_eqToHom_eq_empty {A B : Scheme.{u}} (h : A = B) (J : B.IdealSheafData)
    (c : ℕ) (hJ : coSupport J c = ∅) : coSupport (J.comap (eqToHom h)) c = ∅ := by
  rw [coSupport_comap_eqToHom, hJ, Set.preimage_empty]

private theorem coSupport_eq_empty_of_comap_iso (hinv : IsoInvariance.{u}) {A B : Scheme.{u}}
    (e : A ≅ B) (J : B.IdealSheafData) (c : ℕ)
    (h : coSupport (J.comap e.hom) c = ∅) : coSupport J c = ∅ := by
  rw [hinv.coSupport_comap] at h
  have hb : ∀ y : ↥B, (e.hom) ((e.inv) y) = y := by
    intro y
    calc (e.hom) ((e.inv) y) = (e.inv ≫ e.hom) y := by simp
      _ = (𝟙 B) y := by rw [e.inv_hom_id]
      _ = y := by simp
  rw [← Set.not_nonempty_iff_eq_empty]
  rintro ⟨y, hy⟩
  have hmem : (e.inv) y ∈ ⇑e.hom ⁻¹' coSupport J c := by
    have hby : (e.hom) ((e.inv) y) = y := hb y
    simp only [Set.mem_preimage, hby]
    exact hy
  rw [h] at hmem
  simp at hmem

theorem orderRedAlg_length_eq_zero_of_coSupport_empty (hinv : IsoInvariance.{u})
    (T : MarkedTriple.{u}) (f : Principalization.{u}) (h : coSupport T.ideal T.mult = ∅) :
    (orderRedAlg hinv T (recCall T f)).length = 0 := by
  simp [orderRedAlg, h, emptyMarkedSeq_length]

abbrev orderRedMonomialTriple (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (f : Principalization.{u}) : MarkedTriple.{u} :=
  topTriple T (phaseTwo hinv T (recCall T f))
    ((phaseTwo hinv T (recCall T f)).ideal (phaseTwo hinv T (recCall T f)).length) T.mult

abbrev orderRedTail (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (f : Principalization.{u}) :
    MarkedBlowupData
      ((phaseTwo hinv T (recCall T f)).proj (phaseTwo hinv T (recCall T f)).length ≫ T.structMap)
      ((phaseTwo hinv T (recCall T f)).ideal (phaseTwo hinv T (recCall T f)).length) T.mult
      ((phaseTwo hinv T (recCall T f)).boundary (phaseTwo hinv T (recCall T f)).length) :=
  MarkedBlowupData.ofMarkedSeq (monomialPrincipalization hinv (orderRedMonomialTriple hinv T f))

theorem orderRedData_eq_concat (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (f : Principalization.{u}) :
    orderRedData hinv T (recCall T f) =
      (phaseTwo hinv T (recCall T f)).concat (orderRedTail hinv T f) hinv :=
  orderRedData_eq hinv T (recCall T f)

private theorem goodStage_ofMarkedSeq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSeq p I m E) (i : ℕ)
    (hne : (((s.center i).support : Set ↥(s.obj i))).Nonempty)
    (hc : PrincCert (s.obj i) (s.stageMap i) (s.ideal i) m (s.boundaryLocus i) (s.center i)) :
    GoodStage m ((MarkedBlowupData.ofMarkedSeq s).stage i) := by
  refine ⟨?_, ?_⟩
  · exact hne
  · rw [MarkedBlowupData.memberLocus_stage]
    exact hc

private theorem lt_length_of_lt_ofMarkedSeq_length {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSeq p I m E) (i : ℕ)
    (hi : i < (MarkedBlowupData.ofMarkedSeq s).length) : i < s.length := by
  rwa [MarkedBlowupData.ofMarkedSeq_length] at hi

private theorem goodStage_orderRedData (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    (hmon : MonomialAlgFacts hinv) {n : ℕ} {A B : Principalization.{u}}
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) {T : MarkedTriple.{u}} (hT : T.Valid)
    (hdim : T.dim ≤ n) (i : ℕ) (hi : i < (orderRedData hinv T (recCall T A)).length) :
    GoodStage T.mult ((orderRedData hinv T (recCall T A)).stage i) := by
  have hLM := isLocallyMonomialTriple_topTriple_phaseTwo hG hinv hspec hT hdim
  rw [orderRedData_eq hinv T (recCall T A)] at hi ⊢
  refine MarkedBlowupData.concat_stage_of_forall _ _ hinv (fun D => GoodStage T.mult D)
    (isoInvariantStage_goodStage hG.maxContactTransport T.mult)
    (goodStage_phaseTwo hG hinv hspec hT hdim) ?_ i hi
  intro j hj
  have hj' := lt_length_of_lt_ofMarkedSeq_length
    (monomialPrincipalization hinv
      (topTriple T (phaseTwo hinv T (recCall T A))
        ((phaseTwo hinv T (recCall T A)).ideal (phaseTwo hinv T (recCall T A)).length) T.mult))
    j hj
  exact goodStage_ofMarkedSeq
    (monomialPrincipalization hinv
      (topTriple T (phaseTwo hinv T (recCall T A))
        ((phaseTwo hinv T (recCall T A)).ideal (phaseTwo hinv T (recCall T A)).length) T.mult))
    j
    (hmon.center_nonempty _ hLM j hj')
    (hmon.cert _ hLM j hj')

theorem center_nonempty_orderRedAlg (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    (hmon : MonomialAlgFacts hinv) {n : ℕ} {A B : Principalization.{u}}
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) {T : MarkedTriple.{u}} (hT : T.Valid)
    (hdim : T.dim ≤ n) (i : ℕ) (hi : i < (orderRedAlg hinv T (recCall T A)).length) :
    (((orderRedAlg hinv T (recCall T A)).center i).support :
      Set ↥((orderRedAlg hinv T (recCall T A)).obj i)).Nonempty := by
  by_cases hne : (coSupport T.ideal T.mult).Nonempty
  · rw [orderRedAlg_eq hinv T (recCall T A) hne] at hi ⊢
    exact (MarkedBlowupData.goodStage_stagewise (orderRedData hinv T (recCall T A)) T.mult
      (goodStage_orderRedData hG hinv hmon hspec hT hdim)).1 i hi
  · exact absurd (orderRedAlg_length_eq_zero_of_coSupport_empty hinv T A
      (Set.not_nonempty_iff_eq_empty.mp hne)) (by omega)

theorem princCert_orderRedAlg (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    (hmon : MonomialAlgFacts hinv) {n : ℕ} {A B : Principalization.{u}}
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) {T : MarkedTriple.{u}} (hT : T.Valid)
    (hdim : T.dim ≤ n) (i : ℕ) (hi : i < (orderRedAlg hinv T (recCall T A)).length) :
    PrincCert ((orderRedAlg hinv T (recCall T A)).obj i)
      ((orderRedAlg hinv T (recCall T A)).stageMap i)
      ((orderRedAlg hinv T (recCall T A)).ideal i) T.mult
      ((orderRedAlg hinv T (recCall T A)).boundaryLocus i)
      ((orderRedAlg hinv T (recCall T A)).center i) := by
  by_cases hne : (coSupport T.ideal T.mult).Nonempty
  · rw [orderRedAlg_eq hinv T (recCall T A) hne] at hi ⊢
    exact (MarkedBlowupData.goodStage_stagewise (orderRedData hinv T (recCall T A)) T.mult
      (goodStage_orderRedData hG hinv hmon hspec hT hdim)).2 i hi
  · exact absurd (orderRedAlg_length_eq_zero_of_coSupport_empty hinv T A
      (Set.not_nonempty_iff_eq_empty.mp hne)) (by omega)

private theorem coSupport_ideal_congr {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (d : MarkedBlowupData p I m E) (i j : ℕ) (h : i = j) (c : ℕ)
    (hh : coSupport (d.ideal i) c = ∅) : coSupport (d.ideal j) c = ∅ := by
  subst h
  exact hh

private theorem coSupport_ofMarkedSeq_top {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSeq p I m E) (c : ℕ) (h : coSupport (s.ideal s.length) c = ∅) :
    coSupport ((MarkedBlowupData.ofMarkedSeq s).ideal
      (MarkedBlowupData.ofMarkedSeq s).length) c = ∅ := by
  rw [MarkedBlowupData.ofMarkedSeq_length, MarkedBlowupData.ofMarkedSeq_ideal]
  exact h

private theorem coSupport_concat_top_eq_empty {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : IsoInvariance.{u}) (s : MarkedBlowupData p I m E)
    (t : MarkedBlowupData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (ht : coSupport (t.ideal t.length) m = ∅) :
    coSupport ((s.concat t hinv).ideal (s.concat t hinv).length) m = ∅ := by
  have hlen : (s.concat t hinv).length = s.length + t.length :=
    MarkedBlowupData.concat_length s t hinv
  rcases Nat.eq_zero_or_pos t.length with h0 | hpos
  · refine coSupport_ideal_congr (s.concat t hinv) s.length (s.concat t hinv).length
      (by omega) m ?_
    rw [MarkedBlowupData.concat_ideal, MarkedBlowupData.concatIdeal_le s t (le_refl s.length)]
    refine coSupport_comap_eqToHom_eq_empty _ _ _ ?_
    have ht0 : coSupport (t.ideal 0) m = ∅ :=
      coSupport_ideal_congr t t.length 0 h0 m ht
    rw [t.ideal_zero] at ht0
    exact coSupport_eq_empty_of_comap_iso hinv t.isoZero _ _ ht0
  · refine coSupport_ideal_congr (s.concat t hinv) (s.length + t.length)
      (s.concat t hinv).length hlen.symm m ?_
    rw [MarkedBlowupData.concat_ideal_top s t hinv hpos]
    exact coSupport_comap_eqToHom_eq_empty _ _ _ ht

theorem resolves_orderRedAlg (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    (hmon : MonomialAlgFacts hinv) {n : ℕ} {A B : Principalization.{u}}
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) {T : MarkedTriple.{u}} (hT : T.Valid)
    (hdim : T.dim ≤ n) :
    MarkedBlowupSeq.Resolves (orderRedAlg hinv T (recCall T A)) := by
  by_cases hne : (coSupport T.ideal T.mult).Nonempty
  · have hLM := isLocallyMonomialTriple_topTriple_phaseTwo hG hinv hspec hT hdim
    have hres := hmon.resolves _ hLM
    rw [MarkedBlowupSeq.resolves_iff, MarkedBlowupSeq.finalIdeal_eq] at hres
    rw [orderRedAlg_eq hinv T (recCall T A) hne, MarkedBlowupSeq.resolves_iff,
      MarkedBlowupSeq.finalIdeal_eq, MarkedBlowupData.toMarkedSeq_length,
      MarkedBlowupData.toMarkedSeq_ideal, orderRedData_eq hinv T (recCall T A)]
    exact coSupport_concat_top_eq_empty hinv _ _ (coSupport_ofMarkedSeq_top _ T.mult hres)
  · rw [MarkedBlowupSeq.resolves_iff, MarkedBlowupSeq.finalIdeal_eq,
      orderRedAlg_length_eq_zero_of_coSupport_empty hinv T A
        (Set.not_nonempty_iff_eq_empty.mp hne),
      MarkedBlowupSeq.ideal_zero, hinv.coSupport_comap,
      Set.not_nonempty_iff_eq_empty.mp hne, Set.preimage_empty]

end Hironaka

end
