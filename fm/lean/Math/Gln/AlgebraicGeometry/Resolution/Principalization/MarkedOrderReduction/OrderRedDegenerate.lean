import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.ConcatCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.GeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.MaxOrderArith
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.MonomialSplitCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderRedAssembly
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReductionSteps
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PhaseOneLoop
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PhaseOneSplitting
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PhaseTwoLoop
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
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

theorem BlowupSeq.equiv_of_length_eq_zero {X : Scheme.{u}} (B B' : BlowupSeq X)
    (h : B.length = 0) (h' : B'.length = 0) : B.Equiv B' := by
  have hl : (BlowupData.ofSeq B).length = 0 := by
    rw [BlowupData.ofSeq_length]; exact h
  have hl' : (BlowupData.ofSeq B').length = 0 := by
    rw [BlowupData.ofSeq_length]; exact h'
  have hz : ∀ i : ℕ, i ≤ (BlowupData.ofSeq B).length → i = 0 := by
    intro i hi
    rw [hl] at hi
    exact Nat.le_zero.mp hi
  have hrfl1 : ∀ p : (BlowupData.ofSeq B).obj 0 = (BlowupData.ofSeq B).obj 0,
      eqToIso p = Iso.refl ((BlowupData.ofSeq B).obj 0) := fun _ => rfl
  have hrfl2 : ∀ p : (BlowupData.ofSeq B').obj 0 = (BlowupData.ofSeq B').obj 0,
      eqToIso p = Iso.refl ((BlowupData.ofSeq B').obj 0) := fun _ => rfl
  have key : (BlowupData.ofSeq B).toSeq.Equiv (BlowupData.ofSeq B').toSeq := by
    refine BlowupData.toSeq_equiv_of_iso (BlowupData.ofSeq B) (BlowupData.ofSeq B')
      (by rw [hl, hl'])
      (fun i hi => eqToIso (congrArg (BlowupData.ofSeq B).obj (hz i hi)) ≪≫
        (BlowupData.ofSeq B).isoZero ≪≫ (BlowupData.ofSeq B').isoZero.symm ≪≫
          eqToIso (congrArg (BlowupData.ofSeq B').obj (hz i hi).symm)) ?_ ?_ ?_
    · simp only [hrfl1, hrfl2, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Category.assoc,
        Category.id_comp, Category.comp_id, Iso.inv_hom_id]
    · intro i hi
      exact absurd hi (by rw [hl]; exact Nat.not_lt_zero i)
    · intro i hi
      exact absurd hi (by rw [hl]; exact Nat.not_lt_zero i)
  exact ((BlowupData.ofSeq_toSeq_equiv B).symm.trans key).trans (BlowupData.ofSeq_toSeq_equiv B')

theorem MarkedBlowupData.toMarkedSeq_equiv_of_eq {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (d d' : MarkedBlowupData p I m E) (h : d = d') :
    d.toMarkedSeq.toBlowupSeq.Equiv d'.toMarkedSeq.toBlowupSeq := by
  subst h
  exact BlowupSeq.equiv_refl _

theorem principalization_equiv_of_subst (f : Principalization.{u}) (T : MarkedTriple.{u})
    (p : T.scheme ⟶ Spec (CommRingCat.of T.base)) (I : T.scheme.IdealSheafData) (m : ℕ)
    (E : List T.scheme.IdealSheafData) (hp : p = T.structMap) (hI : I = T.ideal)
    (hm : m = T.mult) (hE : E = T.boundary) :
    (f { base := T.base, instField := T.instField, scheme := T.scheme, structMap := p,
          ideal := I, mult := m, boundary := E }).toBlowupSeq.Equiv (f T).toBlowupSeq := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact BlowupSeq.equiv_refl _

theorem MarkedBlowupSeq.monFactor_top_eq_top {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {N : X.IdealSheafData} {μ : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSeq p N μ E) (i : ℕ) :
    s.monFactor ⊤ μ i = ⊤ := by
  induction i with
  | zero =>
      rw [MarkedBlowupSeq.monFactor_zero]
      simp
  | succ n ih =>
      rw [MarkedBlowupSeq.monFactor_succ, ih, Nat.sub_self, pow_zero, mul_one]
      simp

private theorem coSupport_concat_top_eq_empty {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupData p I m E)
    (t : MarkedBlowupData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IsoInvariance.{u}) (ht : 0 < t.length)
    (h : coSupport (t.ideal t.length) m = ∅) :
    coSupport ((s.concat t hinv).ideal (s.concat t hinv).length) m = ∅ := by
  have hlen : (s.concat t hinv).length = s.length + t.length :=
    MarkedBlowupData.concat_length s t hinv
  rw [hlen, MarkedBlowupData.concat_ideal_top s t hinv ht]
  exact coSupport_comap_eqToHom_eq_empty _ _ _ h

theorem orderRedAlg_equiv_of_boundary_nil (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    (hmon : MonomialAlgFacts hinv) {n : ℕ} {A B : Principalization.{u}}
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) {T : MarkedTriple.{u}} (hT : T.Valid)
    (hdim : T.dim ≤ n) (hE : T.boundary = [])
    (hord : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) :
    (orderRedAlg hinv T (recCall T A)).toBlowupSeq.Equiv (A T).toBlowupSeq := by
  by_cases hcs : coSupport T.ideal T.mult = ∅
  · exact BlowupSeq.equiv_of_length_eq_zero _ _
      (orderRedAlg_length_eq_zero_of_coSupport_empty hinv T A hcs)
      (hspec.trivial_of_coSupport_empty T hT hdim hord hcs)
  · obtain ⟨x₁, hx₁⟩ : (coSupport T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    have : Nonempty ↥T.scheme := ⟨x₁⟩
    obtain ⟨x₀, hx₀⟩ := exists_orderAt_eq_maxOrderNat T.ideal hord
    have hmax : maxOrderNat T.ideal = T.mult := by
      refine le_antisymm ?_ ?_
      · have h := hord x₀
        rw [hx₀] at h
        exact_mod_cast h
      · have h1 : (T.mult : ℕ∞) ≤ orderAt T.ideal x₁ := hx₁
        have h2 := orderAt_le_maxOrderNat T.ideal hord x₁
        have h3 : (T.mult : ℕ∞) ≤ ((maxOrderNat T.ideal : ℕ) : ℕ∞) := le_trans h1 h2
        exact_mod_cast h3
    have hJ0 : topNonMonomial T (emptyMarkedData T.structMap T.ideal T.mult T.boundary)
        = T.ideal :=
      hG.nonMonomialPart_eq_ideal_of_boundary_eq_nil T hT hE
    have hμ0 : phaseOneInv T (emptyMarkedData T.structMap T.ideal T.mult T.boundary)
        = T.mult := by
      have h := congrArg (fun N => maxOrderNat N) hJ0
      exact h.trans hmax
    have hmem : ((phaseOneInv T (emptyMarkedData T.structMap T.ideal T.mult T.boundary) : ℕ) : ℕ∞)
        ≤ orderAt (topNonMonomial T
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary)) x₁ := by
      rw [hμ0, hJ0]
      exact hx₁
    have hcont : PhaseOneCont T (emptyMarkedData T.structMap T.ideal T.mult T.boundary) :=
      ⟨le_of_eq hμ0.symm, ⟨x₁, hmem⟩⟩
    have hlt := phaseOneInv_phaseOneStep_lt hG hinv hspec hT hdim
      (emptyMarkedData T.structMap T.ideal T.mult T.boundary) hcont
    rw [hμ0] at hlt
    have hnot : ¬ PhaseOneCont T (phaseOneStep hinv T (recCall T A)
        (emptyMarkedData T.structMap T.ideal T.mult T.boundary)) := by
      intro hc
      have h1 : T.mult ≤ phaseOneInv T (phaseOneStep hinv T (recCall T A)
        (emptyMarkedData T.structMap T.ideal T.mult T.boundary)) := hc.1
      omega
    have hzero : phaseOneLoop hinv T (recCall T A) 0
        = emptyMarkedData T.structMap T.ideal T.mult T.boundary := by
      simp only [phaseOneLoop]
    have hstepc : ∀ j : ℕ, PhaseOneCont T (phaseOneLoop hinv T (recCall T A) j) →
        phaseOneLoop hinv T (recCall T A) (j + 1)
          = phaseOneStep hinv T (recCall T A) (phaseOneLoop hinv T (recCall T A) j) := by
      intro j hj
      simp only [phaseOneLoop]
      split_ifs with h
      · rfl
      · exact absurd hj h
    have hstepn : ∀ j : ℕ, ¬ PhaseOneCont T (phaseOneLoop hinv T (recCall T A) j) →
        phaseOneLoop hinv T (recCall T A) (j + 1) = phaseOneLoop hinv T (recCall T A) j := by
      intro j hj
      simp only [phaseOneLoop]
      split_ifs with h
      · exact absurd h hj
      · rfl
    have hloop : ∀ j : ℕ, phaseOneLoop hinv T (recCall T A) (j + 1)
        = phaseOneStep hinv T (recCall T A)
            (emptyMarkedData T.structMap T.ideal T.mult T.boundary) := by
      intro j
      induction j with
      | zero =>
          rw [hstepc 0 (by rw [hzero]; exact hcont), hzero]
      | succ j ih =>
          rw [hstepn (j + 1) (by rw [ih]; exact hnot), ih]
    have hphaseOne : phaseOne hinv T (recCall T A)
        = phaseOneStep hinv T (recCall T A)
            (emptyMarkedData T.structMap T.ideal T.mult T.boundary) := by
      simp only [phaseOne]
      exact hloop _
    have hconcat := phaseOneStep_eq_concat hG hinv hspec hT hdim
      (emptyMarkedData T.structMap T.ideal T.mult T.boundary) hcont
    have ht1pos : 0 < (phaseOneTail hG hspec hT hdim
        (emptyMarkedData T.structMap T.ideal T.mult T.boundary) hcont).length := by
      rw [phaseOneTail_length hG hspec hT hdim _ hcont]
      exact phaseOneCall_length_pos hG hspec hT hdim _ hcont
    have hcong : ∀ (Y : Scheme.{u}) (d : BlowupData Y) (I₁ I₂ : Y.IdealSheafData) (m₁ m₂ j : ℕ),
        I₁ = I₂ → m₁ = m₂ → d.ctrlIdeal I₁ m₁ j = d.ctrlIdeal I₂ m₂ j := by
      intro Y d I₁ I₂ m₁ m₂ j h1 h2
      rw [h1, h2]
    have hcs2 : ∀ (Y : Scheme.{u}) (Jy : Y.IdealSheafData) (m₁ m₂ : ℕ), m₁ = m₂ →
        coSupport Jy m₁ = ∅ → coSupport Jy m₂ = ∅ := by
      intro Y Jy m₁ m₂ h hh
      subst h
      exact hh
    have hTop : (phaseOneTriple T
        (emptyMarkedData T.structMap T.ideal T.mult T.boundary)).Valid :=
      phaseOneTriple_valid hG hT _ hcont
    have hdimTop : (phaseOneTriple T
        (emptyMarkedData T.structMap T.ideal T.mult T.boundary)).dim ≤ n :=
      le_trans (topTriple_dim_le hG hT _ _ _) hdim
    have hOBTop : (phaseOneTriple T
        (emptyMarkedData T.structMap T.ideal T.mult T.boundary)).OrderBounded := by
      rw [MarkedTriple.OrderBounded.eq_def]
      intro x
      exact orderAt_topNonMonomial_le_phaseOneInv hG hT
        (emptyMarkedData T.structMap T.ideal T.mult T.boundary) x
    have hresolves : MarkedBlowupSeq.Resolves
        (A (phaseOneTriple T (emptyMarkedData T.structMap T.ideal T.mult T.boundary))) :=
      hspec.resolves _ hTop hdimTop hOBTop
    have hfinal : coSupport
        ((A (phaseOneTriple T (emptyMarkedData T.structMap T.ideal T.mult T.boundary))).ideal
          (A (phaseOneTriple T
            (emptyMarkedData T.structMap T.ideal T.mult T.boundary))).length) T.mult = ∅ := by
      have h := (MarkedBlowupSeq.resolves_iff _).mp hresolves
      rw [MarkedBlowupSeq.finalIdeal_eq] at h
      exact hcs2 _ _ _ _ hμ0 h
    have hid : (phaseOneTail hG hspec hT hdim
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary) hcont).ideal
        (phaseOneTail hG hspec hT hdim
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary) hcont).length
        = (A (phaseOneTriple T (emptyMarkedData T.structMap T.ideal T.mult T.boundary))).ideal
          (A (phaseOneTriple T
            (emptyMarkedData T.structMap T.ideal T.mult T.boundary))).length := by
      have h1 := MarkedBlowupData.ctrlIdeal_eq_ideal
        (MarkedBlowupData.ofMarkedSeq
          (A (phaseOneTriple T (emptyMarkedData T.structMap T.ideal T.mult T.boundary))))
        (A (phaseOneTriple T (emptyMarkedData T.structMap T.ideal T.mult T.boundary))).length
        (le_of_eq (MarkedBlowupData.ofMarkedSeq_length _).symm)
      have h2 := MarkedBlowupData.ofMarkedSeq_ideal
        (A (phaseOneTriple T (emptyMarkedData T.structMap T.ideal T.mult T.boundary)))
        (A (phaseOneTriple T (emptyMarkedData T.structMap T.ideal T.mult T.boundary))).length
      have h3 := hcong _
        (MarkedBlowupData.ofMarkedSeq
          (A (phaseOneTriple T
            (emptyMarkedData T.structMap T.ideal T.mult T.boundary)))).toBlowupData
        ((emptyMarkedData T.structMap T.ideal T.mult T.boundary).ideal
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary).length)
        (topNonMonomial T (emptyMarkedData T.structMap T.ideal T.mult T.boundary))
        T.mult (phaseOneInv T (emptyMarkedData T.structMap T.ideal T.mult T.boundary))
        (A (phaseOneTriple T (emptyMarkedData T.structMap T.ideal T.mult T.boundary))).length
        hJ0.symm hμ0.symm
      exact h3.trans (h1.trans h2)
    have hG1 : coSupport ((phaseOneTail hG hspec hT hdim
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary) hcont).ideal
        (phaseOneTail hG hspec hT hdim
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary) hcont).length) T.mult = ∅ := by
      rw [hid]
      exact hfinal
    have hG2 : coSupport ((phaseOneStep hinv T (recCall T A)
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary)).ideal
        (phaseOneStep hinv T (recCall T A)
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary)).length) T.mult = ∅ := by
      rw [hconcat]
      exact coSupport_concat_top_eq_empty _ _ hinv ht1pos hG1
    have hmaxOn : ∀ (Y : Scheme.{u}) (N : Y.IdealSheafData),
        maxOrderOnNat N (∅ : Set ↥Y) = 0 := by
      intro Y N
      rw [maxOrderOnNat.eq_def]
      simp
    have hnc2 : ¬ PhaseTwoCont T (phaseOneStep hinv T (recCall T A)
        (emptyMarkedData T.structMap T.ideal T.mult T.boundary)) := by
      intro hc
      have h1 : 1 ≤ maxOrderOnNat
          (topNonMonomial T (phaseOneStep hinv T (recCall T A)
            (emptyMarkedData T.structMap T.ideal T.mult T.boundary)))
          (coSupport ((phaseOneStep hinv T (recCall T A)
            (emptyMarkedData T.structMap T.ideal T.mult T.boundary)).ideal
            (phaseOneStep hinv T (recCall T A)
              (emptyMarkedData T.structMap T.ideal T.mult T.boundary)).length) T.mult) := hc
      rw [hG2, hmaxOn] at h1
      omega
    have hnc2' : ¬ PhaseTwoCont T (phaseOne hinv T (recCall T A)) := by
      rw [hphaseOne]
      exact hnc2
    have hp2step : ∀ (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) (j : ℕ),
        ¬ PhaseTwoCont T (phaseTwoLoop hinv T (recCall T A) s j) →
        phaseTwoLoop hinv T (recCall T A) s (j + 1)
          = phaseTwoLoop hinv T (recCall T A) s j := by
      intro s j hj
      simp only [phaseTwoLoop]
      split_ifs with h
      · exact absurd h hj
      · rfl
    have hp2 : ∀ j : ℕ, phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) j
        = phaseOne hinv T (recCall T A) := by
      intro j
      induction j with
      | zero => simp only [phaseTwoLoop]
      | succ j ih =>
          rw [hp2step _ j (by rw [ih]; exact hnc2'), ih]
    have hphaseTwo : phaseTwo hinv T (recCall T A) = phaseOne hinv T (recCall T A) := by
      simp only [phaseTwo]
      exact hp2 _
    have hG3 : coSupport ((phaseTwo hinv T (recCall T A)).ideal
        (phaseTwo hinv T (recCall T A)).length) T.mult = ∅ := by
      rw [hphaseTwo, hphaseOne]
      exact hG2
    have htail3 : (orderRedTail hinv T A).length = 0 := by
      show (MarkedBlowupData.ofMarkedSeq
        (monomialPrincipalization hinv (orderRedMonomialTriple hinv T A))).length = 0
      rw [MarkedBlowupData.ofMarkedSeq_length]
      exact hmon.trivial_of_coSupport_empty _
        (isLocallyMonomialTriple_topTriple_phaseTwo hG hinv hspec hT hdim) hG3
    have hAlg : orderRedAlg hinv T (recCall T A)
        = (orderRedData hinv T (recCall T A)).toMarkedSeq := by
      unfold orderRedAlg
      rw [if_neg hcs]
    rw [hAlg]
    have e1 : ((orderRedData hinv T (recCall T A)).toMarkedSeq).toBlowupSeq.Equiv
        ((phaseTwo hinv T (recCall T A)).toMarkedSeq).toBlowupSeq := by
      rw [orderRedData_eq_concat hinv T A]
      exact MarkedBlowupData.concat_equiv_of_length_zero _ _ hinv htail3
    have e2 : ((phaseTwo hinv T (recCall T A)).toMarkedSeq).toBlowupSeq.Equiv
        ((phaseOneTail hG hspec hT hdim
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary)
          hcont).toMarkedSeq).toBlowupSeq := by
      rw [hphaseTwo, hphaseOne, hconcat]
      exact MarkedBlowupData.empty_concat_equiv T.structMap T.ideal T.mult T.boundary _ hinv
    have e3 : ((phaseOneTail hG hspec hT hdim
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary)
          hcont).toMarkedSeq).toBlowupSeq.Equiv
        (A (phaseOneTriple T
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary))).toBlowupSeq := by
      simp only [phaseOneTail, BlowupData.toMarkedData_toMarkedSeq_toBlowupSeq,
        MarkedBlowupData.ofMarkedSeq_toBlowupData]
      exact BlowupData.ofSeq_toSeq_equiv _
    have e4 : (A (phaseOneTriple T
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary))).toBlowupSeq.Equiv
        (A T).toBlowupSeq :=
      principalization_equiv_of_subst A T
        ((emptyMarkedData T.structMap T.ideal T.mult T.boundary).proj
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary).length ≫ T.structMap)
        (topNonMonomial T (emptyMarkedData T.structMap T.ideal T.mult T.boundary))
        (phaseOneInv T (emptyMarkedData T.structMap T.ideal T.mult T.boundary))
        ((emptyMarkedData T.structMap T.ideal T.mult T.boundary).boundary
          (emptyMarkedData T.structMap T.ideal T.mult T.boundary).length)
        (by rw [emptyMarkedData_proj, Category.id_comp]) hJ0 hμ0 rfl
    exact e1.trans (e2.trans (e3.trans e4))

end Hironaka

end
