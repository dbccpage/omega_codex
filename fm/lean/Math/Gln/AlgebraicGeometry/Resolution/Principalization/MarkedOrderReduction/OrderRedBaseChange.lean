import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderArithmetic
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.Descent.FlatBaseChangeSeq
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.BaseChangeSquare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.GeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderCompareSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderRedAssembly
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderRedStepBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReductionSteps
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PhaseOneLoop
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PhaseTwoLoop
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackCases
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackMarkedTransport
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocal
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocalCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialRelabel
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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

private theorem isNoetherian_obj_of_valid (T : MarkedTriple.{u}) (hT : T.Valid)
    (u : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) (i : ℕ) (hi : i ≤ u.length) :
    AlgebraicGeometry.IsNoetherian (u.obj i) := by
  have hlen : i ≤ u.toMarkedSeq.length := hi.trans_eq (MarkedBlowupData.toMarkedSeq_length u).symm
  have h := MarkedBlowupSeq.isNoetherian_obj effectiveCartierNoComponent hT u.toMarkedSeq i hlen
  rwa [MarkedBlowupData.toMarkedSeq_obj] at h

private theorem nonempty_pullbackComparison_of_length_zero {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hflat : AlgebraicGeometry.Flat g) (sD : BlowupSeq X) (sU : BlowupSeq Y)
    (hD : sD.length = 0) (hU : sU.length = 0) :
    Nonempty (PullbackComparison g sU sD) := by
  have := hflat
  refine ⟨PullbackComparison.ofData (PullbackComparison.markedOrderReductionDef7 g (BlowupData.ofSeq sD) ?_
    (BlowupData.ofSeq sU) ?_)⟩
  · intro i hi
    rw [BlowupData.ofSeq_length sD, hD] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · exact (BlowupData.ofSeq_length sU).trans hU

private theorem phaseOneLoop_zero_length (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : (S : MarkedTriple.{u}) → S.dim ≤ T.dim → S.Seq) :
    (phaseOneLoop hinv T rc 0).toMarkedSeq.toBlowupSeq.length = 0 := by
  have h : (phaseOneLoop hinv T rc 0).length = 0 := by
    rw [phaseOneLoop_zero, emptyMarkedData_length]
  exact (MarkedBlowupData.toMarkedSeq_length (phaseOneLoop hinv T rc 0)).trans h

private theorem remarkSeq_ne_none {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupData p I m E) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (σ : MarkedBlowupSeq (s.proj s.length ≫ p) J μ (s.boundary s.length))
    (hm : (MarkedBlowupData.ofMarkedSeq σ).IsMarked (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length)) :
    remarkSeq s J μ σ ≠ none := by
  have he : remarkSeq s J μ σ = some ((MarkedBlowupData.ofMarkedSeq σ).toMarkedData
      (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) hm) := by
    unfold remarkSeq
    exact dif_pos hm
  rw [he]
  exact Option.some_ne_none _

private theorem topTransport_of_flat {k k' : Type u} [Field k] [Field k'] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')} {g : Y ⟶ X}
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : MarkedBlowupData p I m E) (s' : MarkedBlowupData q I' m' E') (hm : m' = m)
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (hflat : AlgebraicGeometry.Flat g)
    (hI : I' = I.comap g)
    (hE : MarkedTriple.BoundaryEquiv E' (E.map fun D => D.comap g))
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j)) :
    s'.ideal s'.length = (s.ideal s.length).comap c.topMap ∧
      MarkedTriple.BoundaryEquiv (s'.boundary s'.length)
        ((s.boundary s.length).map fun D => D.comap c.topMap) := by
  subst hm
  have := hflat
  exact PullbackComparison.topTransport_data s s' c hI hE hN hN'

private theorem phaseOneStep_comparison_cases (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    (n : ℕ) (A B : Principalization.{u}) (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    (T T' : MarkedTriple.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid) (hT' : T'.Valid) (hdim : T.dim ≤ n) (hdim' : T'.dim ≤ n)
    (hmult : T'.mult = T.mult) (hideal : T'.ideal = T.ideal.comap g)
    (hbdry : MarkedTriple.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : BaseChangeHyp hinv A n T g T'.base T'.structMap)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (s' : MarkedBlowupData T'.structMap T'.ideal T'.mult T'.boundary)
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (hcont : PhaseOneCont T s) :
    (PhaseOneCont T' s' ∧ Nonempty (PullbackComparison g
        (phaseOneStep hinv T' (recCall T' A) s').toMarkedSeq.toBlowupSeq
        (phaseOneStep hinv T (recCall T A) s).toMarkedSeq.toBlowupSeq)) ∨
      Nonempty (PullbackComparison g s'.toMarkedSeq.toBlowupSeq
        (phaseOneStep hinv T (recCall T A) s).toMarkedSeq.toBlowupSeq) := by
  classical
  obtain ⟨htopIdeal, htopBdry⟩ :=
    topTransport_of_flat s s' hmult c hbc.flat hideal hbdry
      (isNoetherian_obj_of_valid T hT s) (isNoetherian_obj_of_valid T' hT' s')
  have hle : phaseOneInv T' s' ≤ phaseOneInv T s :=
    phaseOneInv_le_of_comparison hG hinv n A T T' g hT hT' hdim hdim' hmult hideal hbdry hbc
      s s' c htopIdeal htopBdry
  have hNM : topNonMonomial T' s' = (topNonMonomial T s).comap c.topMap :=
    topNonMonomial_comap_topMap_of_baseChange hG hinv n A T T' g hT hT' hdim hdim' hmult hideal
      hbdry hbc s s' c htopIdeal htopBdry
  have hJ : (topTriple T s (topNonMonomial T s) (phaseOneInv T s)).Valid :=
    phaseOneTriple_valid hG hT s hcont
  have hskip : coSupport ((topNonMonomial T s).comap c.topMap) (phaseOneInv T s) = ∅ →
      Nonempty (PullbackComparison g s'.toMarkedSeq.toBlowupSeq
        (phaseOneStep hinv T (recCall T A) s).toMarkedSeq.toBlowupSeq) := by
    intro hempty
    have hL : phaseOneStep hinv T (recCall T A) s
        = callStep hinv T (recCall T A) s (topNonMonomial T s) (phaseOneInv T s) := rfl
    rw [hL]
    exact callStep_skip_nonempty_pullbackComparison hG hinv n A B hspec T T' g hT hT' hdim hdim'
      hmult hideal hbdry hbc s s' c htopIdeal htopBdry (topNonMonomial T s) (phaseOneInv T s)
      hJ hempty
  by_cases hcont' : PhaseOneCont T' s'
  · by_cases heq : phaseOneInv T' s' = phaseOneInv T s
    · refine Or.inl ⟨hcont', ?_⟩
      refine phaseOneStep_nonempty_pullbackComparison hG hinv n A B hspec T T' g hT hT' hdim
        hdim' hmult hideal hbdry hbc s s' c htopIdeal htopBdry hcont hcont' heq ?_
      intro h h'
      refine iff_of_false ?_ ?_
      · exact remarkSeq_ne_none s (topNonMonomial T s) (phaseOneInv T s) _
          (isMarked_phaseOneCall hG hspec hT hdim s hcont)
      · have hmkU := isMarked_phaseOneCall hG hspec hT' hdim' s' hcont'
        rw [hNM, heq] at hmkU
        exact remarkSeq_ne_none s' ((topNonMonomial T s).comap c.topMap) (phaseOneInv T s) _
          hmkU
    · refine Or.inr (hskip ?_)
      exact coSupport_topNonMonomial_comap_eq_empty_of_phaseOneInv_lt hG hinv n A T T' g hT hT'
        hdim hdim' hmult hideal hbdry hbc s s' c htopIdeal htopBdry (lt_of_le_of_ne hle heq)
  · refine Or.inr (hskip ?_)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact coSupport_topNonMonomial_comap_eq_empty_of_phaseOneInv_lt hG hinv n A T T' g hT hT'
        hdim hdim' hmult hideal hbdry hbc s s' c htopIdeal htopBdry hlt
    · have h1 : T'.mult ≤ phaseOneInv T' s' := by
        rw [hmult, heq]
        exact ((phaseOneCont_iff T s).1 hcont).1
      have h2 : ¬ (coSupport (topNonMonomial T' s') (phaseOneInv T' s')).Nonempty := fun hx =>
        hcont' ((phaseOneCont_iff T' s').2 ⟨h1, hx⟩)
      have h3 := Set.not_nonempty_iff_eq_empty.mp h2
      rw [hNM, heq] at h3
      exact h3

theorem phaseOneLoop_exists_pullbackComparison (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    (n : ℕ) (A B : Principalization.{u}) (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    (T T' : MarkedTriple.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid) (hT' : T'.Valid) (hdim : T.dim ≤ n) (hdim' : T'.dim ≤ n)
    (hmult : T'.mult = T.mult) (hideal : T'.ideal = T.ideal.comap g)
    (hbdry : MarkedTriple.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : BaseChangeHyp hinv A n T g T'.base T'.structMap) (f : ℕ) :
    ∃ (f' : ℕ) (c : PullbackComparison g
        (phaseOneLoop hinv T' (recCall T' A) f').toMarkedSeq.toBlowupSeq
        (phaseOneLoop hinv T (recCall T A) f).toMarkedSeq.toBlowupSeq),
      (phaseOneLoop hinv T' (recCall T' A) f').ideal
          (phaseOneLoop hinv T' (recCall T' A) f').length =
        ((phaseOneLoop hinv T (recCall T A) f).ideal
          (phaseOneLoop hinv T (recCall T A) f).length).comap c.topMap ∧
      MarkedTriple.BoundaryEquiv
        ((phaseOneLoop hinv T' (recCall T' A) f').boundary
          (phaseOneLoop hinv T' (recCall T' A) f').length)
        (((phaseOneLoop hinv T (recCall T A) f).boundary
          (phaseOneLoop hinv T (recCall T A) f).length).map fun D => D.comap c.topMap) := by
  classical
  have key : ∀ j : ℕ, ∃ f' : ℕ, Nonempty (PullbackComparison g
      (phaseOneLoop hinv T' (recCall T' A) f').toMarkedSeq.toBlowupSeq
      (phaseOneLoop hinv T (recCall T A) j).toMarkedSeq.toBlowupSeq) := by
    intro j
    induction j with
    | zero =>
        exact ⟨0, nonempty_pullbackComparison_of_length_zero g hbc.flat _ _
          (phaseOneLoop_zero_length hinv T (recCall T A))
          (phaseOneLoop_zero_length hinv T' (recCall T' A))⟩
    | succ j ih =>
        obtain ⟨f', hc⟩ := ih
        obtain ⟨c⟩ := hc
        by_cases hcont : PhaseOneCont T (phaseOneLoop hinv T (recCall T A) j)
        · rcases phaseOneStep_comparison_cases hG hinv n A B hspec T T' g hT hT' hdim hdim' hmult
            hideal hbdry hbc (phaseOneLoop hinv T (recCall T A) j)
            (phaseOneLoop hinv T' (recCall T' A) f') c hcont with ⟨hcont', hcmp⟩ | hcmp
          · refine ⟨f' + 1, ?_⟩
            rw [phaseOneLoop_succ_of_cont hinv T (recCall T A) j hcont,
              phaseOneLoop_succ_of_cont hinv T' (recCall T' A) f' hcont']
            exact hcmp
          · refine ⟨f', ?_⟩
            rw [phaseOneLoop_succ_of_cont hinv T (recCall T A) j hcont]
            exact hcmp
        · refine ⟨f', ?_⟩
          rw [phaseOneLoop_succ_of_not_cont hinv T (recCall T A) j hcont]
          exact ⟨c⟩
  obtain ⟨f', hc⟩ := key f
  obtain ⟨c⟩ := hc
  refine ⟨f', c, ?_⟩
  exact topTransport_of_flat (phaseOneLoop hinv T (recCall T A) f)
    (phaseOneLoop hinv T' (recCall T' A) f') hmult c hbc.flat hideal hbdry
    (isNoetherian_obj_of_valid T hT (phaseOneLoop hinv T (recCall T A) f))
    (isNoetherian_obj_of_valid T' hT' (phaseOneLoop hinv T' (recCall T' A) f'))

private theorem topTransport_of_valid (T T' : MarkedTriple.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid) (hT' : T'.Valid) (hflat : AlgebraicGeometry.Flat g)
    (hmult : T'.mult = T.mult) (hideal : T'.ideal = T.ideal.comap g)
    (hbdry : MarkedTriple.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (s' : MarkedBlowupData T'.structMap T'.ideal T'.mult T'.boundary)
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq) :
    s'.ideal s'.length = (s.ideal s.length).comap c.topMap ∧
      MarkedTriple.BoundaryEquiv (s'.boundary s'.length)
        ((s.boundary s.length).map fun D => D.comap c.topMap) := by
  have hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i) := by
    intro i hi
    have h := MarkedBlowupSeq.isNoetherian_obj effectiveCartierNoComponent hT s.toMarkedSeq i
      (by rw [MarkedBlowupData.toMarkedSeq_length]; exact hi)
    rwa [MarkedBlowupData.toMarkedSeq_obj] at h
  have hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j) := by
    intro j hj
    have h := MarkedBlowupSeq.isNoetherian_obj effectiveCartierNoComponent hT' s'.toMarkedSeq j
      (by rw [MarkedBlowupData.toMarkedSeq_length]; exact hj)
    rwa [MarkedBlowupData.toMarkedSeq_obj] at h
  exact topTransport_of_flat s s' hmult c hflat hideal hbdry hN hN'

private theorem remarkSeq_phaseTwoCall_ne_none (hG : GeomInputs.{u}) (T : MarkedTriple.{u})
    (hT : T.Valid) (A : Principalization.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (hcont : PhaseTwoCont T s) (K : (s.obj s.length).IdealSheafData) (ν : ℕ)
    (hK : phaseTwoIdeal T s = K) (hν : T.mult * phaseTwoInv T s = ν)
    (h : (topTriple T s K ν).dim ≤ T.dim) :
    ¬ (remarkSeq s K ν (recCall T A (topTriple T s K ν) h) = none) := by
  subst hK
  subst hν
  exact remarkSeq_ne_none s (phaseTwoIdeal T s) (T.mult * phaseTwoInv T s)
    (recCall T A (topTriple T s (phaseTwoIdeal T s) (T.mult * phaseTwoInv T s)) h)
    (isMarked_phaseTwoCall hG hT A s hcont)

private theorem phaseOne_nonempty_comparison (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    (n : ℕ) (A B : Principalization.{u}) (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    (T T' : MarkedTriple.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid) (hT' : T'.Valid) (hdim : T.dim ≤ n) (hdim' : T'.dim ≤ n)
    (hmult : T'.mult = T.mult) (hideal : T'.ideal = T.ideal.comap g)
    (hbdry : MarkedTriple.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : BaseChangeHyp hinv A n T g T'.base T'.structMap) :
    Nonempty (PullbackComparison g
      (phaseOne hinv T' (recCall T' A)).toMarkedSeq.toBlowupSeq
      (phaseOne hinv T (recCall T A)).toMarkedSeq.toBlowupSeq) := by
  obtain ⟨f₁, c, hI, hB⟩ := phaseOneLoop_exists_pullbackComparison hG hinv n A B hspec T T' g hT
    hT' hdim hdim' hmult hideal hbdry hbc (maxOrderNat (nonMonomialPart T.boundary T.ideal) + 1)
  have hlow : phaseOneLoop hinv T (recCall T A)
      (maxOrderNat (nonMonomialPart T.boundary T.ideal) + 1) = phaseOne hinv T (recCall T A) :=
    (phaseOne_eq hinv T (recCall T A)).symm
  have hncT : ¬ PhaseOneCont T (phaseOneLoop hinv T (recCall T A)
      (maxOrderNat (nonMonomialPart T.boundary T.ideal) + 1)) := by
    rw [hlow]
    exact not_phaseOneCont_phaseOne hG hinv hspec hT hdim
  have hncT' : ¬ PhaseOneCont T' (phaseOneLoop hinv T' (recCall T' A) f₁) := by
    intro hc
    exact hncT (phaseOneCont_of_comparison hG hinv n A T T' g hT hT' hdim hdim' hmult hideal
      hbdry hbc
      (phaseOneLoop hinv T (recCall T A) (maxOrderNat (nonMonomialPart T.boundary T.ideal) + 1))
      (phaseOneLoop hinv T' (recCall T' A) f₁) c hI hB hc)
  have h1 : phaseOneLoop hinv T' (recCall T' A)
      (max f₁ (maxOrderNat (nonMonomialPart T'.boundary T'.ideal) + 1))
      = phaseOneLoop hinv T' (recCall T' A) f₁ :=
    phaseOneLoop_eq_of_not_cont hinv T' (recCall T' A) f₁ hncT'
      (max f₁ (maxOrderNat (nonMonomialPart T'.boundary T'.ideal) + 1)) (le_max_left _ _)
  have h2 : phaseOneLoop hinv T' (recCall T' A)
      (max f₁ (maxOrderNat (nonMonomialPart T'.boundary T'.ideal) + 1))
      = phaseOne hinv T' (recCall T' A) :=
    phaseOneLoop_eq_phaseOne_of_le hG hinv hspec hT' hdim'
      (max f₁ (maxOrderNat (nonMonomialPart T'.boundary T'.ideal) + 1)) (le_max_right _ _)
  have hup : phaseOneLoop hinv T' (recCall T' A) f₁ = phaseOne hinv T' (recCall T' A) :=
    h1.symm.trans h2
  refine ⟨?_⟩
  rw [← hup, ← hlow]
  exact c

theorem phaseTwoLoop_exists_pullbackComparison (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    (n : ℕ) (A B : Principalization.{u}) (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    (T T' : MarkedTriple.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid) (hT' : T'.Valid) (hdim : T.dim ≤ n) (hdim' : T'.dim ≤ n)
    (hmult : T'.mult = T.mult) (hideal : T'.ideal = T.ideal.comap g)
    (hbdry : MarkedTriple.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : BaseChangeHyp hinv A n T g T'.base T'.structMap) (f : ℕ) :
    ∃ (f' : ℕ) (c : PullbackComparison g
        (phaseTwoLoop hinv T' (recCall T' A) (phaseOne hinv T' (recCall T' A))
          f').toMarkedSeq.toBlowupSeq
        (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A))
          f).toMarkedSeq.toBlowupSeq),
      (phaseTwoLoop hinv T' (recCall T' A) (phaseOne hinv T' (recCall T' A)) f').ideal
          (phaseTwoLoop hinv T' (recCall T' A) (phaseOne hinv T' (recCall T' A)) f').length =
        ((phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) f).ideal
          (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) f).length).comap
            c.topMap ∧
      MarkedTriple.BoundaryEquiv
        ((phaseTwoLoop hinv T' (recCall T' A) (phaseOne hinv T' (recCall T' A)) f').boundary
          (phaseTwoLoop hinv T' (recCall T' A) (phaseOne hinv T' (recCall T' A)) f').length)
        (((phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) f).boundary
          (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) f).length).map
            fun D => D.comap c.topMap) := by
  have hflat : AlgebraicGeometry.Flat g := hbc.flat
  have key : ∀ m : ℕ, ∃ f' : ℕ, Nonempty (PullbackComparison g
      (phaseTwoLoop hinv T' (recCall T' A) (phaseOne hinv T' (recCall T' A))
        f').toMarkedSeq.toBlowupSeq
      (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A))
        m).toMarkedSeq.toBlowupSeq) := by
    intro m
    induction m with
    | zero =>
        exact ⟨0, phaseOne_nonempty_comparison hG hinv n A B hspec T T' g hT hT' hdim hdim' hmult
          hideal hbdry hbc⟩
    | succ m ih =>
        obtain ⟨f₁, hc⟩ := ih
        obtain ⟨c⟩ := hc
        by_cases hcont : PhaseTwoCont T
            (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) m)
        · obtain ⟨hI, hB⟩ := topTransport_of_valid T T' g hT hT' hflat hmult hideal hbdry
            (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) m)
            (phaseTwoLoop hinv T' (recCall T' A) (phaseOne hinv T' (recCall T' A)) f₁) c
          have hstepL := phaseTwoLoop_succ_of_cont hinv T (recCall T A)
            (phaseOne hinv T (recCall T A)) m hcont
          have hle := phaseTwoInv_le_of_comparison hG hinv n A T T' g hT hT' hdim hdim' hmult
            hideal hbdry hbc
            (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) m)
            (phaseTwoLoop hinv T' (recCall T' A) (phaseOne hinv T' (recCall T' A)) f₁) c hI hB
          rcases hle.lt_or_eq with hlt | heq
          · have hJ := phaseTwoTriple_valid hG hT
              (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) m) hcont
            have hempty := coSupport_phaseTwoIdeal_comap_eq_empty_of_phaseTwoInv_lt hG hinv n A
              T T' g hT hT' hdim hdim' hmult hideal hbdry hbc
              (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) m)
              (phaseTwoLoop hinv T' (recCall T' A) (phaseOne hinv T' (recCall T' A)) f₁) c hI hB
              hlt
            refine ⟨f₁, ?_⟩
            rw [hstepL]
            exact callStep_skip_nonempty_pullbackComparison hG hinv n A B hspec T T' g hT hT'
              hdim hdim' hmult hideal hbdry hbc
              (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) m)
              (phaseTwoLoop hinv T' (recCall T' A) (phaseOne hinv T' (recCall T' A)) f₁) c hI hB
              (phaseTwoIdeal T
                (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) m))
              (T.mult * phaseTwoInv T
                (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) m)) hJ hempty
          · have hcont1 : (1 : ℕ) ≤ phaseTwoInv T
                (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) m) := hcont
            have hcont' : PhaseTwoCont T'
                (phaseTwoLoop hinv T' (recCall T' A) (phaseOne hinv T' (recCall T' A)) f₁) := by
              show (1 : ℕ) ≤ phaseTwoInv T'
                (phaseTwoLoop hinv T' (recCall T' A) (phaseOne hinv T' (recCall T' A)) f₁)
              exact le_trans hcont1 heq.ge
            have hid' := phaseTwoIdeal_comap_topMap_of_comparison hG hinv n A T T' g hT hT' hdim
              hdim' hmult hideal hbdry hbc
              (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) m)
              (phaseTwoLoop hinv T' (recCall T' A) (phaseOne hinv T' (recCall T' A)) f₁) c hI hB
              heq
            have hmu' : T'.mult * phaseTwoInv T'
                (phaseTwoLoop hinv T' (recCall T' A) (phaseOne hinv T' (recCall T' A)) f₁)
                = T.mult * phaseTwoInv T
                  (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) m) := by
              rw [hmult, heq]
            refine ⟨f₁ + 1, ?_⟩
            rw [hstepL, phaseTwoLoop_succ_of_cont hinv T' (recCall T' A)
              (phaseOne hinv T' (recCall T' A)) f₁ hcont']
            refine phaseTwoStep_nonempty_pullbackComparison hG hinv n A B hspec T T' g hT hT'
              hdim hdim' hmult hideal hbdry hbc
              (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) m)
              (phaseTwoLoop hinv T' (recCall T' A) (phaseOne hinv T' (recCall T' A)) f₁) c hI hB
              hcont hcont' heq ?_
            intro h h'
            refine iff_of_false ?_ ?_
            · exact remarkSeq_phaseTwoCall_ne_none hG T hT A
                (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) m) hcont
                (phaseTwoIdeal T
                  (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) m))
                (T.mult * phaseTwoInv T
                  (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) m))
                rfl rfl h
            · exact remarkSeq_phaseTwoCall_ne_none hG T' hT' A
                (phaseTwoLoop hinv T' (recCall T' A) (phaseOne hinv T' (recCall T' A)) f₁) hcont'
                ((phaseTwoIdeal T
                  (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) m)).comap
                    c.topMap)
                (T.mult * phaseTwoInv T
                  (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) m))
                hid' hmu' h'
        · refine ⟨f₁, ?_⟩
          rw [phaseTwoLoop_succ_of_not_cont hinv T (recCall T A)
            (phaseOne hinv T (recCall T A)) m hcont]
          exact ⟨c⟩
  obtain ⟨f', hn⟩ := key f
  obtain ⟨c⟩ := hn
  exact ⟨f', c, topTransport_of_valid T T' g hT hT' hflat hmult hideal hbdry
    (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A)) f)
    (phaseTwoLoop hinv T' (recCall T' A) (phaseOne hinv T' (recCall T' A)) f') c⟩

private theorem structMap_base_mem_coSupport (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    (T : MarkedTriple.{u}) (hT : T.Valid) (σ : T.Seq)
    (j : ℕ) (hj : j ≤ σ.toBlowupSeq.length) (z : ↥(σ.toBlowupSeq.obj j))
    (hz : z ∈ coSupport (σ.ideal j) T.mult) :
    (σ.toBlowupSeq.structMap j).base z ∈ coSupport T.ideal T.mult := by
  have hval : ∀ l ≤ σ.toBlowupSeq.length, (T.level σ l).Valid := by
    intro l hl
    exact hG.monomialInputs.level_valid T hT σ l hl
  have hsub := MarkedBlowupSeq.coSupport_subset_preimage_down
    (orderComapOffExceptional_of_monomialGeomInputs hG.monomialInputs)
    T σ hval T.mult le_rfl 0 j (Nat.zero_le j) hj
  have h0 : (σ.toBlowupSeq.down (Nat.zero_le j)).base z ∈ coSupport (σ.ideal 0) T.mult := hsub hz
  rw [σ.ideal_zero, hinv.coSupport_comap σ.toBlowupSeq.isoZero T.ideal T.mult] at h0
  have hcomp : (σ.toBlowupSeq.structMap j).base z
      = (σ.toBlowupSeq.isoZero.hom).base ((σ.toBlowupSeq.down (Nat.zero_le j)).base z) := by
    rw [BlowupSeq.structMap_def]
    simp
  rw [hcomp]
  exact h0

private theorem nonempty_pullbackComparison_of_dead {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hflat : AlgebraicGeometry.Flat g) (sD : BlowupSeq X) (sU : BlowupSeq Y)
    (hU : sU.length = 0)
    (hdead : ∀ i : ℕ, i < sD.length → ∀ z : ↥(sD.obj i), z ∈ (sD.center i).support →
      ∀ y : ↥Y, g.base y ≠ (sD.structMap i).base z) :
    Nonempty (PullbackComparison g sU sD) := by
  have := hflat
  refine ⟨PullbackComparison.ofData (PullbackComparison.markedOrderReductionDef7 g (BlowupData.ofSeq sD) ?_
    (BlowupData.ofSeq sU) ?_)⟩
  · intro i hi z hz y
    rw [BlowupData.ofSeq_length sD] at hi
    have hproj : (BlowupData.ofSeq sD).proj i = sD.structMap i :=
      (BlowupData.toSeq_structMap (BlowupData.ofSeq sD) i).symm.trans
        (BlowupData.structMap_toSeq_ofSeq sD i)
    rw [hproj]
    exact hdead i hi z hz y
  · exact (BlowupData.ofSeq_length sU).trans hU

private theorem exists_topTransport_congr {T T' : MarkedTriple.{u}} (g : T'.scheme ⟶ T.scheme)
    (S₁ S₂ : MarkedBlowupData T'.structMap T'.ideal T'.mult T'.boundary)
    (R₁ R₂ : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (hS : S₁ = S₂) (hR : R₁ = R₂)
    (hex : ∃ c : PullbackComparison g S₁.toMarkedSeq.toBlowupSeq R₁.toMarkedSeq.toBlowupSeq,
      S₁.ideal S₁.length = (R₁.ideal R₁.length).comap c.topMap ∧
      MarkedTriple.BoundaryEquiv (S₁.boundary S₁.length)
        ((R₁.boundary R₁.length).map fun D => D.comap c.topMap)) :
    ∃ c : PullbackComparison g S₂.toMarkedSeq.toBlowupSeq R₂.toMarkedSeq.toBlowupSeq,
      S₂.ideal S₂.length = (R₂.ideal R₂.length).comap c.topMap ∧
      MarkedTriple.BoundaryEquiv (S₂.boundary S₂.length)
        ((R₂.boundary R₂.length).map fun D => D.comap c.topMap) := by
  subst hS
  subst hR
  exact hex

private theorem isLocallyMonomialTriple_topTriple_congr (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (J K : (s.obj s.length).IdealSheafData) (μ ν : ℕ) (hJK : J = K) (hμν : μ = ν)
    (h : MonomialStep.IsLocallyMonomialTriple (topTriple T s J μ)) :
    MonomialStep.IsLocallyMonomialTriple (topTriple T s K ν) := by
  subst hJK
  subst hμν
  exact h

private theorem isPullbackSeq_monomialPrincipalization_congr (hinv : IsoInvariance.{u})
    (T T' : MarkedTriple.{u})
    (S : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (S' : MarkedBlowupData T'.structMap T'.ideal T'.mult T'.boundary)
    (f : S'.obj S'.length ⟶ S.obj S.length)
    (J : (S.obj S.length).IdealSheafData) (μ : ℕ)
    (K₁ K₂ : (S'.obj S'.length).IdealSheafData) (ν₁ ν₂ : ℕ)
    (hK : K₁ = K₂) (hν : ν₁ = ν₂)
    (h : IsPullbackSeq f (monomialPrincipalization hinv (topTriple T' S' K₁ ν₁)).toBlowupSeq
      (monomialPrincipalization hinv (topTriple T S J μ)).toBlowupSeq) :
    IsPullbackSeq f (monomialPrincipalization hinv (topTriple T' S' K₂ ν₂)).toBlowupSeq
      (monomialPrincipalization hinv (topTriple T S J μ)).toBlowupSeq := by
  subst hK
  subst hν
  exact h

private theorem isPullbackSeq_monomialPrincipalization_of_comparison (hinv : IsoInvariance.{u})
    (hmg : MonomialGeomInputs.{u})
    (n : ℕ) (A : Principalization.{u}) (T T' : MarkedTriple.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid) (hbc : BaseChangeHyp hinv A n T g T'.base T'.structMap)
    (S : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (S' : MarkedBlowupData T'.structMap T'.ideal T'.mult T'.boundary)
    (c : PullbackComparison g S'.toMarkedSeq.toBlowupSeq S.toMarkedSeq.toBlowupSeq)
    (hmult : T'.mult = T.mult)
    (htopI : S'.ideal S'.length = (S.ideal S.length).comap c.topMap)
    (htopB : MarkedTriple.BoundaryEquiv (S'.boundary S'.length)
      ((S.boundary S.length).map fun D => D.comap c.topMap))
    (hmonLow : MonomialStep.IsLocallyMonomialTriple (topTriple T S (S.ideal S.length) T.mult))
    (hmonUp : MonomialStep.IsLocallyMonomialTriple
      (topTriple T' S' (S'.ideal S'.length) T'.mult)) :
    IsPullbackSeq c.topMap
      (monomialPrincipalization hinv (topTriple T' S' (S'.ideal S'.length) T'.mult)).toBlowupSeq
      (monomialPrincipalization hinv (topTriple T S (S.ideal S.length) T.mult)).toBlowupSeq := by
  have hdimS := MonomialGeomInputs.schemeDim_top_le_dim hmg T hT S
  have hvalS := MonomialGeomInputs.topLevel_valid hmg T hT S
  have hmonUp' : MonomialStep.IsLocallyMonomialTriple
      (topTriple T' S' ((S.ideal S.length).comap c.topMap) T.mult) :=
    isLocallyMonomialTriple_topTriple_congr T' S' (S'.ideal S'.length)
      ((S.ideal S.length).comap c.topMap) T'.mult T.mult htopI hmult hmonUp
  have hmain := hbc.monomialBody (PullbackComparison.stepSquare g S S' c hdimS hvalS) hmonLow
    (S'.boundary S'.length) htopB.symm hmonUp'
  exact isPullbackSeq_monomialPrincipalization_congr hinv T T' S S' c.topMap (S.ideal S.length)
    T.mult ((S.ideal S.length).comap c.topMap) (S'.ideal S'.length) T.mult T'.mult htopI.symm
    hmult.symm hmain

private theorem orderRedAlg_isPullbackSeq_of_baseChange (hG : GeomInputs.{u})
    (hinv : IsoInvariance.{u}) (n : ℕ)
    (A B : Principalization.{u}) (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    (T T' : MarkedTriple.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid) (hT' : T'.Valid) (hdim : T.dim ≤ n) (hdim' : T'.dim ≤ n)
    (hmult : T'.mult = T.mult) (hideal : T'.ideal = T.ideal.comap g)
    (hbdry : MarkedTriple.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : BaseChangeHyp hinv A n T g T'.base T'.structMap) :
    IsPullbackSeq g (orderRedAlg hinv T' (recCall T' A)).toBlowupSeq
      (orderRedAlg hinv T (recCall T A)).toBlowupSeq := by
  classical
  by_cases hemp : coSupport T'.ideal T'.mult = ∅
  · have hU : (orderRedAlg hinv T' (recCall T' A)).toBlowupSeq.length = 0 :=
      orderRedAlg_length_eq_zero_of_coSupport_empty hinv T' A hemp
    have hdead : ∀ i : ℕ, i < (orderRedAlg hinv T (recCall T A)).toBlowupSeq.length →
        ∀ z : ↥((orderRedAlg hinv T (recCall T A)).toBlowupSeq.obj i),
          z ∈ ((orderRedAlg hinv T (recCall T A)).toBlowupSeq.center i).support →
          ∀ y : ↥T'.scheme,
            g.base y ≠ ((orderRedAlg hinv T (recCall T A)).toBlowupSeq.structMap i).base z := by
      intro i hi z hz y hcon
      have hz' : z ∈ coSupport ((orderRedAlg hinv T (recCall T A)).ideal i) T.mult :=
        (orderRedAlg hinv T (recCall T A)).center_order i hi hz
      have hkey := structMap_base_mem_coSupport hG hinv T hT (orderRedAlg hinv T (recCall T A)) i
        (le_of_lt hi) z hz'
      rw [← hcon] at hkey
      have hordy := orderAt_comap_baseChange hinv A n T hT g T'.base T'.structMap hbc T.ideal y
      have hmem : y ∈ coSupport T'.ideal T'.mult := by
        rw [mem_coSupport_iff, hideal, hmult, hordy]
        exact (mem_coSupport_iff T.ideal T.mult (g.base y)).1 hkey
      rw [hemp] at hmem
      simp only [Set.mem_empty_iff_false] at hmem
    obtain ⟨cc⟩ := nonempty_pullbackComparison_of_dead g hbc.flat
      (orderRedAlg hinv T (recCall T A)).toBlowupSeq
      (orderRedAlg hinv T' (recCall T' A)).toBlowupSeq hU hdead
    exact cc.isPullbackSeq
  · have hT'ne : (coSupport T'.ideal T'.mult).Nonempty := Set.nonempty_iff_ne_empty.2 hemp
    have hTne : (coSupport T.ideal T.mult).Nonempty := by
      rcases Set.eq_empty_or_nonempty (coSupport T.ideal T.mult) with h | h
      · exfalso
        apply hemp
        rw [hideal, hmult]
        exact coSupport_comap_eq_empty_of_baseChange hinv A n T hT g T'.base T'.structMap hbc h
      · exact h
    obtain ⟨f', hc⟩ := phaseTwoLoop_exists_pullbackComparison hG hinv n A B hspec T T' g hT hT'
      hdim hdim' hmult hideal hbdry hbc (phaseTwoInv T (phaseOne hinv T (recCall T A)) + 1)
    have hlowStop : ¬ PhaseTwoCont T
        (phaseTwoLoop hinv T (recCall T A) (phaseOne hinv T (recCall T A))
          (phaseTwoInv T (phaseOne hinv T (recCall T A)) + 1)) := by
      rw [← phaseTwo_eq hinv T (recCall T A)]
      exact not_phaseTwoCont_phaseTwo hG hinv hspec hT hdim
    have hupStop : ¬ PhaseTwoCont T'
        (phaseTwoLoop hinv T' (recCall T' A) (phaseOne hinv T' (recCall T' A)) f') := by
      obtain ⟨c0, h1, h2⟩ := hc
      intro hcont
      exact hlowStop (phaseTwoCont_of_comparison hG hinv n A T T' g hT hT' hdim hdim' hmult
        hideal hbdry hbc _ _ c0 h1 h2 hcont)
    have hstop' : ¬ PhaseTwoCont T'
        (phaseTwoLoop hinv T' (recCall T' A) (phaseOne hinv T' (recCall T' A))
          (phaseTwoInv T' (phaseOne hinv T' (recCall T' A)) + 1)) := by
      rw [← phaseTwo_eq hinv T' (recCall T' A)]
      exact not_phaseTwoCont_phaseTwo hG hinv hspec hT' hdim'
    have hupEq : phaseTwoLoop hinv T' (recCall T' A) (phaseOne hinv T' (recCall T' A)) f'
        = phaseTwo hinv T' (recCall T' A) := by
      rw [phaseTwo_eq hinv T' (recCall T' A)]
      rcases le_total f' (phaseTwoInv T' (phaseOne hinv T' (recCall T' A)) + 1) with h | h
      · exact (phaseTwoLoop_eq_of_not_cont hinv T' (recCall T' A)
          (phaseOne hinv T' (recCall T' A)) f' hupStop _ h).symm
      · exact phaseTwoLoop_eq_of_not_cont hinv T' (recCall T' A)
          (phaseOne hinv T' (recCall T' A)) _ hstop' f' h
    obtain ⟨c, htopI, htopB⟩ := exists_topTransport_congr g _ _ _ _ hupEq
      (phaseTwo_eq hinv T (recCall T A)).symm hc
    have hmonLow : MonomialStep.IsLocallyMonomialTriple
        (topTriple T (phaseTwo hinv T (recCall T A))
          ((phaseTwo hinv T (recCall T A)).ideal (phaseTwo hinv T (recCall T A)).length) T.mult) :=
      isLocallyMonomialTriple_topTriple_phaseTwo hG hinv hspec hT hdim
    have hmonUp : MonomialStep.IsLocallyMonomialTriple
        (topTriple T' (phaseTwo hinv T' (recCall T' A))
          ((phaseTwo hinv T' (recCall T' A)).ideal
            (phaseTwo hinv T' (recCall T' A)).length) T'.mult) :=
      isLocallyMonomialTriple_topTriple_phaseTwo hG hinv hspec hT' hdim'
    have hIP := isPullbackSeq_monomialPrincipalization_of_comparison hinv hG.monomialInputs n A
      T T' g hT hbc (phaseTwo hinv T (recCall T A)) (phaseTwo hinv T' (recCall T' A)) c hmult
      htopI htopB hmonLow hmonUp
    obtain ⟨cc⟩ := hIP.nonemptyPullbackComparison
    rw [orderRedAlg_eq hinv T (recCall T A) hTne, orderRedAlg_eq hinv T' (recCall T' A) hT'ne,
      orderRedData_eq_concat hinv T A, orderRedData_eq_concat hinv T' A]
    exact isPullbackSeq_concat_marked_two g (phaseTwo hinv T (recCall T A)) (orderRedTail hinv T A)
      (phaseTwo hinv T' (recCall T' A)) (orderRedTail hinv T' A) hinv c
      (PullbackComparison.toData cc)

theorem orderRedAlg_isPullbackSeq_mk (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u}) (n : ℕ)
    (A B : Principalization.{u}) (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    (T : MarkedTriple.{u}) (hT : T.Valid) (hdim : T.dim ≤ n)
    {Y : Scheme.{u}} (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hE : MarkedTriple.BoundaryEquiv E' (T.boundary.map fun D => D.comap g))
    (hT' : (MarkedTriple.mk k' Y q (T.ideal.comap g) T.mult E').Valid)
    (hdim' : (MarkedTriple.mk k' Y q (T.ideal.comap g) T.mult E').dim ≤ n)
    (hbc : BaseChangeHyp hinv A n T g k' q) :
    IsPullbackSeq g
      (orderRedAlg hinv (MarkedTriple.mk k' Y q (T.ideal.comap g) T.mult E')
        (recCall (MarkedTriple.mk k' Y q (T.ideal.comap g) T.mult E') A)).toBlowupSeq
      (orderRedAlg hinv T (recCall T A)).toBlowupSeq :=
  orderRedAlg_isPullbackSeq_of_baseChange hG hinv n A B hspec T
    (MarkedTriple.mk k' Y q (T.ideal.comap g) T.mult E') g hT hT' hdim hdim' rfl rfl hE hbc

theorem orderRedAlg_isPullbackSeq_pullbackGen (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    (n : ℕ) (A B : Principalization.{u}) (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    (T : MarkedTriple.{u}) (hT : T.Valid) (hdim : T.dim ≤ n)
    {Y : Scheme.{u}} (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hE : MarkedTriple.BoundaryEquiv E' (T.boundary.map fun D => D.comap g))
    (hT' : ((T.pullbackGen Y k' q g).withBoundary E').Valid)
    (hdim' : ((T.pullbackGen Y k' q g).withBoundary E').dim ≤ n)
    (hbc : BaseChangeHyp hinv A n T g k' q) :
    IsPullbackSeq g
      (orderRedAlg hinv ((T.pullbackGen Y k' q g).withBoundary E')
        (recCall ((T.pullbackGen Y k' q g).withBoundary E') A)).toBlowupSeq
      (orderRedAlg hinv T (recCall T A)).toBlowupSeq := by
  have hT2 : (MarkedTriple.mk k' Y q (T.ideal.comap g) T.mult E').Valid := hT'
  have hdim2 : (MarkedTriple.mk k' Y q (T.ideal.comap g) T.mult E').dim ≤ n := hdim'
  exact orderRedAlg_isPullbackSeq_mk hG hinv n A B hspec T hT hdim k' q g E' hE hT2 hdim2 hbc

end Hironaka

end
