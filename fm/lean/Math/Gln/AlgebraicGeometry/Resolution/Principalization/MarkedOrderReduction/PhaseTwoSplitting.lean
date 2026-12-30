import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.ControlledTransform
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.CenterOrderCompare
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderArithmetic
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.GeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.MaxOrderArith
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.MonomialSplitCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderCompareSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PhaseOneSplitting
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialSplit
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ComponentsAlongSeq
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

section Families

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {J : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}

def MarkedBlowupSeq.ctrlNonMon (t : MarkedBlowupSeq p J μ E) (N : X.IdealSheafData) (c : ℕ) :
    ∀ i : ℕ, (t.obj i).IdealSheafData
  | 0 => N.comap t.isoZero.hom
  | i + 1 =>
      twist ((MarkedBlowupSeq.ctrlNonMon t N c i).comap (t.blowupMap i)) (t.exceptional i) c

@[simp]
theorem MarkedBlowupSeq.ctrlNonMon_zero (t : MarkedBlowupSeq p J μ E) (N : X.IdealSheafData)
    (c : ℕ) : MarkedBlowupSeq.ctrlNonMon t N c 0 = N.comap t.isoZero.hom :=
  rfl

@[simp]
theorem MarkedBlowupSeq.ctrlNonMon_succ (t : MarkedBlowupSeq p J μ E) (N : X.IdealSheafData)
    (c i : ℕ) :
    MarkedBlowupSeq.ctrlNonMon t N c (i + 1) =
      twist ((MarkedBlowupSeq.ctrlNonMon t N c i).comap (t.blowupMap i)) (t.exceptional i) c :=
  rfl

def MarkedBlowupSeq.ctrlMon (t : MarkedBlowupSeq p J μ E) (M : X.IdealSheafData) (a c : ℕ) :
    ∀ i : ℕ, (t.obj i).IdealSheafData
  | 0 => M.comap t.isoZero.hom
  | i + 1 =>
      twist ((MarkedBlowupSeq.ctrlMon t M a c i).comap (t.blowupMap i) * t.exceptional i ^ c)
        (t.exceptional i) a

@[simp]
theorem MarkedBlowupSeq.ctrlMon_zero (t : MarkedBlowupSeq p J μ E) (M : X.IdealSheafData)
    (a c : ℕ) : MarkedBlowupSeq.ctrlMon t M a c 0 = M.comap t.isoZero.hom :=
  rfl

@[simp]
theorem MarkedBlowupSeq.ctrlMon_succ (t : MarkedBlowupSeq p J μ E) (M : X.IdealSheafData)
    (a c i : ℕ) :
    MarkedBlowupSeq.ctrlMon t M a c (i + 1) =
      twist ((MarkedBlowupSeq.ctrlMon t M a c i).comap (t.blowupMap i) * t.exceptional i ^ c)
        (t.exceptional i) a :=
  rfl

end Families

section PhaseTwo

theorem valid_withNonMonomial_pow_sup_pow {T : MarkedTriple.{u}} (hT : T.Valid)
    {N : T.scheme.IdealSheafData} {s : ℕ} (hs : 1 ≤ s)
    (hord : ∀ x ∈ coSupport T.ideal T.mult, orderAt N x ≤ (s : ℕ∞)) :
    (T.withNonMonomial (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).Valid ∧
      ∀ x : ↥T.scheme, orderAt (N ^ T.mult ⊔ T.ideal ^ s) x ≤ ((T.mult * s : ℕ) : ℕ∞) := by
  have hcz : CharZero T.base := hT.charZero
  have hsm : AlgebraicGeometry.Smooth T.structMap := hT.smooth
  have hle : ∀ x : ↥T.scheme,
      orderAt (N ^ T.mult ⊔ T.ideal ^ s) x ≤ ((T.mult * s : ℕ) : ℕ∞) := fun x =>
    orderAt_pow_sup_pow_le T.base T.structMap N T.ideal T.mult s hord x
  have hsub : (↑(N ^ T.mult ⊔ T.ideal ^ s).support : Set ↥T.scheme) ⊆
      (↑T.ideal.support : Set ↥T.scheme) := by
    intro x hx
    by_contra hc
    have h0 : orderAt T.ideal x = 0 := (orderAt_eq_zero_iff_not_mem_support T.ideal x).2 hc
    have h1 : (1 : ℕ∞) ≤ orderAt (N ^ T.mult ⊔ T.ideal ^ s) x :=
      (one_le_orderAt_iff_mem_support (N ^ T.mult ⊔ T.ideal ^ s) x).2 hx
    rw [orderAt_pow_sup_pow T.base T.structMap N T.ideal T.mult s x] at h1
    have h2 : (1 : ℕ∞) ≤ (s : ℕ∞) * orderAt T.ideal x := le_trans h1 (min_le_right _ _)
    rw [h0, mul_zero] at h2
    simp at h2
  have hnz : NonzeroOnComponents (N ^ T.mult ⊔ T.ideal ^ s) := by
    rw [nonzeroOnComponents_iff]
    intro Z hZ hZsub
    exact (nonzeroOnComponents_iff T.ideal).1 hT.nonzeroOnComponents Z hZ (hZsub.trans hsub)
  have hmult : 1 ≤ T.mult * s := by
    have h := Nat.mul_le_mul hT.one_le_mult hs
    simpa using h
  exact ⟨{ charZero := hT.charZero
           locallyOfFiniteType := hT.locallyOfFiniteType
           nonzeroOnComponents := hnz
           one_le_mult := hmult
           quasiCompact := hT.quasiCompact
           smooth := hT.smooth
           snc := hT.snc }, hle⟩

theorem phaseTwoSplitting_level (hG : GeomInputs.{u}) {T : MarkedTriple.{u}} (hT : T.Valid)
    {M N : T.scheme.IdealSheafData} (hsplit : IsMonomialSplitting T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (hord : ∀ x ∈ coSupport T.ideal T.mult, orderAt N x ≤ (s : ℕ∞))
    (t : MarkedBlowupSeq T.structMap (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (i : ℕ) (hi : i ≤ t.length) :
    t.ideal i =
        MarkedBlowupSeq.ctrlNonMon t N s i ^ T.mult ⊔
          MarkedBlowupSeq.ctrlTransform t T.ideal T.mult i ^ s ∧
      IsMonomialSplitting (t.boundary i) (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult i)
        (MarkedBlowupSeq.ctrlMon t M T.mult s i) (MarkedBlowupSeq.ctrlNonMon t N s i) ∧
      ∀ x ∈ coSupport (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult i) T.mult,
        orderAt (MarkedBlowupSeq.ctrlNonMon t N s i) x ≤ (s : ℕ∞) := by
  have := hT.charZero
  have := hT.smooth
  have hECNC : EffectiveCartierNoComponent.{u} := effectiveCartierNoComponent
  have hgeom : OrderComapOffExceptional.{u} :=
    orderComapOffExceptional_of_monomialGeomInputs hG.monomialInputs
  have hm : 1 ≤ T.mult := hT.one_le_mult
  have hT' := (valid_withNonMonomial_pow_sup_pow hT hs hord).1
  have key : ∀ j : ℕ, j ≤ t.length →
      (t.ideal j = MarkedBlowupSeq.ctrlNonMon t N s j ^ T.mult ⊔
          MarkedBlowupSeq.ctrlTransform t T.ideal T.mult j ^ s ∧
        IsMonomialSplitting (t.boundary j) (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult j)
          (MarkedBlowupSeq.ctrlMon t M T.mult s j) (MarkedBlowupSeq.ctrlNonMon t N s j) ∧
        ∀ x ∈ coSupport (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult j) T.mult,
          orderAt (MarkedBlowupSeq.ctrlNonMon t N s j) x ≤ (s : ℕ∞)) := by
    intro j
    induction j with
    | zero =>
        intro _
        refine ⟨?_, ?_, ?_⟩
        · rw [t.ideal_zero, MarkedBlowupSeq.ctrlNonMon_zero, MarkedBlowupSeq.ctrlTransform_zero,
            Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.comap_pow,
            Scheme.IdealSheafData.comap_pow]
        · rw [t.boundary_zero, MarkedBlowupSeq.ctrlTransform_zero, MarkedBlowupSeq.ctrlMon_zero,
            MarkedBlowupSeq.ctrlNonMon_zero]
          exact hsplit.comapIso t.isoZero
        · intro x hx
          have h1 : (T.mult : ℕ∞) ≤ orderAt (T.ideal.comap t.isoZero.hom) x :=
            (mem_coSupport_iff _ _ _).1 hx
          rw [orderAt_comap_of_isIso] at h1
          have h2 := hord _ ((mem_coSupport_iff _ _ _).2 h1)
          show orderAt (N.comap t.isoZero.hom) x ≤ (s : ℕ∞)
          rw [orderAt_comap_of_isIso]
          exact h2
    | succ n ih =>
        intro hn
        have hn' : n < t.length := hn
        obtain ⟨ih1, ih2, ih3⟩ := ih (le_of_lt hn')
        have hbl : IsBlowup (t.blowupMap n) (t.center n) := t.isBlowup_blowupMap n hn'
        have hexc : exceptionalIdeal (t.blowupMap n) (t.center n) = t.exceptional n := by
          rw [MarkedBlowupSeq.exceptional_eq, exceptionalIdeal_eq]
        have hFcart : IsEffectiveCartier (t.exceptional n) := by
          rw [← hexc]
          exact isEffectiveCartier_exceptionalIdeal hbl
        have hTn := MarkedTriple.Valid.level hECNC hT' t n (le_of_lt hn')
        have : AlgebraicGeometry.Smooth (MarkedBlowupSeq.stageMap t n) :=
          MarkedBlowupSeq.smooth_stageMap hECNC hT' t n (le_of_lt hn')
        have : AlgebraicGeometry.Smooth (MarkedBlowupSeq.stageMap t (n + 1)) :=
          MarkedBlowupSeq.smooth_stageMap hECNC hT' t (n + 1) hn
        have : AlgebraicGeometry.IsNoetherian (t.obj (n + 1)) :=
          MarkedBlowupSeq.isNoetherian_obj hECNC hT' t (n + 1) hn
        have hsmn : AlgebraicGeometry.Smooth
            ((t.center n).subschemeι ≫ MarkedBlowupSeq.stageMap t n) := by
          rw [MarkedBlowupSeq.stageMap_eq]
          exact t.center_smooth n hn'
        have hsncn : CoordinatesDef1 (MarkedBlowupSeq.stageMap t n) (t.center n) (t.boundary n) := by
          rw [MarkedBlowupSeq.stageMap_eq]
          exact t.markedOrderReductionField1 n hn'
        have hcos : coSupport (t.ideal n) (T.mult * s)
            = coSupport (MarkedBlowupSeq.ctrlNonMon t N s n) s ∩
              coSupport (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult n) T.mult := by
          rw [ih1]
          exact coSupport_pow_sup_pow T.base (MarkedBlowupSeq.stageMap t n) _ _ hm hs
        have hZA : ∀ x ∈ (t.center n).support,
            orderAt (MarkedBlowupSeq.ctrlNonMon t N s n) x = (s : ℕ∞) := by
          intro x hx
          have hx1 := t.center_order n hn' hx
          rw [hcos] at hx1
          exact le_antisymm (ih3 x hx1.2) ((mem_coSupport_iff _ _ _).1 hx1.1)
        have hZP : (↑(t.center n).support : Set ↥(t.obj n))
            ⊆ coSupport (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult n) T.mult := by
          intro x hx
          have hx1 := t.center_order n hn' hx
          rw [hcos] at hx1
          exact hx1.2
        have hPle : MarkedBlowupSeq.ctrlTransform t T.ideal T.mult n ≤ t.center n ^ T.mult :=
          derivations_lemma2 (MarkedBlowupSeq.stageMap t n) (t.center n) _ (t.boundary n)
            hsncn T.mult hZP
        have hAle : MarkedBlowupSeq.ctrlNonMon t N s n ≤ t.center n ^ s := by
          refine derivations_lemma2 (MarkedBlowupSeq.stageMap t n) (t.center n) _
            (t.boundary n) hsncn s ?_
          intro x hx
          exact (mem_coSupport_iff _ _ _).2 (le_of_eq (hZA x hx).symm)
        have hPdiv : ∃ B : (t.obj (n + 1)).IdealSheafData, t.exceptional n ^ T.mult * B
            = (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult n).comap (t.blowupMap n) := by
          refine (hFcart.pow T.mult).exists_mul_eq ?_
          rw [← hexc]
          exact comap_le_exceptionalIdeal_pow (t.blowupMap n) hPle
        have hAdiv : ∃ B : (t.obj (n + 1)).IdealSheafData, t.exceptional n ^ s * B
            = (MarkedBlowupSeq.ctrlNonMon t N s n).comap (t.blowupMap n) := by
          refine (hFcart.pow s).exists_mul_eq ?_
          rw [← hexc]
          exact comap_le_exceptionalIdeal_pow (t.blowupMap n) hAle
        have hPtw : t.exceptional n ^ T.mult *
            MarkedBlowupSeq.ctrlTransform t T.ideal T.mult (n + 1)
            = (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult n).comap (t.blowupMap n) := by
          rw [MarkedBlowupSeq.ctrlTransform_succ]
          exact pow_mul_twist _ _ _ hPdiv
        have hAtw : t.exceptional n ^ s * MarkedBlowupSeq.ctrlNonMon t N s (n + 1)
            = (MarkedBlowupSeq.ctrlNonMon t N s n).comap (t.blowupMap n) := by
          rw [MarkedBlowupSeq.ctrlNonMon_succ]
          exact pow_mul_twist _ _ _ hAdiv
        have hPtw' : exceptionalIdeal (t.blowupMap n) (t.center n) ^ T.mult *
            MarkedBlowupSeq.ctrlTransform t T.ideal T.mult (n + 1)
            = (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult n).comap (t.blowupMap n) := by
          rw [hexc]
          exact hPtw
        have hAtw' : exceptionalIdeal (t.blowupMap n) (t.center n) ^ s *
            MarkedBlowupSeq.ctrlNonMon t N s (n + 1)
            = (MarkedBlowupSeq.ctrlNonMon t N s n).comap (t.blowupMap n) := by
          rw [hexc]
          exact hAtw
        have hCdiv : ∃ Cc : (t.obj (n + 1)).IdealSheafData,
            exceptionalIdeal (t.blowupMap n) (t.center n) ^ T.mult * Cc
              = (MarkedBlowupSeq.ctrlMon t M T.mult s n).comap (t.blowupMap n) *
                exceptionalIdeal (t.blowupMap n) (t.center n) ^ s :=
          exists_pow_mul_eq_comap_mul_pow_exceptional hG _ hTn (t.center n) hsmn hsncn _
            (t.blowupMap n) hbl _ _ _ T.mult s ih2 hZP hZA _ hPtw' _ hAtw'
        have hCtw : t.exceptional n ^ T.mult * MarkedBlowupSeq.ctrlMon t M T.mult s (n + 1)
            = (MarkedBlowupSeq.ctrlMon t M T.mult s n).comap (t.blowupMap n) *
              t.exceptional n ^ s := by
          rw [MarkedBlowupSeq.ctrlMon_succ]
          refine pow_mul_twist _ _ _ ?_
          obtain ⟨Cc, hCc⟩ := hCdiv
          refine ⟨Cc, ?_⟩
          rw [← hexc]
          exact hCc
        have hCtw' : exceptionalIdeal (t.blowupMap n) (t.center n) ^ T.mult *
            MarkedBlowupSeq.ctrlMon t M T.mult s (n + 1)
            = (MarkedBlowupSeq.ctrlMon t M T.mult s n).comap (t.blowupMap n) *
              exceptionalIdeal (t.blowupMap n) (t.center n) ^ s := by
          rw [hexc]
          exact hCtw
        refine ⟨?_, ?_, ?_⟩
        · have hidsucc : t.exceptional n ^ (T.mult * s) * t.ideal (n + 1)
              = (t.ideal n).comap (t.blowupMap n) := by
            rw [← hexc]
            exact t.ideal_succ n hn'
          have hcancel : t.exceptional n ^ (T.mult * s) * t.ideal (n + 1)
              = t.exceptional n ^ (T.mult * s) *
                (MarkedBlowupSeq.ctrlNonMon t N s (n + 1) ^ T.mult ⊔
                  MarkedBlowupSeq.ctrlTransform t T.ideal T.mult (n + 1) ^ s) := by
            rw [hidsucc, ih1, Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.comap_pow,
              Scheme.IdealSheafData.comap_pow, ← hAtw, ← hPtw, mul_pow, mul_pow, ← pow_mul,
              ← pow_mul, Scheme.IdealSheafData.mul_inf, Nat.mul_comm s T.mult]
          exact (hFcart.pow (T.mult * s)).eq_of_mul_eq_mul hcancel
        · rw [t.boundary_succ n hn']
          exact isMonomialSplitting_blowupStep hG _ hTn (t.center n) hsmn hsncn _
            (t.blowupMap n) hbl _ _ _ T.mult s ih2 hZP hZA _ hPtw' _ hAtw' _ hCtw'
        · intro x hx
          by_cases hxE : x ∈ (exceptionalIdeal (t.blowupMap n) (t.center n)).support
          · exact hG.controlledTransform_orderAt_le _ hTn (t.center n) hsmn hsncn _
              (t.blowupMap n) hbl _ s hZA _ hAtw' x hxE
          · have hcs : coSupport (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult (n + 1)) T.mult
                ⊆ ⇑(t.blowupMap n) ⁻¹'
                  coSupport (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult n) T.mult :=
              coSupport_subset_preimage_of_isBlowup hgeom _ hTn (t.center n) _ (t.blowupMap n)
                hbl _ T.mult hZP _ hPtw' T.mult le_rfl
            have hxP : (t.blowupMap n) x ∈
                coSupport (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult n) T.mult := hcs hx
            have hord2 := ih3 _ hxP
            have hoff := hG.monomialInputs.orderAt_comap_off_exceptional _ hTn _
              (t.blowupMap n) (t.center n) hbl x hxE (MarkedBlowupSeq.ctrlNonMon t N s n)
            have hoff' : orderAt ((MarkedBlowupSeq.ctrlNonMon t N s n).comap (t.blowupMap n)) x
                = orderAt (MarkedBlowupSeq.ctrlNonMon t N s n) ((t.blowupMap n) x) := hoff
            have hx0 : orderAt (t.exceptional n) x = 0 := by
              rw [← hexc]
              exact (orderAt_eq_zero_iff_not_mem_support _ _).2 hxE
            have hsplit2 :
                orderAt ((MarkedBlowupSeq.ctrlNonMon t N s n).comap (t.blowupMap n)) x
                  = orderAt (MarkedBlowupSeq.ctrlNonMon t N s (n + 1)) x := by
              rw [← hAtw, orderAt_mul T.base (MarkedBlowupSeq.stageMap t (n + 1)),
                orderAt_pow T.base (MarkedBlowupSeq.stageMap t (n + 1)), hx0, mul_zero, zero_add]
            rw [← hsplit2, hoff']
            exact hord2
  exact key i hi

theorem phaseTwoSplitting_step (hG : GeomInputs.{u}) {T : MarkedTriple.{u}} (hT : T.Valid)
    {M N : T.scheme.IdealSheafData} (hsplit : IsMonomialSplitting T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (hord : ∀ x ∈ coSupport T.ideal T.mult, orderAt N x ≤ (s : ℕ∞))
    (t : MarkedBlowupSeq T.structMap (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (i : ℕ) (hi : i < t.length) :
    (∀ x ∈ (t.center i).support,
        orderAt (MarkedBlowupSeq.ctrlNonMon t N s i) x = (s : ℕ∞)) ∧
      (↑(t.center i).support : Set ↥(t.obj i)) ⊆
        coSupport (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult i) T.mult ∧
      (∃ A : (t.obj (i + 1)).IdealSheafData,
        t.exceptional i ^ T.mult * A =
          (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult i).comap (t.blowupMap i)) ∧
      (∃ B : (t.obj (i + 1)).IdealSheafData,
        t.exceptional i ^ s * B =
          (MarkedBlowupSeq.ctrlNonMon t N s i).comap (t.blowupMap i)) ∧
      (∃ C : (t.obj (i + 1)).IdealSheafData,
        t.exceptional i ^ T.mult * C =
          (MarkedBlowupSeq.ctrlMon t M T.mult s i).comap (t.blowupMap i) *
            t.exceptional i ^ s) := by
  classical
  have hECNC : EffectiveCartierNoComponent.{u} := effectiveCartierNoComponent
  have hTN : (T.withNonMonomial (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).Valid :=
    (valid_withNonMonomial_pow_sup_pow hT hs hord).1
  have hlevel : ((T.withNonMonomial (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).level t i).Valid :=
    MarkedTriple.Valid.level hECNC hTN t i (le_of_lt hi)
  have hchar : CharZero T.base := hT.charZero
  have hsmooth : AlgebraicGeometry.Smooth (t.stageMap i) :=
    MarkedBlowupSeq.smooth_stageMap hECNC hTN t i (le_of_lt hi)
  have hnoeth : AlgebraicGeometry.IsNoetherian (t.obj (i + 1)) :=
    MarkedBlowupSeq.isNoetherian_obj hECNC hTN t (i + 1) hi
  obtain ⟨hideal_i, hsplit_i, hord_i⟩ :=
    phaseTwoSplitting_level hG hT hsplit hs hord t i (le_of_lt hi)
  have hexc : t.exceptional i = exceptionalIdeal (t.blowupMap i) (t.center i) := by
    rw [MarkedBlowupSeq.exceptional_eq, exceptionalIdeal_eq]
  have hbl : IsBlowup (t.blowupMap i) (t.center i) := t.isBlowup_blowupMap i hi
  have hsncc : CoordinatesDef1 (t.stageMap i) (t.center i) (t.boundary i) := by
    rw [MarkedBlowupSeq.stageMap_eq]
    exact t.markedOrderReductionField1 i hi
  have hsm : AlgebraicGeometry.Smooth ((t.center i).subschemeι ≫ t.stageMap i) := by
    rw [MarkedBlowupSeq.stageMap_eq]
    exact t.center_smooth i hi
  have key : ∀ x ∈ (t.center i).support,
      orderAt (MarkedBlowupSeq.ctrlNonMon t N s i) x = (s : ℕ∞) ∧
        (T.mult : ℕ∞) ≤ orderAt (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult i) x := by
    intro x hx
    have hx0 : ((T.mult * s : ℕ) : ℕ∞) ≤ orderAt (t.ideal i) x :=
      (mem_coSupport_iff _ _ _).1 (t.center_order i hi hx)
    rw [hideal_i, orderAt_pow_sup_pow T.base (t.stageMap i) _ _ _ _ x, le_min_iff,
      Nat.cast_mul] at hx0
    obtain ⟨h1, h2⟩ := hx0
    have h1' : (s : ℕ∞) ≤ orderAt (MarkedBlowupSeq.ctrlNonMon t N s i) x :=
      (natCast_mul_le_mul_iff hT.one_le_mult s _).1 h1
    have h2' : (T.mult : ℕ∞) ≤ orderAt (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult i) x := by
      refine (natCast_mul_le_mul_iff hs T.mult _).1 ?_
      rwa [mul_comm ((s : ℕ∞)) ((T.mult : ℕ∞))]
    exact ⟨le_antisymm (hord_i x ((mem_coSupport_iff _ _ _).2 h2')) h1', h2'⟩
  have hZP : (↑(t.center i).support : Set ↥(t.obj i)) ⊆
      coSupport (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult i) T.mult := by
    intro x hx
    exact (mem_coSupport_iff _ _ _).2 (key x hx).2
  have hZA : (↑(t.center i).support : Set ↥(t.obj i)) ⊆
      coSupport (MarkedBlowupSeq.ctrlNonMon t N s i) s := by
    intro x hx
    exact (mem_coSupport_iff _ _ _).2 (le_of_eq (key x hx).1.symm)
  have hPle : MarkedBlowupSeq.ctrlTransform t T.ideal T.mult i ≤ t.center i ^ T.mult :=
    derivations_lemma2 (t.stageMap i) (t.center i)
      (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult i) (t.boundary i) hsncc T.mult hZP
  have hAle : MarkedBlowupSeq.ctrlNonMon t N s i ≤ t.center i ^ s :=
    derivations_lemma2 (t.stageMap i) (t.center i)
      (MarkedBlowupSeq.ctrlNonMon t N s i) (t.boundary i) hsncc s hZA
  obtain ⟨B', hB', -⟩ := existsUnique_mul_pow_eq_comap_of_isBlowup (t.blowupMap i) (t.center i)
    (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult i) T.mult hbl hPle
  obtain ⟨A', hA', -⟩ := existsUnique_mul_pow_eq_comap_of_isBlowup (t.blowupMap i) (t.center i)
    (MarkedBlowupSeq.ctrlNonMon t N s i) s hbl hAle
  obtain ⟨C', hC'⟩ := exists_pow_mul_eq_comap_mul_pow_exceptional hG _ hlevel
    (t.center i) hsm hsncc (t.obj (i + 1)) (t.blowupMap i) hbl
    (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult i)
    (MarkedBlowupSeq.ctrlMon t M T.mult s i)
    (MarkedBlowupSeq.ctrlNonMon t N s i) T.mult s hsplit_i hZP
    (fun x hx => (key x hx).1) B' hB' A' hA'
  refine ⟨fun x hx => (key x hx).1, hZP, ⟨B', ?_⟩, ⟨A', ?_⟩, ⟨C', ?_⟩⟩
  · rw [hexc]
    exact hB'
  · rw [hexc]
    exact hA'
  · rw [hexc]
    exact hC'

private theorem ctrlTransform_eq_toBlowupData_ctrlIdeal {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {J : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSeq p J μ E) (I : X.IdealSheafData) (m i : ℕ) :
    MarkedBlowupSeq.ctrlTransform s I m i
      = ((MarkedBlowupData.ofMarkedSeq s).toBlowupData).ctrlIdeal I m i := by
  induction i with
  | zero =>
      exact (BlowupData.ctrlIdeal_zero ((MarkedBlowupData.ofMarkedSeq s).toBlowupData) I m).symm
  | succ n ih =>
      have h2 := BlowupData.ctrlIdeal_succ ((MarkedBlowupData.ofMarkedSeq s).toBlowupData) I m n
      refine Eq.trans ?_ h2.symm
      exact congrArg
        (fun Jj : (s.obj n).IdealSheafData =>
          twist (Jj.comap (s.blowupMap n)) (s.exceptional n) m) ih

private theorem comap_ctrlTransform_eq_comap_ctrlIdeal {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {J : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSeq p J μ E) (I : X.IdealSheafData) (m i : ℕ) :
    (MarkedBlowupSeq.ctrlTransform s I m i).comap (s.blowupMap i)
      = (((MarkedBlowupData.ofMarkedSeq s).toBlowupData).ctrlIdeal I m i).comap
          (((MarkedBlowupData.ofMarkedSeq s).toBlowupData).map i) :=
  congrArg (fun Jj : (s.obj i).IdealSheafData => Jj.comap (s.blowupMap i))
    (ctrlTransform_eq_toBlowupData_ctrlIdeal s I m i)

theorem isMarked_toBlowupData_ofMarkedSeq_phaseTwo (hG : GeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : T.Valid) {M N : T.scheme.IdealSheafData}
    (hsplit : IsMonomialSplitting T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (hord : ∀ x ∈ coSupport T.ideal T.mult, orderAt N x ≤ (s : ℕ∞))
    (t : MarkedBlowupSeq T.structMap (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary) :
    (MarkedBlowupData.ofMarkedSeq t).toBlowupData.IsMarked T.structMap T.ideal T.mult
      T.boundary := by
  have hself := (MarkedBlowupData.ofMarkedSeq t).isMarked_self
  refine ⟨?_, ?_, hself.center_smooth, hself.markedOrderReductionField1⟩
  · intro i hi
    have hi' : i < t.length := hi
    obtain ⟨A, hA⟩ := (phaseTwoSplitting_step hG hT hsplit hs hord t i hi').2.2.1
    exact ⟨A, hA.trans (comap_ctrlTransform_eq_comap_ctrlIdeal t T.ideal T.mult i)⟩
  · intro i hi
    have hi' : i < t.length := hi
    have hsub := (phaseTwoSplitting_step hG hT hsplit hs hord t i hi').2.1
    intro x hx
    have h1 : (T.mult : ℕ∞) ≤ orderAt (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult i) x :=
      (mem_coSupport_iff _ _ _).1 (hsub hx)
    have he : orderAt (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult i) x
        = orderAt (((MarkedBlowupData.ofMarkedSeq t).toBlowupData).ctrlIdeal T.ideal T.mult i) x :=
      congrArg (fun Jj : (t.obj i).IdealSheafData => orderAt Jj x)
        (ctrlTransform_eq_toBlowupData_ctrlIdeal t T.ideal T.mult i)
    exact (mem_coSupport_iff _ _ _).2 (he ▸ h1)

theorem parts_ctrlTransform_final_phaseTwo (hG : GeomInputs.{u}) {T : MarkedTriple.{u}}
    (hT : T.Valid) {M N : T.scheme.IdealSheafData}
    (hsplit : IsMonomialSplitting T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (hord : ∀ x ∈ coSupport T.ideal T.mult, orderAt N x ≤ (s : ℕ∞))
    (t : MarkedBlowupSeq T.structMap (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (hTop : (T.subst (t.obj t.length) (t.stageMap t.length)
      (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult t.length) (t.boundary t.length)).Valid) :
    nonMonomialPart (t.boundary t.length)
        (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult t.length) =
        MarkedBlowupSeq.ctrlNonMon t N s t.length ∧
      monomialPart (t.boundary t.length)
        (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult t.length) =
        MarkedBlowupSeq.ctrlMon t M T.mult s t.length := by
  have hspl := (phaseTwoSplitting_level hG hT hsplit hs hord t t.length le_rfl).2.1
  exact ⟨hG.nonMonomialPart_eq _ hTop _ _ hspl, hG.monomialPart_eq _ hTop _ _ hspl⟩

theorem orderAt_ctrlNonMon_final_lt (hG : GeomInputs.{u}) {T : MarkedTriple.{u}} (hT : T.Valid)
    {M N : T.scheme.IdealSheafData} (hsplit : IsMonomialSplitting T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (hord : ∀ x ∈ coSupport T.ideal T.mult, orderAt N x ≤ (s : ℕ∞))
    (t : MarkedBlowupSeq T.structMap (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (hempty : coSupport (t.ideal t.length) (T.mult * s) = ∅) :
    ∀ x ∈ coSupport (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult t.length) T.mult,
      orderAt (MarkedBlowupSeq.ctrlNonMon t N s t.length) x < (s : ℕ∞) := by
  classical
  have hECNC : EffectiveCartierNoComponent.{u} := effectiveCartierNoComponent
  have hTN : (T.withNonMonomial (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).Valid :=
    (valid_withNonMonomial_pow_sup_pow hT hs hord).1
  have hchar : CharZero T.base := hT.charZero
  have hsmooth : AlgebraicGeometry.Smooth (t.stageMap t.length) :=
    MarkedBlowupSeq.smooth_stageMap hECNC hTN t t.length le_rfl
  obtain ⟨hideal, -, -⟩ := phaseTwoSplitting_level hG hT hsplit hs hord t t.length le_rfl
  rw [hideal] at hempty
  exact (coSupport_pow_sup_pow_eq_empty_iff T.base (t.stageMap t.length)
      (MarkedBlowupSeq.ctrlNonMon t N s t.length)
      (MarkedBlowupSeq.ctrlTransform t T.ideal T.mult t.length) hT.one_le_mult hs).1 hempty

end PhaseTwo

end Hironaka

end
