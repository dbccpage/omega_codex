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
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReductionSteps
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PhaseOneLoop
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PhaseTwoLoop
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackCases
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackComparisonData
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

private def selfLevelSquare {T : MarkedTriple.{u}} {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    (hT : T.Valid) : LevelSquare T g where
  baseScheme := T.scheme
  topScheme := Y
  bottom := 𝟙 T.scheme
  structMap := T.structMap
  ideal := T.ideal
  mult := T.mult
  boundary := T.boundary
  left := g
  top := 𝟙 Y
  bottom_structMap := Category.id_comp T.structMap
  dim_le := le_rfl
  isPullback := (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  valid := hT

theorem orderAt_comap_baseChange (hinv : IsoInvariance.{u}) (F : Principalization.{u}) (n : ℕ)
    (T : MarkedTriple.{u}) (hT : T.Valid) {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (hbc : BaseChangeHyp hinv F n T g k' q)
    (A : T.scheme.IdealSheafData) (y : ↥Y) :
    orderAt (A.comap g) y = orderAt A (g.base y) :=
  LevelSquare.orderAt_comap_left (selfLevelSquare g hT) hT hbc.order A y

theorem coSupport_comap_eq_empty_of_baseChange (hinv : IsoInvariance.{u})
    (F : Principalization.{u}) (n : ℕ) (T : MarkedTriple.{u}) (hT : T.Valid)
    {Y : Scheme.{u}} (g : Y ⟶ T.scheme) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (hbc : BaseChangeHyp hinv F n T g k' q)
    (h : coSupport T.ideal T.mult = ∅) :
    coSupport (T.ideal.comap g) T.mult = ∅ := by
  refine Set.eq_empty_of_subset_empty ?_
  intro y hy
  have hy' := (mem_coSupport_iff (T.ideal.comap g) T.mult y).1 hy
  rw [orderAt_comap_baseChange hinv F n T hT g k' q hbc T.ideal y] at hy'
  have hmem := (mem_coSupport_iff T.ideal T.mult _).2 hy'
  rw [h] at hmem
  simp only [Set.mem_empty_iff_false] at hmem

private theorem markedTriple_level_eq_mk (T : MarkedTriple.{u}) (s : T.Seq) (i : ℕ) :
    T.level s i =
      MarkedTriple.mk T.base (s.obj i) (s.structMap i ≫ T.structMap) (s.ideal i) T.mult
        (s.boundary i) := rfl

theorem MonomialGeomInputs.schemeDim_top_le_dim (hmg : MonomialGeomInputs.{u})
    (T : MarkedTriple.{u}) (hT : T.Valid)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) :
    schemeDim (s.obj s.length) ≤ T.dim :=
  hmg.level_schemeDim_le T hT s.toMarkedSeq s.length le_rfl

theorem MonomialGeomInputs.topLevel_valid (hmg : MonomialGeomInputs.{u}) (T : MarkedTriple.{u})
    (hT : T.Valid) (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary) :
    (MarkedTriple.mk T.base (s.obj s.length) (s.proj s.length ≫ T.structMap)
      (s.ideal s.length) T.mult (s.boundary s.length)).Valid := by
  have h := hmg.level_valid T hT s.toMarkedSeq s.length le_rfl
  rw [markedTriple_level_eq_mk T s.toMarkedSeq s.length,
    structMap_toMarkedSeq_eq_proj s s.length] at h
  exact h

private theorem valid_congr_idealMult {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : X.IdealSheafData} {m₁ m₂ : ℕ}
    {E : List X.IdealSheafData} (hI : I₁ = I₂) (hm : m₁ = m₂)
    (h : (MarkedTriple.mk k X p I₁ m₁ E).Valid) : (MarkedTriple.mk k X p I₂ m₂ E).Valid := by
  subst hI
  subst hm
  exact h

def PullbackComparison.stepSquare {T T' : MarkedTriple.{u}} (g : T'.scheme ⟶ T.scheme)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (s' : MarkedBlowupData T'.structMap T'.ideal T'.mult T'.boundary)
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (hdim : schemeDim (s.obj s.length) ≤ T.dim)
    (hval : (MarkedTriple.mk T.base (s.obj s.length) (s.proj s.length ≫ T.structMap)
      (s.ideal s.length) T.mult (s.boundary s.length)).Valid) :
    LevelSquare T g where
  baseScheme := s.obj s.length
  topScheme := s'.obj s'.length
  bottom := s.proj s.length
  structMap := s.proj s.length ≫ T.structMap
  ideal := s.ideal s.length
  mult := T.mult
  boundary := s.boundary s.length
  left := c.topMap
  top := s'.proj s'.length
  bottom_structMap := rfl
  dim_le := hdim
  isPullback := by
    have h := c.topMap_isPullback
    rwa [structMap_toMarkedSeq_eq_proj, structMap_toMarkedSeq_eq_proj] at h
  valid := hval

theorem topNonMonomial_comap_topMap_of_baseChange (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    (n : ℕ) (A : Principalization.{u}) (T T' : MarkedTriple.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid) (hT' : T'.Valid) (_hdim : T.dim ≤ n) (_hdim' : T'.dim ≤ n)
    (hmult : T'.mult = T.mult) (_hideal : T'.ideal = T.ideal.comap g)
    (_hbdry : MarkedTriple.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : BaseChangeHyp hinv A n T g T'.base T'.structMap)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (s' : MarkedBlowupData T'.structMap T'.ideal T'.mult T'.boundary)
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (htopIdeal : s'.ideal s'.length = (s.ideal s.length).comap c.topMap)
    (htopBdry : MarkedTriple.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.topMap)) :
    topNonMonomial T' s' = (topNonMonomial T s).comap c.topMap := by
  have hmg := hG.monomialInputs
  have hdimS := MonomialGeomInputs.schemeDim_top_le_dim hmg T hT s
  have hvalS := MonomialGeomInputs.topLevel_valid hmg T hT s
  have hvalS'0 := MonomialGeomInputs.topLevel_valid hmg T' hT' s'
  have hvalS' := valid_congr_idealMult htopIdeal hmult hvalS'0
  have hmain := hbc.nonMonomial (PullbackComparison.stepSquare g s s' c hdimS hvalS)
    (s'.boundary s'.length) htopBdry.symm hvalS'
  have h0 : topNonMonomial T' s' = nonMonomialPart (s'.boundary s'.length) (s'.ideal s'.length) :=
    rfl
  have h1 : topNonMonomial T s = nonMonomialPart (s.boundary s.length) (s.ideal s.length) := rfl
  rw [h0, h1, htopIdeal]
  exact hmain

theorem phaseOneInv_le_of_comparison (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    (n : ℕ) (A : Principalization.{u}) (T T' : MarkedTriple.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid) (hT' : T'.Valid) (hdim : T.dim ≤ n) (hdim' : T'.dim ≤ n)
    (hmult : T'.mult = T.mult) (hideal : T'.ideal = T.ideal.comap g)
    (hbdry : MarkedTriple.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : BaseChangeHyp hinv A n T g T'.base T'.structMap)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (s' : MarkedBlowupData T'.structMap T'.ideal T'.mult T'.boundary)
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (htopIdeal : s'.ideal s'.length = (s.ideal s.length).comap c.topMap)
    (htopBdry : MarkedTriple.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.topMap)) :
    phaseOneInv T' s' ≤ phaseOneInv T s := by
  have key : topNonMonomial T' s' = (topNonMonomial T s).comap c.topMap :=
    topNonMonomial_comap_topMap_of_baseChange hG hinv n A T T' g hT hT' hdim hdim' hmult hideal
      hbdry hbc s s' c htopIdeal htopBdry
  have hvalid : (MarkedTriple.mk T.base (s.obj s.length) (s.toMarkedSeq.stageMap s.length)
      (s.ideal s.length) T.mult (s.boundary s.length)).Valid :=
    hG.monomialInputs.level_valid T hT s.toMarkedSeq s.length le_rfl
  have hord : ∀ (J : (s.obj s.length).IdealSheafData) (y : ↥(s'.obj s'.length)),
      orderAt (J.comap c.topMap) y = orderAt J (c.topMap.base y) :=
    hbc.order (s.obj s.length) (s.toMarkedSeq.toBlowupSeq.structMap s.length)
      (s.toMarkedSeq.stageMap s.length) (s.ideal s.length) (s.boundary s.length) hvalid
      (MarkedBlowupSeq.stageMap_eq s.toMarkedSeq s.length).symm
      (s'.obj s'.length) c.topMap (s'.toMarkedSeq.toBlowupSeq.structMap s'.length)
      c.topMap_isPullback
  have hmain : ∀ y : ↥(s'.obj s'.length),
      orderAt (topNonMonomial T' s') y ≤ (phaseOneInv T s : ℕ∞) := by
    intro y
    have h1 : orderAt (topNonMonomial T' s') y
        = orderAt (topNonMonomial T s) (c.topMap.base y) :=
      (congrArg (fun I : (s'.obj s'.length).IdealSheafData => orderAt I y) key).trans
        (hord (topNonMonomial T s) y)
    exact le_of_eq_of_le h1
      (orderAt_topNonMonomial_le_phaseOneInv hG hT s (c.topMap.base y))
  show sSup {m : ℕ | ∃ x : ↥(s'.obj s'.length), (m : ℕ∞) ≤ orderAt (topNonMonomial T' s') x}
      ≤ phaseOneInv T s
  refine csSup_le' ?_
  intro m hm
  obtain ⟨y, hy⟩ := hm
  have hcast : (m : ℕ∞) ≤ (phaseOneInv T s : ℕ∞) := hy.trans (hmain y)
  exact_mod_cast hcast

private theorem maxOrderOnNat_le_of_forall {X : Scheme.{u}} (N : X.IdealSheafData) (S : Set ↥X)
    (K : ℕ) (h : ∀ m : ℕ, ∀ x ∈ S, (m : ℕ∞) ≤ orderAt N x → m ≤ K) :
    maxOrderOnNat N S ≤ K := by
  unfold maxOrderOnNat
  refine csSup_le' ?_
  intro m hmem
  obtain ⟨x, hx, hmx⟩ := hmem
  exact h m x hx hmx

theorem phaseTwoInv_le_of_comparison (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    (n : ℕ) (A : Principalization.{u}) (T T' : MarkedTriple.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid) (hT' : T'.Valid) (hdim : T.dim ≤ n) (hdim' : T'.dim ≤ n)
    (hmult : T'.mult = T.mult) (hideal : T'.ideal = T.ideal.comap g)
    (hbdry : MarkedTriple.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : BaseChangeHyp hinv A n T g T'.base T'.structMap)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (s' : MarkedBlowupData T'.structMap T'.ideal T'.mult T'.boundary)
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (htopIdeal : s'.ideal s'.length = (s.ideal s.length).comap c.topMap)
    (htopBdry : MarkedTriple.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.topMap)) :
    phaseTwoInv T' s' ≤ phaseTwoInv T s := by
  have hmg := hG.monomialInputs
  have hdimS := MonomialGeomInputs.schemeDim_top_le_dim hmg T hT s
  have hvalS := MonomialGeomInputs.topLevel_valid hmg T hT s
  have hordTop : ∀ (AsaiFrobeniusLemmas : (s.obj s.length).IdealSheafData) (y : ↥(s'.obj s'.length)),
      orderAt (AsaiFrobeniusLemmas.comap c.topMap) y = orderAt AsaiFrobeniusLemmas (c.topMap.base y) :=
    fun AsaiFrobeniusLemmas y =>
      LevelSquare.orderAt_comap_left (PullbackComparison.stepSquare g s s' c hdimS hvalS) hT
        hbc.order AsaiFrobeniusLemmas y
  have hNM : topNonMonomial T' s' = (topNonMonomial T s).comap c.topMap :=
    topNonMonomial_comap_topMap_of_baseChange hG hinv n A T T' g hT hT' hdim hdim' hmult hideal
      hbdry hbc s s' c htopIdeal htopBdry
  have hmain : phaseTwoInv T' s' =
      maxOrderOnNat (topNonMonomial T' s') (coSupport (s'.ideal s'.length) T'.mult) := rfl
  rw [hmain]
  refine maxOrderOnNat_le_of_forall _ _ _ ?_
  intro m x' hx' hm
  have hEq1 : orderAt (s'.ideal s'.length) x' = orderAt (s.ideal s.length) (c.topMap.base x') :=
    (congrArg (fun I => orderAt I x') htopIdeal).trans (hordTop (s.ideal s.length) x')
  have hEq2 : orderAt (topNonMonomial T' s') x'
      = orderAt (topNonMonomial T s) (c.topMap.base x') :=
    (congrArg (fun I => orderAt I x') hNM).trans (hordTop (topNonMonomial T s) x')
  have h1 : ((T'.mult : ℕ) : ℕ∞) ≤ orderAt (s'.ideal s'.length) x' :=
    (mem_coSupport_iff _ _ _).1 hx'
  have hmult' : ((T.mult : ℕ) : ℕ∞) = ((T'.mult : ℕ) : ℕ∞) := by rw [hmult]
  have h3 : ((T.mult : ℕ) : ℕ∞) ≤ orderAt (s.ideal s.length) (c.topMap.base x') :=
    hmult'.trans_le (h1.trans_eq hEq1)
  have hxmem : c.topMap.base x' ∈ coSupport (s.ideal s.length) T.mult :=
    (mem_coSupport_iff _ _ _).2 h3
  have hle := orderAt_topNonMonomial_le_phaseTwoInv hG hT s (c.topMap.base x') hxmem
  have hfin : ((m : ℕ) : ℕ∞) ≤ ((phaseTwoInv T s : ℕ) : ℕ∞) := (hm.trans_eq hEq2).trans hle
  exact_mod_cast hfin

private theorem nonempty_coSupport_sSup {X : Scheme.{u}} (N : X.IdealSheafData)
    (x₀ : ↥X)
    (hbound : ∀ x : ↥X,
      orderAt N x ≤ ((sSup {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ orderAt N y} : ℕ) : ℕ∞)) :
    (coSupport N (sSup {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ orderAt N y})).Nonempty := by
  have hne : {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ orderAt N y}.Nonempty := by
    refine ⟨0, x₀, ?_⟩
    simp
  have hbdd : BddAbove {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ orderAt N y} := by
    refine ⟨sSup {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ orderAt N y}, ?_⟩
    intro m hm
    obtain ⟨y, hy⟩ := hm
    have h := hy.trans (hbound y)
    exact_mod_cast h
  obtain ⟨y, hy⟩ := Nat.sSup_mem hne hbdd
  exact ⟨y, (mem_coSupport_iff N _ y).2 hy⟩

theorem phaseOneCont_of_comparison (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    (n : ℕ) (A : Principalization.{u}) (T T' : MarkedTriple.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid) (hT' : T'.Valid) (hdim : T.dim ≤ n) (hdim' : T'.dim ≤ n)
    (hmult : T'.mult = T.mult) (hideal : T'.ideal = T.ideal.comap g)
    (hbdry : MarkedTriple.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : BaseChangeHyp hinv A n T g T'.base T'.structMap)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (s' : MarkedBlowupData T'.structMap T'.ideal T'.mult T'.boundary)
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (htopIdeal : s'.ideal s'.length = (s.ideal s.length).comap c.topMap)
    (htopBdry : MarkedTriple.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.topMap))
    (hcont : PhaseOneCont T' s') : PhaseOneCont T s := by
  have hle : phaseOneInv T' s' ≤ phaseOneInv T s :=
    phaseOneInv_le_of_comparison hG hinv n A T T' g hT hT' hdim hdim' hmult hideal hbdry hbc s s'
      c htopIdeal htopBdry
  unfold PhaseOneCont at hcont ⊢
  obtain ⟨h1, h2⟩ := hcont
  obtain ⟨x', -⟩ := h2
  rw [hmult] at h1
  refine ⟨le_trans h1 hle, ?_⟩
  have hbound : ∀ x : ↥(s.obj s.length),
      orderAt (topNonMonomial T s) x ≤ ((phaseOneInv T s : ℕ) : ℕ∞) :=
    fun x => orderAt_topNonMonomial_le_phaseOneInv hG hT s x
  exact nonempty_coSupport_sSup (topNonMonomial T s) (c.topMap.base x') hbound

theorem phaseTwoCont_of_comparison (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    (n : ℕ) (A : Principalization.{u}) (T T' : MarkedTriple.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid) (hT' : T'.Valid) (hdim : T.dim ≤ n) (hdim' : T'.dim ≤ n)
    (hmult : T'.mult = T.mult) (hideal : T'.ideal = T.ideal.comap g)
    (hbdry : MarkedTriple.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : BaseChangeHyp hinv A n T g T'.base T'.structMap)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (s' : MarkedBlowupData T'.structMap T'.ideal T'.mult T'.boundary)
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (htopIdeal : s'.ideal s'.length = (s.ideal s.length).comap c.topMap)
    (htopBdry : MarkedTriple.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.topMap))
    (hcont : PhaseTwoCont T' s') : PhaseTwoCont T s := by
  have hle : phaseTwoInv T' s' ≤ phaseTwoInv T s :=
    phaseTwoInv_le_of_comparison hG hinv n A T T' g hT hT' hdim hdim' hmult hideal hbdry hbc
      s s' c htopIdeal htopBdry
  unfold PhaseTwoCont at hcont ⊢
  omega

private theorem comap_sup_pow_eq {A B : Scheme.{u}} (f : A ⟶ B) (N J : B.IdealSheafData)
    (a b : ℕ) : (N ^ a ⊔ J ^ b).comap f = (N.comap f) ^ a ⊔ (J.comap f) ^ b := by
  simp only [Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.comap_pow]

private theorem sup_pow_eq_comap_sup_pow {A B : Scheme.{u}} (f : A ⟶ B)
    (N₁ N₂ : B.IdealSheafData) (M₁ M₂ : A.IdealSheafData) (a a' b b' : ℕ)
    (h₁ : M₁ = N₁.comap f) (h₂ : M₂ = N₂.comap f) (ha : a = a') (hb : b = b') :
    M₁ ^ a ⊔ M₂ ^ b = (N₁ ^ a' ⊔ N₂ ^ b').comap f := by
  subst h₁
  subst h₂
  subst ha
  subst hb
  exact (comap_sup_pow_eq f N₁ N₂ _ _).symm

theorem phaseTwoIdeal_comap_topMap_of_comparison (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    (n : ℕ) (A : Principalization.{u}) (T T' : MarkedTriple.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid) (hT' : T'.Valid) (hdim : T.dim ≤ n) (hdim' : T'.dim ≤ n)
    (hmult : T'.mult = T.mult) (hideal : T'.ideal = T.ideal.comap g)
    (hbdry : MarkedTriple.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : BaseChangeHyp hinv A n T g T'.base T'.structMap)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (s' : MarkedBlowupData T'.structMap T'.ideal T'.mult T'.boundary)
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (htopIdeal : s'.ideal s'.length = (s.ideal s.length).comap c.topMap)
    (htopBdry : MarkedTriple.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.topMap))
    (hinveq : phaseTwoInv T' s' = phaseTwoInv T s) :
    phaseTwoIdeal T' s' = (phaseTwoIdeal T s).comap c.topMap := by
  have hNM := topNonMonomial_comap_topMap_of_baseChange hG hinv n A T T' g hT hT' hdim hdim'
    hmult hideal hbdry hbc s s' c htopIdeal htopBdry
  unfold phaseTwoIdeal
  exact sup_pow_eq_comap_sup_pow _ _ _ _ _ T'.mult T.mult (phaseTwoInv T' s') (phaseTwoInv T s)
    hNM htopIdeal hmult hinveq

private theorem callStep_eq_self_of_remarkSeq_none (hinv : IsoInvariance.{u})
    (T : MarkedTriple.{u}) (rc : (S : MarkedTriple.{u}) → S.dim ≤ T.dim → S.Seq)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (topTriple T s J μ).dim ≤ T.dim)
    (h : remarkSeq s J μ (rc (topTriple T s J μ) hd) = none) :
    callStep hinv T rc s J μ = s := by
  have h1 : callStep hinv T rc s J μ = appendCall hinv s J μ (rc (topTriple T s J μ) hd) := by
    unfold callStep
    exact dif_pos hd
  rw [h1]
  unfold appendCall
  rw [h]

private theorem callStep_eq_concat_of_remarkSeq_some (hinv : IsoInvariance.{u})
    (T : MarkedTriple.{u}) (rc : (S : MarkedTriple.{u}) → S.dim ≤ T.dim → S.Seq)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (topTriple T s J μ).dim ≤ T.dim)
    (d : MarkedBlowupData (s.proj s.length ≫ T.structMap) (s.ideal s.length) T.mult
      (s.boundary s.length))
    (h : remarkSeq s J μ (rc (topTriple T s J μ) hd) = some d) :
    callStep hinv T rc s J μ = s.concat d hinv := by
  have h1 : callStep hinv T rc s J μ = appendCall hinv s J μ (rc (topTriple T s J μ) hd) := by
    unfold callStep
    exact dif_pos hd
  rw [h1]
  unfold appendCall
  rw [h]

private def callLevelSquare (T T' : MarkedTriple.{u}) (g : T'.scheme ⟶ T.scheme)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (s' : MarkedBlowupData T'.structMap T'.ideal T'.mult T'.boundary)
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hdim : schemeDim (s.obj s.length) ≤ T.dim)
    (hJ : (topTriple T s J μ).Valid) :
    LevelSquare T g where
  baseScheme := s.obj s.length
  topScheme := s'.obj s'.length
  bottom := s.proj s.length
  structMap := s.proj s.length ≫ T.structMap
  ideal := J
  mult := μ
  boundary := s.boundary s.length
  left := c.topMap
  top := s'.proj s'.length
  bottom_structMap := rfl
  dim_le := hdim
  isPullback := by
    have h := c.topMap_isPullback
    rwa [structMap_toMarkedSeq_eq_proj, structMap_toMarkedSeq_eq_proj] at h
  valid := hJ

private theorem nonempty_pullbackComparison_of_remarkSeq {k₁ k₂ : Type u} [Field k₁] [Field k₂]
    {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k₁)} {q : Y ⟶ Spec (CommRingCat.of k₂)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    {I' : Y.IdealSheafData} {m' : ℕ} {E' : List Y.IdealSheafData}
    (s : MarkedBlowupData p I m E) (s' : MarkedBlowupData q I' m' E')
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (K : (s'.obj s'.length).IdealSheafData) (ν : ℕ)
    (f : s'.obj s'.length ⟶ s.obj s.length)
    (σ : MarkedBlowupSeq (s.proj s.length ≫ p) J μ (s.boundary s.length))
    (σ' : MarkedBlowupSeq (s'.proj s'.length ≫ q) K ν (s'.boundary s'.length))
    (d : MarkedBlowupData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (d' : MarkedBlowupData (s'.proj s'.length ≫ q) (s'.ideal s'.length) m' (s'.boundary s'.length))
    (hrem : remarkSeq s J μ σ = some d) (hrem' : remarkSeq s' K ν σ' = some d')
    (cc : PullbackComparison f σ'.toBlowupSeq σ.toBlowupSeq) :
    Nonempty (PullbackComparison f d'.toSeq d.toSeq) := by
  classical
  by_cases hm : (MarkedBlowupData.ofMarkedSeq σ).IsMarked (s.proj s.length ≫ p)
      (s.ideal s.length) m (s.boundary s.length)
  · by_cases hm' : (MarkedBlowupData.ofMarkedSeq σ').IsMarked (s'.proj s'.length ≫ q)
        (s'.ideal s'.length) m' (s'.boundary s'.length)
    · have he : remarkSeq s J μ σ = some ((MarkedBlowupData.ofMarkedSeq σ).toMarkedData
          (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) hm) := by
        unfold remarkSeq
        exact dif_pos hm
      have he' : remarkSeq s' K ν σ' = some ((MarkedBlowupData.ofMarkedSeq σ').toMarkedData
          (s'.proj s'.length ≫ q) (s'.ideal s'.length) m' (s'.boundary s'.length) hm') := by
        unfold remarkSeq
        exact dif_pos hm'
      have hdd := Option.some.inj (hrem.symm.trans he)
      have hdd' := Option.some.inj (hrem'.symm.trans he')
      subst hdd
      subst hdd'
      exact ⟨PullbackComparison.toData cc⟩
    · have hnone : remarkSeq s' K ν σ' = none := by
        unfold remarkSeq
        exact dif_neg hm'
      exact absurd (hrem'.symm.trans hnone) (Option.some_ne_none d')
  · have hnone : remarkSeq s J μ σ = none := by
      unfold remarkSeq
      exact dif_neg hm
    exact absurd (hrem.symm.trans hnone) (Option.some_ne_none d)

theorem callStep_nonempty_pullbackComparison (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    (n : ℕ) (A B : Principalization.{u}) (_hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    (T T' : MarkedTriple.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid) (hT' : T'.Valid) (_hdim : T.dim ≤ n) (hdim' : T'.dim ≤ n)
    (_hmult : T'.mult = T.mult) (_hideal : T'.ideal = T.ideal.comap g)
    (_hbdry : MarkedTriple.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : BaseChangeHyp hinv A n T g T'.base T'.structMap)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (s' : MarkedBlowupData T'.structMap T'.ideal T'.mult T'.boundary)
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (_htopIdeal : s'.ideal s'.length = (s.ideal s.length).comap c.topMap)
    (htopBdry : MarkedTriple.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.topMap))
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hJ : (topTriple T s J μ).Valid)
    (hJ' : (topTriple T' s' (J.comap c.topMap) μ).Valid)
    (hord : ∀ x : ↥(s.obj s.length), orderAt J x ≤ (μ : ℕ∞))
    (hmark : ∀ (h : (topTriple T s J μ).dim ≤ T.dim)
      (h' : (topTriple T' s' (J.comap c.topMap) μ).dim ≤ T'.dim),
      remarkSeq s J μ (recCall T A (topTriple T s J μ) h) = none ↔
        remarkSeq s' (J.comap c.topMap) μ
          (recCall T' A (topTriple T' s' (J.comap c.topMap) μ) h') = none) :
    Nonempty (PullbackComparison g
      (callStep hinv T' (recCall T' A) s' (J.comap c.topMap) μ).toMarkedSeq.toBlowupSeq
      (callStep hinv T (recCall T A) s J μ).toMarkedSeq.toBlowupSeq) := by
  classical
  have hmg := hG.monomialInputs
  have hdimS : schemeDim (s.obj s.length) ≤ T.dim :=
    MonomialGeomInputs.schemeDim_top_le_dim hmg T hT s
  have hdimS'T : schemeDim (s'.obj s'.length) ≤ T'.dim :=
    MonomialGeomInputs.schemeDim_top_le_dim hmg T' hT' s'
  have hdimS'n : schemeDim (s'.obj s'.length) ≤ n := le_trans hdimS'T hdim'
  have hd : (topTriple T s J μ).dim ≤ T.dim := hdimS
  have hd' : (topTriple T' s' (J.comap c.topMap) μ).dim ≤ T'.dim := hdimS'T
  have hiff := hmark hd hd'
  cases hq : remarkSeq s J μ (recCall T A (topTriple T s J μ) hd) with
  | none =>
      have hq2 : remarkSeq s' (J.comap c.topMap) μ
          (recCall T' A (topTriple T' s' (J.comap c.topMap) μ) hd') = none := hiff.mp hq
      rw [callStep_eq_self_of_remarkSeq_none hinv T (recCall T A) s J μ hd hq,
        callStep_eq_self_of_remarkSeq_none hinv T' (recCall T' A) s' (J.comap c.topMap) μ hd' hq2]
      exact ⟨c⟩
  | some d =>
      cases hq' : remarkSeq s' (J.comap c.topMap) μ
          (recCall T' A (topTriple T' s' (J.comap c.topMap) μ) hd') with
      | none => exact absurd (hq.symm.trans (hiff.mpr hq')) (Option.some_ne_none d)
      | some d' =>
          have hrule : IsPullbackSeq c.topMap
              (recCall T' A (topTriple T' s' (J.comap c.topMap) μ) hd').toBlowupSeq
              (recCall T A (topTriple T s J μ) hd).toBlowupSeq :=
            hbc.rule (callLevelSquare T T' g s s' c J μ hdimS hJ) hord (s'.boundary s'.length)
              htopBdry.symm hJ' hdimS'n
          obtain ⟨cc⟩ := hrule.nonemptyPullbackComparison
          obtain ⟨e⟩ := nonempty_pullbackComparison_of_remarkSeq s s' J μ (J.comap c.topMap) μ
            c.topMap (recCall T A (topTriple T s J μ) hd)
            (recCall T' A (topTriple T' s' (J.comap c.topMap) μ) hd') d d' hq hq' cc
          rw [callStep_eq_concat_of_remarkSeq_some hinv T (recCall T A) s J μ hd d hq,
            callStep_eq_concat_of_remarkSeq_some hinv T' (recCall T' A) s' (J.comap c.topMap) μ
              hd' d' hq']
          exact (isPullbackSeq_concat_marked_two g s d s' d' hinv c e).nonemptyPullbackComparison

private theorem base_comp_comp_apply {A B C D : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    (a : ↥A) : (f ≫ g ≫ h).base a = h.base (g.base (f.base a)) := rfl

private noncomputable def remarkTailData {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupData p I m E) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (σ : MarkedBlowupSeq (s.proj s.length ≫ p) J μ (s.boundary s.length))
    (hm : (MarkedBlowupData.ofMarkedSeq σ).IsMarked (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length)) :
    MarkedBlowupData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) :=
  (MarkedBlowupData.ofMarkedSeq σ).toMarkedData (s.proj s.length ≫ p) (s.ideal s.length) m
    (s.boundary s.length) hm

private theorem base_structMap_mem_coSupport (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) (hJ : (topTriple T s J μ).Valid)
    (σ : MarkedBlowupSeq (s.proj s.length ≫ T.structMap) J μ (s.boundary s.length))
    (j : ℕ) (hj : j ≤ σ.toBlowupSeq.length) (z : ↥(σ.toBlowupSeq.obj j))
    (hz : z ∈ coSupport (σ.ideal j) μ) :
    (σ.toBlowupSeq.structMap j).base z ∈ coSupport J μ := by
  have hval : ∀ l ≤ σ.toBlowupSeq.length, ((topTriple T s J μ).level σ l).Valid := by
    intro l hl
    exact hG.monomialInputs.level_valid (topTriple T s J μ) hJ σ l hl
  have hsub := MarkedBlowupSeq.coSupport_subset_preimage_down
    (orderComapOffExceptional_of_monomialGeomInputs hG.monomialInputs)
    (topTriple T s J μ) σ hval μ le_rfl 0 j (Nat.zero_le j) hj
  have h0 : (σ.toBlowupSeq.down (Nat.zero_le j)).base z ∈ coSupport (σ.ideal 0) μ := hsub hz
  rw [σ.ideal_zero, hinv.coSupport_comap σ.toBlowupSeq.isoZero J μ] at h0
  have hcomp : (σ.toBlowupSeq.structMap j).base z
      = (σ.toBlowupSeq.isoZero.hom).base ((σ.toBlowupSeq.down (Nat.zero_le j)).base z) := by
    rw [BlowupSeq.structMap_def]
    simp
  rw [hcomp]
  exact h0

private theorem exists_coSupport_of_mem_center_concat (hG : GeomInputs.{u})
    (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) (hJ : (topTriple T s J μ).Valid)
    (σ : MarkedBlowupSeq (s.proj s.length ≫ T.structMap) J μ (s.boundary s.length))
    (hm : (MarkedBlowupData.ofMarkedSeq σ).IsMarked (s.proj s.length ≫ T.structMap)
      (s.ideal s.length) T.mult (s.boundary s.length))
    (i : ℕ) (hi₀ : s.length ≤ i)
    (hi : i < (s.concat (remarkTailData s J μ σ hm) hinv).length)
    (z : ↥((s.concat (remarkTailData s J μ σ hm) hinv).obj i))
    (hz : z ∈ ((s.concat (remarkTailData s J μ σ hm) hinv).center i).support) :
    ∃ x : ↥(s.obj s.length), x ∈ coSupport J μ ∧
      ((s.concat (remarkTailData s J μ σ hm) hinv).proj i).base z = (s.proj s.length).base x := by
  have hdl : (remarkTailData s J μ σ hm).length = σ.toBlowupSeq.length := rfl
  rw [MarkedBlowupData.concat_length, hdl] at hi
  have hprojd : ∀ j : ℕ, (remarkTailData s J μ σ hm).proj j = σ.toBlowupSeq.structMap j := by
    intro j
    refine Eq.trans (MarkedBlowupData.proj_eq_structMap (remarkTailData s J μ σ hm) j) ?_
    exact BlowupData.structMap_toSeq_ofSeq σ.toBlowupSeq j
  rcases Nat.eq_or_lt_of_le hi₀ with heq | hlt
  · subst heq
    have hσ0 : 0 < σ.toBlowupSeq.length := by omega
    have hz1 : z ∈ ((s.concatData (remarkTailData s J μ σ hm)).center s.length).support := hz
    rw [MarkedBlowupData.concatData_center_junction s (remarkTailData s J μ σ hm)] at hz1
    have hz2 := AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.1 hz1
    have hz3 := AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.1 hz2
    have hz4 : (σ.toBlowupSeq.isoZero.inv).base
        ((eqToHom (MarkedBlowupData.concatData_obj_le s (remarkTailData s J μ σ hm)
          (le_refl s.length))).base z) ∈ coSupport (σ.ideal 0) μ :=
      σ.center_order 0 hσ0 hz3
    have hx0 := base_structMap_mem_coSupport hG hinv T s J μ hJ σ 0 (Nat.zero_le _) _ hz4
    refine ⟨(eqToHom (MarkedBlowupData.concatData_obj_le s (remarkTailData s J μ σ hm)
      (le_refl s.length))).base z, ?_, ?_⟩
    · rw [BlowupSeq.structMap_zero] at hx0
      have hcan : ∀ u : ↥(s.obj s.length),
          (σ.toBlowupSeq.isoZero.hom).base ((σ.toBlowupSeq.isoZero.inv).base u) = u := by
        intro u
        simp
      rwa [hcan] at hx0
    · rw [MarkedBlowupData.concat_proj,
        MarkedBlowupData.concatProj_le s (remarkTailData s J μ σ hm) (le_refl s.length)]
      exact AlgebraicGeometry.Scheme.Hom.comp_apply _ _ z
  · have hkσ : i - s.length < σ.toBlowupSeq.length := by omega
    have hz1 : z ∈ ((s.concatData (remarkTailData s J μ σ hm)).center i).support := hz
    rw [MarkedBlowupData.concatData_center_gt s (remarkTailData s J μ σ hm) hlt] at hz1
    have hz2 := AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.1 hz1
    have hz3 : ((eqToHom (MarkedBlowupData.concatData_obj_gt s (remarkTailData s J μ σ hm)
        hlt)).base z) ∈ coSupport (σ.ideal (i - s.length)) μ :=
      σ.center_order (i - s.length) hkσ hz2
    have hx0 := base_structMap_mem_coSupport hG hinv T s J μ hJ σ (i - s.length)
      (le_of_lt hkσ) _ hz3
    refine ⟨_, hx0, ?_⟩
    rw [MarkedBlowupData.concat_proj,
      MarkedBlowupData.concatProj_gt s (remarkTailData s J μ σ hm) hlt, hprojd]
    exact base_comp_comp_apply _ _ _ z

private theorem center_miss_of_coSupport_empty_concat (hG : GeomInputs.{u})
    (hinv : IsoInvariance.{u})
    (T T' : MarkedTriple.{u}) (g : T'.scheme ⟶ T.scheme) (hT : T.Valid)
    (n : ℕ) (A : Principalization.{u})
    (hbc : BaseChangeHyp hinv A n T g T'.base T'.structMap)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (s' : MarkedBlowupData T'.structMap T'.ideal T'.mult T'.boundary)
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) (hJ : (topTriple T s J μ).Valid)
    (hempty : coSupport (J.comap c.topMap) μ = ∅)
    (σ : MarkedBlowupSeq (s.proj s.length ≫ T.structMap) J μ (s.boundary s.length))
    (hm : (MarkedBlowupData.ofMarkedSeq σ).IsMarked (s.proj s.length ≫ T.structMap)
      (s.ideal s.length) T.mult (s.boundary s.length))
    (D : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (hD : D = s.concat (remarkTailData s J μ σ hm) hinv)
    (i : ℕ) (hi₀ : s.length ≤ i) (hi : i < D.length)
    (z : ↥(D.obj i)) (hz : z ∈ (D.center i).support) (y : ↥T'.scheme) :
    g.base y ≠ ((D.proj i).base z) := by
  subst hD
  obtain ⟨x, hx, hproj⟩ :=
    exists_coSupport_of_mem_center_concat hG hinv T s J μ hJ σ hm i hi₀ hi z hz
  intro hcon
  rw [hproj] at hcon
  have hsq : IsPullback c.topMap (s'.proj s'.length) (s.proj s.length) g := by
    have h := c.topMap_isPullback
    rwa [structMap_toMarkedSeq_eq_proj, structMap_toMarkedSeq_eq_proj] at h
  obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback hsq x y hcon.symm
  have hdimS := MonomialGeomInputs.schemeDim_top_le_dim hG.monomialInputs T hT s
  have hvalS := MonomialGeomInputs.topLevel_valid hG.monomialInputs T hT s
  have hord : orderAt (J.comap c.topMap) w = orderAt J (c.topMap.base w) :=
    LevelSquare.orderAt_comap_left (PullbackComparison.stepSquare g s s' c hdimS hvalS) hT
      hbc.order J w
  have hmem : w ∈ coSupport (J.comap c.topMap) μ := by
    rw [mem_coSupport_iff, hord, hw]
    exact (mem_coSupport_iff J μ x).1 hx
  rw [hempty] at hmem
  simp only [Set.mem_empty_iff_false] at hmem

theorem callStep_center_miss_of_coSupport_empty (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    (n : ℕ) (A B : Principalization.{u}) (_hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    (T T' : MarkedTriple.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid) (_hT' : T'.Valid) (_hdim : T.dim ≤ n) (_hdim' : T'.dim ≤ n)
    (_hmult : T'.mult = T.mult) (_hideal : T'.ideal = T.ideal.comap g)
    (_hbdry : MarkedTriple.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : BaseChangeHyp hinv A n T g T'.base T'.structMap)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (s' : MarkedBlowupData T'.structMap T'.ideal T'.mult T'.boundary)
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (_htopIdeal : s'.ideal s'.length = (s.ideal s.length).comap c.topMap)
    (_htopBdry : MarkedTriple.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.topMap))
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hJ : (topTriple T s J μ).Valid)
    (hempty : coSupport (J.comap c.topMap) μ = ∅)
    (i : ℕ) (hi₀ : s.length ≤ i) (hi : i < (callStep hinv T (recCall T A) s J μ).length)
    (z : ↥((callStep hinv T (recCall T A) s J μ).obj i))
    (hz : z ∈ ((callStep hinv T (recCall T A) s J μ).center i).support) (y : ↥T'.scheme) :
    g.base y ≠ ((callStep hinv T (recCall T A) s J μ).proj i).base z := by
  classical
  by_cases hd : (topTriple T s J μ).dim ≤ T.dim
  · by_cases hm : (MarkedBlowupData.ofMarkedSeq (callSeq T (recCall T A) s J μ hd)).IsMarked
        (s.proj s.length ≫ T.structMap) (s.ideal s.length) T.mult (s.boundary s.length)
    · exact center_miss_of_coSupport_empty_concat hG hinv T T' g hT n A hbc s s' c J μ hJ hempty
        (callSeq T (recCall T A) s J μ hd) hm (callStep hinv T (recCall T A) s J μ)
        (callStep_eq_concat hinv T (recCall T A) s J μ hd hm) i hi₀ hi z hz y
    · exfalso
      have hrs : remarkSeq s J μ (recCall T A (topTriple T s J μ) hd) = none := by
        unfold remarkSeq
        exact dif_neg hm
      have h1 : callStep hinv T (recCall T A) s J μ
          = appendCall hinv s J μ (recCall T A (topTriple T s J μ) hd) := by
        unfold callStep
        exact dif_pos hd
      have he : callStep hinv T (recCall T A) s J μ = s := by
        rw [h1]
        unfold appendCall
        rw [hrs]
      rw [he] at hi
      omega
  · exfalso
    have he : callStep hinv T (recCall T A) s J μ = s := by
      unfold callStep
      exact dif_neg hd
    rw [he] at hi
    omega

private theorem callStep_cases (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : (S : MarkedTriple.{u}) → S.dim ≤ T.dim → S.Seq)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    callStep hinv T rc s J μ = s ∨
      ∃ t : MarkedBlowupData (s.proj s.length ≫ T.structMap) (s.ideal s.length) T.mult
        (s.boundary s.length), callStep hinv T rc s J μ = s.concat t hinv := by
  unfold callStep
  by_cases hd : (topTriple T s J μ).dim ≤ T.dim
  · rw [dif_pos hd]
    unfold appendCall
    cases hrem : remarkSeq s J μ (rc (topTriple T s J μ) hd) with
    | none => exact Or.inl rfl
    | some d => exact Or.inr ⟨d, rfl⟩
  · rw [dif_neg hd]
    exact Or.inl rfl

theorem callStep_skip_nonempty_pullbackComparison (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    (n : ℕ) (A B : Principalization.{u}) (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    (T T' : MarkedTriple.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid) (hT' : T'.Valid) (hdim : T.dim ≤ n) (hdim' : T'.dim ≤ n)
    (hmult : T'.mult = T.mult) (hideal : T'.ideal = T.ideal.comap g)
    (hbdry : MarkedTriple.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : BaseChangeHyp hinv A n T g T'.base T'.structMap)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (s' : MarkedBlowupData T'.structMap T'.ideal T'.mult T'.boundary)
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (htopIdeal : s'.ideal s'.length = (s.ideal s.length).comap c.topMap)
    (htopBdry : MarkedTriple.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.topMap))
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hJ : (topTriple T s J μ).Valid)
    (hempty : coSupport (J.comap c.topMap) μ = ∅) :
    Nonempty (PullbackComparison g s'.toMarkedSeq.toBlowupSeq
      (callStep hinv T (recCall T A) s J μ).toMarkedSeq.toBlowupSeq) := by
  rcases callStep_cases hinv T (recCall T A) s J μ with heq | ⟨t, heq⟩
  · rw [heq]
    exact ⟨c⟩
  · have hmiss := callStep_center_miss_of_coSupport_empty hG hinv n A B hspec T T' g hT hT' hdim
      hdim' hmult hideal hbdry hbc s s' c htopIdeal htopBdry J μ hJ hempty
    have hconcat : (s.concat t hinv).toBlowupData
        = s.toBlowupData.concat t.toBlowupData := by
      rw [MarkedBlowupData.concat_toBlowupData]
      rfl
    have hseq : (s.concat t hinv).toMarkedSeq.toBlowupSeq
        = (s.toBlowupData.concat t.toBlowupData).toSeq :=
      congrArg (fun D : BlowupData T.scheme => D.toSeq) hconcat
    have h0 : ∀ i : ℕ, s.length ≤ i → i < (s.concat t hinv).length →
        ∀ z : ↥((s.concat t hinv).obj i), z ∈ ((s.concat t hinv).center i).support →
          ∀ y : ↥T'.scheme, g.base y ≠ ((s.concat t hinv).proj i).base z := by
      rw [← heq]
      exact hmiss
    have h0' : ∀ i : ℕ, s.length ≤ i → i < s.length + t.length →
        ∀ z : ↥((s.concat t hinv).obj i), z ∈ ((s.concat t hinv).center i).support →
          ∀ y : ↥T'.scheme, g.base y ≠ ((s.concat t hinv).proj i).base z := by
      intro i hi0 hi
      refine h0 i hi0 ?_
      rw [MarkedBlowupData.concat_length]
      exact hi
    have hproj : ∀ i : ℕ,
        (s.concat t hinv).toBlowupData.proj i = (s.concat t hinv).proj i := by
      intro i
      rw [MarkedBlowupData.proj_eq_structMap]
      exact (BlowupData.toSeq_structMap (s.concat t hinv).toBlowupData i).symm
    have key : ∀ i : ℕ, s.toBlowupData.length ≤ i →
        i < s.toBlowupData.length + t.toBlowupData.length →
        ∀ z : ↥((s.toBlowupData.concat t.toBlowupData).obj i),
          z ∈ ((s.toBlowupData.concat t.toBlowupData).center i).support →
          ∀ y : ↥T'.scheme,
            g.base y ≠ ((s.toBlowupData.concat t.toBlowupData).proj i).base z := by
      rw [← hconcat]
      intro i hi0 hi z hz y
      rw [hproj i]
      exact h0' i hi0 hi z hz y
    rw [heq, hseq]
    exact PullbackComparison.nonempty_concatSkip g s'.toBlowupData s.toBlowupData
      t.toBlowupData c key

theorem phaseOneStep_nonempty_pullbackComparison (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    (n : ℕ) (A B : Principalization.{u}) (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    (T T' : MarkedTriple.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid) (hT' : T'.Valid) (hdim : T.dim ≤ n) (hdim' : T'.dim ≤ n)
    (hmult : T'.mult = T.mult) (hideal : T'.ideal = T.ideal.comap g)
    (hbdry : MarkedTriple.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : BaseChangeHyp hinv A n T g T'.base T'.structMap)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (s' : MarkedBlowupData T'.structMap T'.ideal T'.mult T'.boundary)
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (htopIdeal : s'.ideal s'.length = (s.ideal s.length).comap c.topMap)
    (htopBdry : MarkedTriple.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.topMap))
    (hcont : PhaseOneCont T s) (hcont' : PhaseOneCont T' s')
    (hinveq : phaseOneInv T' s' = phaseOneInv T s)
    (hmark : ∀ (h : (topTriple T s (topNonMonomial T s) (phaseOneInv T s)).dim ≤ T.dim)
      (h' : (topTriple T' s' ((topNonMonomial T s).comap c.topMap)
        (phaseOneInv T s)).dim ≤ T'.dim),
      remarkSeq s (topNonMonomial T s) (phaseOneInv T s)
          (recCall T A (topTriple T s (topNonMonomial T s) (phaseOneInv T s)) h) = none ↔
        remarkSeq s' ((topNonMonomial T s).comap c.topMap) (phaseOneInv T s)
          (recCall T' A
            (topTriple T' s' ((topNonMonomial T s).comap c.topMap) (phaseOneInv T s)) h')
          = none) :
    Nonempty (PullbackComparison g
      (phaseOneStep hinv T' (recCall T' A) s').toMarkedSeq.toBlowupSeq
      (phaseOneStep hinv T (recCall T A) s).toMarkedSeq.toBlowupSeq) := by
  have hNM : topNonMonomial T' s' = (topNonMonomial T s).comap c.topMap :=
    topNonMonomial_comap_topMap_of_baseChange hG hinv n A T T' g hT hT' hdim hdim' hmult hideal
      hbdry hbc s s' c htopIdeal htopBdry
  have hJ : (topTriple T s (topNonMonomial T s) (phaseOneInv T s)).Valid :=
    phaseOneTriple_valid hG hT s hcont
  have hJ' : (topTriple T' s' (topNonMonomial T' s') (phaseOneInv T' s')).Valid :=
    phaseOneTriple_valid hG hT' s' hcont'
  rw [hNM, hinveq] at hJ'
  have hord : ∀ x : ↥(s.obj s.length),
      orderAt (topNonMonomial T s) x ≤ ((phaseOneInv T s : ℕ) : ℕ∞) :=
    fun x => orderAt_topNonMonomial_le_phaseOneInv hG hT s x
  have key := callStep_nonempty_pullbackComparison hG hinv n A B hspec T T' g hT hT' hdim hdim'
    hmult hideal hbdry hbc s s' c htopIdeal htopBdry (topNonMonomial T s) (phaseOneInv T s)
    hJ hJ' hord hmark
  have hL : phaseOneStep hinv T (recCall T A) s
      = callStep hinv T (recCall T A) s (topNonMonomial T s) (phaseOneInv T s) := rfl
  have hU : phaseOneStep hinv T' (recCall T' A) s'
      = callStep hinv T' (recCall T' A) s' (topNonMonomial T' s') (phaseOneInv T' s') := rfl
  rw [hNM, hinveq] at hU
  rw [hL, hU]
  exact key

private theorem callStep_congr (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : (S : MarkedTriple.{u}) → S.dim ≤ T.dim → S.Seq)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (J K : (s.obj s.length).IdealSheafData) (μ ν : ℕ) (hJK : J = K) (hμν : μ = ν) :
    callStep hinv T rc s J μ = callStep hinv T rc s K ν := by
  subst hJK
  subst hμν
  rfl

private theorem topTriple_valid_congr (T : MarkedTriple.{u})
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (J K : (s.obj s.length).IdealSheafData) (μ ν : ℕ) (hJK : J = K) (hμν : μ = ν)
    (h : (topTriple T s J μ).Valid) : (topTriple T s K ν).Valid := by
  subst hJK
  subst hμν
  exact h

theorem phaseTwoStep_nonempty_pullbackComparison (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u})
    (n : ℕ) (A B : Principalization.{u}) (hspec : IsOrderRedSpec (fun d => d ≤ n) A B)
    (T T' : MarkedTriple.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid) (hT' : T'.Valid) (hdim : T.dim ≤ n) (hdim' : T'.dim ≤ n)
    (hmult : T'.mult = T.mult) (hideal : T'.ideal = T.ideal.comap g)
    (hbdry : MarkedTriple.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : BaseChangeHyp hinv A n T g T'.base T'.structMap)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (s' : MarkedBlowupData T'.structMap T'.ideal T'.mult T'.boundary)
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (htopIdeal : s'.ideal s'.length = (s.ideal s.length).comap c.topMap)
    (htopBdry : MarkedTriple.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.topMap))
    (hcont : PhaseTwoCont T s) (hcont' : PhaseTwoCont T' s')
    (hinveq : phaseTwoInv T' s' = phaseTwoInv T s)
    (hmark : ∀ (h : (topTriple T s (phaseTwoIdeal T s)
        (T.mult * phaseTwoInv T s)).dim ≤ T.dim)
      (h' : (topTriple T' s' ((phaseTwoIdeal T s).comap c.topMap)
        (T.mult * phaseTwoInv T s)).dim ≤ T'.dim),
      remarkSeq s (phaseTwoIdeal T s) (T.mult * phaseTwoInv T s)
          (recCall T A
            (topTriple T s (phaseTwoIdeal T s) (T.mult * phaseTwoInv T s)) h) = none ↔
        remarkSeq s' ((phaseTwoIdeal T s).comap c.topMap) (T.mult * phaseTwoInv T s)
          (recCall T' A
            (topTriple T' s' ((phaseTwoIdeal T s).comap c.topMap)
              (T.mult * phaseTwoInv T s)) h') = none) :
    Nonempty (PullbackComparison g
      (phaseTwoStep hinv T' (recCall T' A) s').toMarkedSeq.toBlowupSeq
      (phaseTwoStep hinv T (recCall T A) s).toMarkedSeq.toBlowupSeq) := by
  have hJideal : phaseTwoIdeal T' s' = (phaseTwoIdeal T s).comap c.topMap :=
    phaseTwoIdeal_comap_topMap_of_comparison hG hinv n A T T' g hT hT' hdim hdim' hmult hideal
      hbdry hbc s s' c htopIdeal htopBdry hinveq
  have hmu : T'.mult * phaseTwoInv T' s' = T.mult * phaseTwoInv T s := by
    rw [hinveq, hmult]
  have hJ : (topTriple T s (phaseTwoIdeal T s) (T.mult * phaseTwoInv T s)).Valid :=
    phaseTwoTriple_valid hG hT s hcont
  have hJ'0 : (topTriple T' s' (phaseTwoIdeal T' s') (T'.mult * phaseTwoInv T' s')).Valid :=
    phaseTwoTriple_valid hG hT' s' hcont'
  have hJ' : (topTriple T' s' ((phaseTwoIdeal T s).comap c.topMap)
      (T.mult * phaseTwoInv T s)).Valid :=
    topTriple_valid_congr T' s' (phaseTwoIdeal T' s')
      ((phaseTwoIdeal T s).comap c.topMap) (T'.mult * phaseTwoInv T' s')
      (T.mult * phaseTwoInv T s) hJideal hmu hJ'0
  have hord := orderAt_phaseTwoIdeal_le hG hT s hcont
  have hA : phaseTwoStep hinv T (recCall T A) s
      = callStep hinv T (recCall T A) s (phaseTwoIdeal T s) (T.mult * phaseTwoInv T s) := rfl
  have hB0 : phaseTwoStep hinv T' (recCall T' A) s'
      = callStep hinv T' (recCall T' A) s' (phaseTwoIdeal T' s')
        (T'.mult * phaseTwoInv T' s') := rfl
  have hB : phaseTwoStep hinv T' (recCall T' A) s'
      = callStep hinv T' (recCall T' A) s' ((phaseTwoIdeal T s).comap c.topMap)
        (T.mult * phaseTwoInv T s) :=
    hB0.trans
      (callStep_congr hinv T' (recCall T' A) s' (phaseTwoIdeal T' s')
        ((phaseTwoIdeal T s).comap c.topMap) (T'.mult * phaseTwoInv T' s')
        (T.mult * phaseTwoInv T s) hJideal hmu)
  rw [hA, hB]
  exact callStep_nonempty_pullbackComparison hG hinv n A B hspec T T' g hT hT' hdim hdim' hmult
    hideal hbdry hbc s s' c htopIdeal htopBdry (phaseTwoIdeal T s) (T.mult * phaseTwoInv T s)
    hJ hJ' hord hmark

theorem coSupport_topNonMonomial_comap_eq_empty_of_phaseOneInv_lt (hG : GeomInputs.{u})
    (hinv : IsoInvariance.{u}) (n : ℕ) (A : Principalization.{u})
    (T T' : MarkedTriple.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid) (hT' : T'.Valid) (hdim : T.dim ≤ n) (hdim' : T'.dim ≤ n)
    (hmult : T'.mult = T.mult) (hideal : T'.ideal = T.ideal.comap g)
    (hbdry : MarkedTriple.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : BaseChangeHyp hinv A n T g T'.base T'.structMap)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (s' : MarkedBlowupData T'.structMap T'.ideal T'.mult T'.boundary)
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (htopIdeal : s'.ideal s'.length = (s.ideal s.length).comap c.topMap)
    (htopBdry : MarkedTriple.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.topMap))
    (hlt : phaseOneInv T' s' < phaseOneInv T s) :
    coSupport ((topNonMonomial T s).comap c.topMap) (phaseOneInv T s) = ∅ := by
  have hNM : topNonMonomial T' s' = (topNonMonomial T s).comap c.topMap :=
    topNonMonomial_comap_topMap_of_baseChange hG hinv n A T T' g hT hT' hdim hdim' hmult hideal
      hbdry hbc s s' c htopIdeal htopBdry
  refine Set.eq_empty_of_subset_empty ?_
  intro y hy
  have hy' := (mem_coSupport_iff ((topNonMonomial T s).comap c.topMap) (phaseOneInv T s) y).1 hy
  rw [← hNM] at hy'
  have hle : orderAt (topNonMonomial T' s') y ≤ ((phaseOneInv T' s' : ℕ) : ℕ∞) :=
    orderAt_topNonMonomial_le_phaseOneInv hG hT' s' y
  have hcast : ((phaseOneInv T s : ℕ) : ℕ∞) ≤ ((phaseOneInv T' s' : ℕ) : ℕ∞) := hy'.trans hle
  have hnat : phaseOneInv T s ≤ phaseOneInv T' s' := by exact_mod_cast hcast
  exact absurd hnat (not_le.mpr hlt)

private theorem le_of_mul_le_mul_cast (m p : ℕ) (hp : 1 ≤ p) (a : ℕ∞)
    (h : ((m * p : ℕ) : ℕ∞) ≤ ((p : ℕ) : ℕ∞) * a) : ((m : ℕ) : ℕ∞) ≤ a := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · exact le_top
  · obtain ⟨a₀, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    have h' : m * p ≤ p * a₀ := by exact_mod_cast h
    have h'' : p * m ≤ p * a₀ := by
      rw [Nat.mul_comm p m]
      exact h'
    have hle : m ≤ a₀ := Nat.le_of_mul_le_mul_left h'' (by omega)
    exact_mod_cast hle

theorem coSupport_phaseTwoIdeal_comap_eq_empty_of_phaseTwoInv_lt (hG : GeomInputs.{u})
    (hinv : IsoInvariance.{u}) (n : ℕ) (A : Principalization.{u})
    (T T' : MarkedTriple.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid) (hT' : T'.Valid) (hdim : T.dim ≤ n) (hdim' : T'.dim ≤ n)
    (hmult : T'.mult = T.mult) (hideal : T'.ideal = T.ideal.comap g)
    (hbdry : MarkedTriple.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : BaseChangeHyp hinv A n T g T'.base T'.structMap)
    (s : MarkedBlowupData T.structMap T.ideal T.mult T.boundary)
    (s' : MarkedBlowupData T'.structMap T'.ideal T'.mult T'.boundary)
    (c : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (htopIdeal : s'.ideal s'.length = (s.ideal s.length).comap c.topMap)
    (htopBdry : MarkedTriple.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.topMap))
    (hlt : phaseTwoInv T' s' < phaseTwoInv T s) :
    coSupport ((phaseTwoIdeal T s).comap c.topMap) (T.mult * phaseTwoInv T s) = ∅ := by
  have hmg := hG.monomialInputs
  have hvalS' := MonomialGeomInputs.topLevel_valid hmg T' hT' s'
  have hchar : CharZero T'.base := hvalS'.charZero
  have hsmooth : AlgebraicGeometry.Smooth (s'.proj s'.length ≫ T'.structMap) := hvalS'.smooth
  have hm1 : 1 ≤ T.mult := hT.one_le_mult
  have hp1 : 1 ≤ phaseTwoInv T s := by omega
  have hNM : topNonMonomial T' s' = (topNonMonomial T s).comap c.topMap :=
    topNonMonomial_comap_topMap_of_baseChange hG hinv n A T T' g hT hT' hdim hdim' hmult hideal
      hbdry hbc s s' c htopIdeal htopBdry
  have hPT : (phaseTwoIdeal T s).comap c.topMap
      = topNonMonomial T' s' ^ T.mult ⊔ s'.ideal s'.length ^ phaseTwoInv T s := by
    unfold phaseTwoIdeal
    rw [hNM, htopIdeal]
    exact comap_sup_pow_eq c.topMap (topNonMonomial T s) (s.ideal s.length) T.mult
      (phaseTwoInv T s)
  rw [hPT]
  refine Set.eq_empty_of_subset_empty ?_
  intro x hx
  exfalso
  have hx0 : ((T.mult * phaseTwoInv T s : ℕ) : ℕ∞)
      ≤ orderAt (topNonMonomial T' s' ^ T.mult ⊔ s'.ideal s'.length ^ phaseTwoInv T s) x :=
    (mem_coSupport_iff _ _ _).1 hx
  have hsup : orderAt (topNonMonomial T' s' ^ T.mult ⊔ s'.ideal s'.length ^ phaseTwoInv T s) x
      = min (orderAt (topNonMonomial T' s' ^ T.mult) x)
        (orderAt (s'.ideal s'.length ^ phaseTwoInv T s) x) :=
    orderAt_sup _ _ x
  have hmin := le_trans hx0 (le_of_eq hsup)
  have hxN : ((T.mult * phaseTwoInv T s : ℕ) : ℕ∞)
      ≤ orderAt (topNonMonomial T' s' ^ T.mult) x := le_trans hmin (min_le_left _ _)
  have hxI : ((T.mult * phaseTwoInv T s : ℕ) : ℕ∞)
      ≤ orderAt (s'.ideal s'.length ^ phaseTwoInv T s) x := le_trans hmin (min_le_right _ _)
  have hpowI : orderAt (s'.ideal s'.length ^ phaseTwoInv T s) x
      = ((phaseTwoInv T s : ℕ) : ℕ∞) * orderAt (s'.ideal s'.length) x :=
    orderAt_pow T'.base (s'.proj s'.length ≫ T'.structMap) (s'.ideal s'.length)
      (phaseTwoInv T s) x
  have hpowN : orderAt (topNonMonomial T' s' ^ T.mult) x
      = ((T.mult : ℕ) : ℕ∞) * orderAt (topNonMonomial T' s') x :=
    orderAt_pow T'.base (s'.proj s'.length ≫ T'.structMap) (topNonMonomial T' s') T.mult x
  have hA : ((T.mult : ℕ) : ℕ∞) ≤ orderAt (s'.ideal s'.length) x :=
    le_of_mul_le_mul_cast T.mult (phaseTwoInv T s) hp1 (orderAt (s'.ideal s'.length) x)
      (le_trans hxI (le_of_eq hpowI))
  have hmultE : ((T'.mult : ℕ) : ℕ∞) = ((T.mult : ℕ) : ℕ∞) := by rw [hmult]
  have hmem : x ∈ coSupport (s'.ideal s'.length) T'.mult :=
    (mem_coSupport_iff _ _ _).2 (hmultE.trans_le hA)
  have hb := orderAt_topNonMonomial_le_phaseTwoInv hG hT' s' x hmem
  have hxN2 : ((T.mult * phaseTwoInv T s : ℕ) : ℕ∞)
      ≤ ((T.mult : ℕ) : ℕ∞) * orderAt (topNonMonomial T' s') x :=
    le_trans hxN (le_of_eq hpowN)
  have hxN3 : ((phaseTwoInv T s * T.mult : ℕ) : ℕ∞)
      ≤ ((T.mult : ℕ) : ℕ∞) * orderAt (topNonMonomial T' s') x := by
    rw [Nat.mul_comm (phaseTwoInv T s) T.mult]
    exact hxN2
  have hC : ((phaseTwoInv T s : ℕ) : ℕ∞) ≤ orderAt (topNonMonomial T' s') x :=
    le_of_mul_le_mul_cast (phaseTwoInv T s) T.mult hm1 (orderAt (topNonMonomial T' s') x) hxN3
  have hfin : ((phaseTwoInv T s : ℕ) : ℕ∞) ≤ ((phaseTwoInv T' s' : ℕ) : ℕ∞) := le_trans hC hb
  have hnat : phaseTwoInv T s ≤ phaseTwoInv T' s' := by exact_mod_cast hfin
  omega

end Hironaka

end
