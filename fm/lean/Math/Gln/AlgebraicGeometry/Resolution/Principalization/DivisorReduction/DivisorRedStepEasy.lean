import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.CartierComponents
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.ForMathlib.SchemeLemmas
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimDrop
import Gln.AlgebraicGeometry.Resolution.Principalization.DimFinite
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepRules
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.AmbientTower
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ComponentsAlongSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqBookkeeping
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

private theorem krullDim_ne_bot_of_nonempty (X : Scheme.{u}) [Nonempty ↥X] :
    topologicalKrullDim ↥X ≠ ⊥ := by
  intro hb
  have hb' : Order.krullDim (IrreducibleCloseds ↥X) = ⊥ := hb
  have hE : IsEmpty (IrreducibleCloseds ↥X) := Order.krullDim_eq_bot_iff.mp hb'
  obtain ⟨x⟩ := ‹Nonempty ↥X›
  exact hE.false ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩

theorem one_le_schemeDim (X : Scheme.{u}) [Nonempty ↥X] : 1 ≤ schemeDim X := by
  rw [schemeDim_eq]
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp (krullDim_ne_bot_of_nonempty X)
  rw [← hn, dimShift_coe]
  exact Nat.le_add_left 1 _

theorem schemeDim_eq_zero_of_isEmpty (X : Scheme.{u}) [IsEmpty ↥X] : schemeDim X = 0 := by
  have hE : IsEmpty (IrreducibleCloseds ↥X) := by
    constructor
    intro C
    obtain ⟨x, -⟩ := C.2.1
    exact isEmptyElim x
  have h : topologicalKrullDim ↥X = ⊥ := Order.krullDim_eq_bot_iff.mpr hE
  rw [schemeDim_eq, h, dimShift_bot]

private theorem nonempty_subschemeHomeo {X : Scheme.{u}} (D : X.IdealSheafData) :
    Nonempty (↥D.subscheme ≃ₜ ↥(Set.range ⇑D.subschemeι)) :=
  ⟨(Scheme.Hom.isClosedEmbedding D.subschemeι).toIsEmbedding.toHomeomorph⟩

private theorem isClosed_range_subschemeι {X : Scheme.{u}} (D : X.IdealSheafData) :
    IsClosed (Set.range ⇑D.subschemeι) :=
  (Scheme.Hom.isClosedEmbedding D.subschemeι).isClosed_range

theorem schemeDim_subscheme_lt_of_isEffectiveCartier (X : Scheme.{u}) [Nonempty ↥X]
    (hfin : topologicalKrullDim ↥X < ⊤) (D : X.IdealSheafData) (hD : IsEffectiveCartier D) :
    schemeDim D.subscheme < schemeDim X := by
  rcases isEmpty_or_nonempty ↥D.subscheme with hem | hne
  · have := hem
    rw [schemeDim_eq_zero_of_isEmpty D.subscheme]
    exact lt_of_lt_of_le Nat.zero_lt_one (one_le_schemeDim X)
  · have := hne
    obtain ⟨e⟩ := nonempty_subschemeHomeo D
    have hrange : Set.range ⇑D.subschemeι = (D.support : Set ↥X) :=
      Scheme.IdealSheafData.range_subschemeι D
    refine schemeDim_lt_of_homeomorph_isClosed X D.subscheme (Set.range ⇑D.subschemeι)
      (isClosed_range_subschemeι D) ?_ ?_ hfin e
    · exact Set.range_nonempty _
    · intro C hC hsub
      rw [hrange] at hsub
      exact hD.not_irreducibleComponent_subset_support hC hsub

theorem isOpen_setOf_connectedComponent_subset {X : Type u} [TopologicalSpace X]
    [NoetherianSpace X] (P : Set X) : IsOpen {x : X | connectedComponent x ⊆ P} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨connectedComponent x, ?_, isOpen_connectedComponent_of_noetherianSpace X x,
    mem_connectedComponent⟩
  intro y hy
  show connectedComponent y ⊆ P
  rw [← connectedComponent_eq hy]
  exact hx

theorem isOpen_setOf_connectedComponent_subset_preimage_subschemeι (X : Scheme.{u})
    [AlgebraicGeometry.IsNoetherian X] (D : X.IdealSheafData) (P : Set ↥X) :
    IsOpen {x : ↥D.subscheme | connectedComponent x ⊆ ⇑D.subschemeι ⁻¹' P} := by
  have := Hironaka.noetherianSpace_subscheme D
  exact isOpen_setOf_connectedComponent_subset _

theorem properCenters_of_valid (T : MarkedTriple.{u}) (hV : T.Valid) (_hm : 1 ≤ T.mult)
    (s : T.Seq) : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters :=
  MarkedBlowupSeq.properCenters_ofMarkedSeq effectiveCartierNoComponent hV s

theorem isOpen_preLocus (T : MarkedTriple.{u}) (hV : T.Valid) (j : ℕ)
    (hj : j < T.boundary.length) :
    IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' coSupport T.ideal T.mult} := by
  have := hV.isNoetherian
  have hN : NoetherianSpace ↥T.scheme := inferInstance
  obtain ⟨e⟩ := nonempty_subschemeHomeo (T.boundary.get ⟨j, hj⟩)
  have : NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    noetherianSpace_of_surjective _ e.symm.continuous e.symm.surjective
  exact isOpen_setOf_connectedComponent_subset _

theorem isOpen_preLocus_of_isNoetherian (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length) :
    IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' coSupport T.ideal T.mult} :=
  isOpen_setOf_connectedComponent_subset_preimage_subschemeι T.scheme
    (T.boundary.get ⟨j, hj⟩) (coSupport T.ideal T.mult)

private theorem get_mem_boundary (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.boundary.get ⟨j, hj⟩ ∈ T.boundary := by
  simp

theorem lowerTriple_dim_lt (T : MarkedTriple.{u}) (hV : T.Valid)
    (hne : (coSupport T.ideal T.mult).Nonempty) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData) :
    (DivisorRedStep.lowerTriple T j hj I₀ E₀).dim < T.dim := by
  obtain ⟨x, -⟩ := hne
  have : Nonempty ↥T.scheme := ⟨x⟩
  have hsd : IsSmoothDivisor T.structMap (T.boundary.get ⟨j, hj⟩) :=
    hV.snc.1 _ (get_mem_boundary T j hj)
  have hcart : IsEffectiveCartier (T.boundary.get ⟨j, hj⟩) := hsd.1
  have hlt := schemeDim_subscheme_lt_of_isEffectiveCartier T.scheme
    hV.topologicalKrullDim_lt_top (T.boundary.get ⟨j, hj⟩) hcart
  exact hlt

structure DivisorRedStepCore (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) : Prop where
  exists_ideal_mul_preIdeal_pow : ∀ (T : MarkedTriple.{u}), T.Valid → T.OrderBounded →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      ∃ J : T.scheme.IdealSheafData,
        DivisorRedStep.preIdeal T j hj ^ T.mult * J = T.ideal
  isMarked_pushedTop : ∀ (T : MarkedTriple.{u}) (hV : T.Valid), T.OrderBounded →
    T.DBalanced hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      DivisorRedStep.preIdeal T j hj = ⊤ → (DivisorRedStep.lowerTop T j hj).Valid →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (DivisorRedStep.lowerTop T j hj).Seq)
        (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters),
        (DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealTop T)
            (DivisorRedStep.lowerBdryTop T) s hpr).IsMarked
          T.structMap T.ideal T.mult T.boundary
  isMarked_pushedPre : ∀ (T : MarkedTriple.{u}) (hV : T.Valid), T.OrderBounded →
    T.DBalanced hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      DivisorRedStep.preIdeal T j hj ≠ ⊤ →
      ∀ (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj)),
      (DivisorRedStep.lowerPre T j hj).Valid →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (DivisorRedStep.lowerPre T j hj).Seq)
        (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters),
        (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
            (DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealPre T j hj)
              (DivisorRedStep.lowerBdryPre T j hj) s hpr)).IsMarked
          T.structMap T.ideal T.mult T.boundary
  isBlowup_id_preIdeal : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj)
  valid_lowerTop : ∀ (T : MarkedTriple.{u}) (hV : T.Valid), T.OrderBounded →
    T.DBalanced hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      DivisorRedStep.preIdeal T j hj = ⊤ → (DivisorRedStep.lowerTop T j hj).Valid
  valid_lowerPre : ∀ (T : MarkedTriple.{u}) (hV : T.Valid), T.OrderBounded →
    T.DBalanced hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      DivisorRedStep.preIdeal T j hj ≠ ⊤ → (DivisorRedStep.lowerPre T j hj).Valid
  orderAt_ctrlIdeal_le_top : ∀ (T : MarkedTriple.{u}) (hV : T.Valid), T.OrderBounded →
    T.DBalanced hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      DivisorRedStep.preIdeal T j hj = ⊤ → (DivisorRedStep.lowerTop T j hj).Valid →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (DivisorRedStep.lowerTop T j hj).Seq)
        (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) (i : ℕ),
        i ≤ s.length →
        ∀ x : ↥((DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealTop T)
            (DivisorRedStep.lowerBdryTop T) s hpr).obj i),
          orderAt ((DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealTop T)
            (DivisorRedStep.lowerBdryTop T) s hpr).ctrlIdeal T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  orderAt_ctrlIdeal_le_pre : ∀ (T : MarkedTriple.{u}) (hV : T.Valid), T.OrderBounded →
    T.DBalanced hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      DivisorRedStep.preIdeal T j hj ≠ ⊤ →
      ∀ (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj)),
      (DivisorRedStep.lowerPre T j hj).Valid →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (DivisorRedStep.lowerPre T j hj).Seq)
        (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) (i : ℕ),
        i ≤ s.length + 1 →
        ∀ x : ↥((BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
            (DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealPre T j hj)
              (DivisorRedStep.lowerBdryPre T j hj) s hpr)).obj i),
          orderAt ((BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
            (DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealPre T j hj)
              (DivisorRedStep.lowerBdryPre T j hj) s hpr)).ctrlIdeal T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  coSupport_inter_ker_eq_empty_top : ∀ (T : MarkedTriple.{u}) (hV : T.Valid), T.OrderBounded →
    T.DBalanced hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      DivisorRedStep.preIdeal T j hj = ⊤ → (DivisorRedStep.lowerTop T j hj).Valid →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (DivisorRedStep.lowerTop T j hj).Seq)
        (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters),
        coSupport (s.ideal s.length) T.mult = (∅ : Set ↥(s.obj s.length)) →
        (coSupport ((DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealTop T)
              (DivisorRedStep.lowerBdryTop T) s hpr).ctrlIdeal T.ideal T.mult s.length) T.mult ∩
            ((Scheme.Hom.ker (DivisorRedStep.pushedEmb hres hno T j hj
                (DivisorRedStep.lowerIdealTop T) (DivisorRedStep.lowerBdryTop T) s hpr
                s.length)).support :
              Set ↥((DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealTop T)
                (DivisorRedStep.lowerBdryTop T) s hpr).obj s.length))) = ∅
  coSupport_inter_ker_eq_empty_pre : ∀ (T : MarkedTriple.{u}) (hV : T.Valid), T.OrderBounded →
    T.DBalanced hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      DivisorRedStep.preIdeal T j hj ≠ ⊤ →
      ∀ (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj)),
      (DivisorRedStep.lowerPre T j hj).Valid →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (DivisorRedStep.lowerPre T j hj).Seq)
        (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters),
        coSupport (s.ideal s.length) T.mult = (∅ : Set ↥(s.obj s.length)) →
        (coSupport ((BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
                (DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealPre T j hj)
                  (DivisorRedStep.lowerBdryPre T j hj) s hpr)).ctrlIdeal T.ideal T.mult
              (s.length + 1)) T.mult ∩
            ((Scheme.Hom.ker (DivisorRedStep.pushedEmb hres hno T j hj
                (DivisorRedStep.lowerIdealPre T j hj) (DivisorRedStep.lowerBdryPre T j hj) s hpr
                s.length)).support :
              Set ↥((DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealPre T j hj)
                (DivisorRedStep.lowerBdryPre T j hj) s hpr).obj s.length))) = ∅
  isPullbackSeq_ambientTower : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : BlowupData S) (d' : BlowupData S') (hc : d.ProperCenters)
        (hc' : d'.ProperCenters),
        IsPullbackSeq ψ d'.toSeq d.toSeq →
        IsPullbackSeq φ (ambientTower σ' d' hres hno hc').toSeq
          (ambientTower σ d hres hno hc).toSeq
  isStrictPullbackSeq_ambientTower : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : BlowupData S) (d' : BlowupData S') (hc : d.ProperCenters)
        (hc' : d'.ProperCenters),
        IsStrictPullbackSeq ψ d'.toSeq d.toSeq →
        IsStrictPullbackSeq φ (ambientTower σ' d' hres hno hc').toSeq
          (ambientTower σ d hres hno hc).toSeq
  comap_ctrlIdeal_top : ∀ (T : MarkedTriple.{u}) (hV : T.Valid), T.OrderBounded →
    T.DBalanced hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      DivisorRedStep.preIdeal T j hj = ⊤ → (DivisorRedStep.lowerTop T j hj).Valid →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (DivisorRedStep.lowerTop T j hj).Seq)
        (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) (i : ℕ),
        i ≤ s.length →
        ((DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealTop T)
              (DivisorRedStep.lowerBdryTop T) s hpr).ctrlIdeal T.ideal T.mult i).comap
            (DivisorRedStep.pushedEmb hres hno T j hj (DivisorRedStep.lowerIdealTop T)
              (DivisorRedStep.lowerBdryTop T) s hpr i) = s.ideal i
  comap_ctrlIdeal_pre : ∀ (T : MarkedTriple.{u}) (hV : T.Valid), T.OrderBounded →
    T.DBalanced hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      DivisorRedStep.preIdeal T j hj ≠ ⊤ →
      ∀ (hb : IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj)),
      (DivisorRedStep.lowerPre T j hj).Valid →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (DivisorRedStep.lowerPre T j hj).Seq)
        (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) (i : ℕ),
        i ≤ s.length →
        ((BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
              (DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealPre T j hj)
                (DivisorRedStep.lowerBdryPre T j hj) s hpr)).ctrlIdeal T.ideal T.mult
              (i + 1)).comap
            (DivisorRedStep.pushedEmb hres hno T j hj (DivisorRedStep.lowerIdealPre T j hj)
              (DivisorRedStep.lowerBdryPre T j hj) s hpr i) = s.ideal i
  preIdeal_baseChange : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L), (T.baseChange L f).Valid →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.baseChange L f).boundary.length),
      DivisorRedStep.preIdeal (T.baseChange L f) j hj' =
        (DivisorRedStep.preIdeal T j hj).comap
          (pullback.fst T.structMap (specMapField T.base L f))
  preIdeal_pullbackAlong : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structMap = q →
      (T.pullbackAlong Y q h).Valid →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.pullbackAlong Y q h).boundary.length),
      DivisorRedStep.preIdeal (T.pullbackAlong Y q h) j hj' =
        (DivisorRedStep.preIdeal T j hj).comap h
  preIdeal_eq_top_of_imageIdeal : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData), T.mult = 1 →
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).Valid →
      T.ideal = imageIdeal (T.boundary.get ⟨j, hj⟩).subschemeι J →
      DivisorRedStep.preIdeal T j hj = ⊤
  smooth_preIdeal : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      AlgebraicGeometry.Smooth
        ((DivisorRedStep.preIdeal T j hj).subschemeι ≫ T.structMap)
  divisorReduction_lemma14 : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      CoordinatesDef1 T.structMap (DivisorRedStep.preIdeal T j hj) T.boundary
  support_preIdeal_subset : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      (((DivisorRedStep.preIdeal T j hj).support : Set ↥T.scheme)) ⊆
        coSupport T.ideal T.mult

theorem DivisorRedStepCore.toFacts {hres : BlowupRestrictsToClosedSubscheme.{u}}
    {hno : BlowupOfNoetherianIsNoetherian.{u}} (h : DivisorRedStepCore hres hno) :
    DivisorRedStepFacts hres hno where
  exists_ideal_mul_preIdeal_pow := h.exists_ideal_mul_preIdeal_pow
  isMarked_pushedTop := h.isMarked_pushedTop
  isMarked_pushedPre := h.isMarked_pushedPre
  isBlowup_id_preIdeal := h.isBlowup_id_preIdeal
  lowerTriple_dim_lt := fun T hV hne j hj I₀ E₀ => lowerTriple_dim_lt T hV hne j hj I₀ E₀
  valid_lowerTop := h.valid_lowerTop
  valid_lowerPre := h.valid_lowerPre
  orderAt_ctrlIdeal_le_top := h.orderAt_ctrlIdeal_le_top
  orderAt_ctrlIdeal_le_pre := h.orderAt_ctrlIdeal_le_pre
  coSupport_inter_ker_eq_empty_top := h.coSupport_inter_ker_eq_empty_top
  coSupport_inter_ker_eq_empty_pre := h.coSupport_inter_ker_eq_empty_pre
  properCenters := fun T hV hm s => properCenters_of_valid T hV hm s
  isPullbackSeq_ambientTower := h.isPullbackSeq_ambientTower
  isStrictPullbackSeq_ambientTower := h.isStrictPullbackSeq_ambientTower
  comap_ctrlIdeal_top := h.comap_ctrlIdeal_top
  comap_ctrlIdeal_pre := h.comap_ctrlIdeal_pre
  preIdeal_baseChange := h.preIdeal_baseChange
  preIdeal_pullbackAlong := h.preIdeal_pullbackAlong
  preIdeal_eq_top_of_imageIdeal := h.preIdeal_eq_top_of_imageIdeal
  isOpen_preLocus := fun T hV j hj => isOpen_preLocus T hV j hj
  smooth_preIdeal := h.smooth_preIdeal
  divisorReduction_lemma14 := h.divisorReduction_lemma14
  support_preIdeal_subset := h.support_preIdeal_subset

end Hironaka

end
