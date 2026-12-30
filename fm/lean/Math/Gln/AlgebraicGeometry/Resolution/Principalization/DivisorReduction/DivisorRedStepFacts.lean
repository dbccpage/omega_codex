import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepRules
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.AmbientTower
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqBookkeeping
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace DivisorRedStep

noncomputable abbrev lowerTop (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    MarkedTriple.{u} :=
  lowerTriple T j hj (lowerIdealTop T) (lowerBdryTop T)

noncomputable abbrev lowerPre (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    MarkedTriple.{u} :=
  lowerTriple T j hj (lowerIdealPre T j hj) (lowerBdryPre T j hj)

theorem isNoetherian_scheme_of_valid (T : MarkedTriple.{u}) (hV : T.Valid) :
    AlgebraicGeometry.IsNoetherian T.scheme :=
  hV.isNoetherian

noncomputable def pushed (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) :
    BlowupData T.scheme :=
  ambientTower (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr

noncomputable def pushedEmb (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) (n : ℕ) :
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData.obj n ⟶
      (pushed hres hno T j hj I₀ E₀ s hpr).obj n :=
  ambientEmb (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr n

theorem pushed_center_eq_imageIdeal_pushedEmb (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) (n : ℕ) :
    (pushed hres hno T j hj I₀ E₀ s hpr).center n =
      imageIdeal (pushedEmb hres hno T j hj I₀ E₀ s hpr n) (s.center n) := by
  exact ambientTower_center (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr n

theorem isClosedImmersion_pushedEmb_of_properCenters
    (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) (n : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (pushedEmb hres hno T j hj I₀ E₀ s hpr n) := by
  exact isClosedImmersion_ambientEmb (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr n

theorem pushed_length (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) :
    (pushed hres hno T j hj I₀ E₀ s hpr).length = s.length := by
  exact ambientTower_length (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr

end DivisorRedStep

structure DivisorRedStepFacts (hres : BlowupRestrictsToClosedSubscheme.{u})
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
  lowerTriple_dim_lt : ∀ (T : MarkedTriple.{u}), T.Valid →
    (coSupport T.ideal T.mult).Nonempty →
    ∀ (j : ℕ) (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
      (E₀ : List T.scheme.IdealSheafData),
      (DivisorRedStep.lowerTriple T j hj I₀ E₀).dim < T.dim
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
  properCenters : ∀ (T : MarkedTriple.{u}), T.Valid → 1 ≤ T.mult → ∀ s : T.Seq,
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters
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
  isOpen_preLocus : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
        connectedComponent x ⊆
          ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' coSupport T.ideal T.mult}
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

end Hironaka
