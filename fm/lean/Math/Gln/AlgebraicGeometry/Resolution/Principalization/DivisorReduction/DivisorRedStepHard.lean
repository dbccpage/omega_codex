import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedCenterFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepEasy
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepRules
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedUntwisted
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.AmbientTower
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

structure DivisorRedStepHard (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) : Prop where
  isMarked_pushedTop :
    ∀ (T : MarkedTriple.{u}) (hV : T.Valid), T.OrderBounded →
      T.DBalanced hV.locallyOfFiniteType →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          DivisorRedStep.preIdeal T j hj = ⊤ →
            (DivisorRedStep.lowerTop T j hj).Valid →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (DivisorRedStep.lowerTop T j hj).Seq)
                (hpr : (MarkedBlowupData.ofMarkedSeq s).ProperCenters),
                (DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealTop T)
                      (DivisorRedStep.lowerBdryTop T) s hpr).IsMarked
                  T.structMap T.ideal T.mult T.boundary
  isMarked_pushedPre :
    ∀ (T : MarkedTriple.{u}) (hV : T.Valid), T.OrderBounded →
      T.DBalanced hV.locallyOfFiniteType →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          DivisorRedStep.preIdeal T j hj ≠ ⊤ →
            ∀ (hb : IsBlowup (CategoryTheory.CategoryStruct.id T.scheme)
                (DivisorRedStep.preIdeal T j hj)),
              (DivisorRedStep.lowerPre T j hj).Valid →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (DivisorRedStep.lowerPre T j hj).Seq)
                  (hpr : (MarkedBlowupData.ofMarkedSeq s).ProperCenters),
                  (BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
                        (DivisorRedStep.pushed hres hno T j hj
                          (DivisorRedStep.lowerIdealPre T j hj)
                          (DivisorRedStep.lowerBdryPre T j hj) s hpr)).IsMarked
                    T.structMap T.ideal T.mult T.boundary
  valid_lowerPre :
    ∀ (T : MarkedTriple.{u}) (hV : T.Valid), T.OrderBounded →
      T.DBalanced hV.locallyOfFiniteType →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          DivisorRedStep.preIdeal T j hj ≠ ⊤ → (DivisorRedStep.lowerPre T j hj).Valid
  orderAt_ctrlIdeal_le_top :
    ∀ (T : MarkedTriple.{u}) (hV : T.Valid), T.OrderBounded →
      T.DBalanced hV.locallyOfFiniteType →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          DivisorRedStep.preIdeal T j hj = ⊤ →
            (DivisorRedStep.lowerTop T j hj).Valid →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (DivisorRedStep.lowerTop T j hj).Seq)
                (hpr : (MarkedBlowupData.ofMarkedSeq s).ProperCenters),
                ∀ i ≤ s.length,
                  ∀ (x : ↥((DivisorRedStep.pushed hres hno T j hj
                            (DivisorRedStep.lowerIdealTop T)
                            (DivisorRedStep.lowerBdryTop T) s hpr).obj i)),
                    orderAt ((DivisorRedStep.pushed hres hno T j hj
                          (DivisorRedStep.lowerIdealTop T)
                          (DivisorRedStep.lowerBdryTop T) s hpr).ctrlIdeal
                        T.ideal T.mult i) x ≤ (T.mult : ℕ∞)
  orderAt_ctrlIdeal_le_pre :
    ∀ (T : MarkedTriple.{u}) (hV : T.Valid), T.OrderBounded →
      T.DBalanced hV.locallyOfFiniteType →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          DivisorRedStep.preIdeal T j hj ≠ ⊤ →
            ∀ (hb : IsBlowup (CategoryTheory.CategoryStruct.id T.scheme)
                (DivisorRedStep.preIdeal T j hj)),
              (DivisorRedStep.lowerPre T j hj).Valid →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (DivisorRedStep.lowerPre T j hj).Seq)
                  (hpr : (MarkedBlowupData.ofMarkedSeq s).ProperCenters),
                  ∀ i ≤ s.length + 1,
                    ∀ (x : ↥((BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
                              (DivisorRedStep.pushed hres hno T j hj
                                (DivisorRedStep.lowerIdealPre T j hj)
                                (DivisorRedStep.lowerBdryPre T j hj) s hpr)).obj i)),
                      orderAt ((BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
                            (DivisorRedStep.pushed hres hno T j hj
                              (DivisorRedStep.lowerIdealPre T j hj)
                              (DivisorRedStep.lowerBdryPre T j hj) s hpr)).ctrlIdeal
                          T.ideal T.mult i) x ≤ (T.mult : ℕ∞)
  coSupport_inter_ker_eq_empty_top :
    ∀ (T : MarkedTriple.{u}) (hV : T.Valid), T.OrderBounded →
      T.DBalanced hV.locallyOfFiniteType →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          DivisorRedStep.preIdeal T j hj = ⊤ →
            (DivisorRedStep.lowerTop T j hj).Valid →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (DivisorRedStep.lowerTop T j hj).Seq)
                (hpr : (MarkedBlowupData.ofMarkedSeq s).ProperCenters),
                coSupport (s.ideal s.length) T.mult = ∅ →
                  coSupport ((DivisorRedStep.pushed hres hno T j hj
                          (DivisorRedStep.lowerIdealTop T)
                          (DivisorRedStep.lowerBdryTop T) s hpr).ctrlIdeal
                        T.ideal T.mult s.length) T.mult ∩
                      ↑(AlgebraicGeometry.Scheme.Hom.ker
                          (DivisorRedStep.pushedEmb hres hno T j hj
                            (DivisorRedStep.lowerIdealTop T)
                            (DivisorRedStep.lowerBdryTop T) s hpr s.length)).support = ∅
  coSupport_inter_ker_eq_empty_pre :
    ∀ (T : MarkedTriple.{u}) (hV : T.Valid), T.OrderBounded →
      T.DBalanced hV.locallyOfFiniteType →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          DivisorRedStep.preIdeal T j hj ≠ ⊤ →
            ∀ (hb : IsBlowup (CategoryTheory.CategoryStruct.id T.scheme)
                (DivisorRedStep.preIdeal T j hj)),
              (DivisorRedStep.lowerPre T j hj).Valid →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (DivisorRedStep.lowerPre T j hj).Seq)
                  (hpr : (MarkedBlowupData.ofMarkedSeq s).ProperCenters),
                  coSupport (s.ideal s.length) T.mult = ∅ →
                    coSupport ((BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
                            (DivisorRedStep.pushed hres hno T j hj
                              (DivisorRedStep.lowerIdealPre T j hj)
                              (DivisorRedStep.lowerBdryPre T j hj) s hpr)).ctrlIdeal
                          T.ideal T.mult (s.length + 1)) T.mult ∩
                        (((AlgebraicGeometry.Scheme.Hom.ker
                            (DivisorRedStep.pushedEmb hres hno T j hj
                              (DivisorRedStep.lowerIdealPre T j hj)
                              (DivisorRedStep.lowerBdryPre T j hj) s hpr s.length)).support :
                          Set ↥((DivisorRedStep.pushed hres hno T j hj
                              (DivisorRedStep.lowerIdealPre T j hj)
                              (DivisorRedStep.lowerBdryPre T j hj) s hpr).obj s.length))) = ∅
  isPullbackSeq_ambientTower :
    ∀ (X Y S S' : AlgebraicGeometry.Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X) (ψ : S' ⟶ S)
      [AlgebraicGeometry.IsClosedImmersion σ] [AlgebraicGeometry.IsClosedImmersion σ']
      [AlgebraicGeometry.Flat φ] [AlgebraicGeometry.IsNoetherian X]
      [AlgebraicGeometry.IsNoetherian Y],
      CategoryTheory.IsPullback σ' ψ φ σ →
        ∀ (d : BlowupData S) (d' : BlowupData S') (hc : d.ProperCenters) (hc' : d'.ProperCenters),
          IsPullbackSeq ψ d'.toSeq d.toSeq →
            IsPullbackSeq φ (ambientTower σ' d' hres hno hc').toSeq
              (ambientTower σ d hres hno hc).toSeq
  isStrictPullbackSeq_ambientTower :
    ∀ (X Y S S' : AlgebraicGeometry.Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X) (ψ : S' ⟶ S)
      [AlgebraicGeometry.IsClosedImmersion σ] [AlgebraicGeometry.IsClosedImmersion σ']
      [AlgebraicGeometry.Flat φ] [AlgebraicGeometry.IsNoetherian X]
      [AlgebraicGeometry.IsNoetherian Y],
      CategoryTheory.IsPullback σ' ψ φ σ →
        ∀ (d : BlowupData S) (d' : BlowupData S') (hc : d.ProperCenters) (hc' : d'.ProperCenters),
          IsStrictPullbackSeq ψ d'.toSeq d.toSeq →
            IsStrictPullbackSeq φ (ambientTower σ' d' hres hno hc').toSeq
              (ambientTower σ d hres hno hc).toSeq
  comap_ctrlIdeal_top :
    ∀ (T : MarkedTriple.{u}) (hV : T.Valid), T.OrderBounded →
      T.DBalanced hV.locallyOfFiniteType →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          DivisorRedStep.preIdeal T j hj = ⊤ →
            (DivisorRedStep.lowerTop T j hj).Valid →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (DivisorRedStep.lowerTop T j hj).Seq)
                (hpr : (MarkedBlowupData.ofMarkedSeq s).ProperCenters),
                ∀ i ≤ s.length,
                  ((DivisorRedStep.pushed hres hno T j hj (DivisorRedStep.lowerIdealTop T)
                            (DivisorRedStep.lowerBdryTop T) s hpr).ctrlIdeal
                        T.ideal T.mult i).comap
                      (DivisorRedStep.pushedEmb hres hno T j hj (DivisorRedStep.lowerIdealTop T)
                        (DivisorRedStep.lowerBdryTop T) s hpr i) = s.ideal i
  comap_ctrlIdeal_pre :
    ∀ (T : MarkedTriple.{u}) (hV : T.Valid), T.OrderBounded →
      T.DBalanced hV.locallyOfFiniteType →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          DivisorRedStep.preIdeal T j hj ≠ ⊤ →
            ∀ (hb : IsBlowup (CategoryTheory.CategoryStruct.id T.scheme)
                (DivisorRedStep.preIdeal T j hj)),
              (DivisorRedStep.lowerPre T j hj).Valid →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (DivisorRedStep.lowerPre T j hj).Seq)
                  (hpr : (MarkedBlowupData.ofMarkedSeq s).ProperCenters),
                  ∀ i ≤ s.length,
                    ((BlowupData.prepend (DivisorRedStep.preIdeal T j hj) hb
                              (DivisorRedStep.pushed hres hno T j hj
                                (DivisorRedStep.lowerIdealPre T j hj)
                                (DivisorRedStep.lowerBdryPre T j hj) s hpr)).ctrlIdeal
                          T.ideal T.mult (i + 1)).comap
                        (DivisorRedStep.pushedEmb hres hno T j hj
                          (DivisorRedStep.lowerIdealPre T j hj)
                          (DivisorRedStep.lowerBdryPre T j hj) s hpr i) = s.ideal i
  preIdeal_baseChange :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
        (T.baseChange L f).Valid →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (hj' : j < (T.baseChange L f).boundary.length),
            DivisorRedStep.preIdeal (T.baseChange L f) j hj' =
              (DivisorRedStep.preIdeal T j hj).comap
                (CategoryTheory.Limits.pullback.fst T.structMap (specMapField T.base L f))
  preIdeal_pullbackAlong :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (Y : AlgebraicGeometry.Scheme.{u})
        (q : Y ⟶ AlgebraicGeometry.Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h],
        CategoryTheory.CategoryStruct.comp h T.structMap = q →
          (T.pullbackAlong Y q h).Valid →
            ∀ (j : ℕ) (hj : j < T.boundary.length)
              (hj' : j < (T.pullbackAlong Y q h).boundary.length),
              DivisorRedStep.preIdeal (T.pullbackAlong Y q h) j hj' =
                (DivisorRedStep.preIdeal T j hj).comap h
  preIdeal_eq_top_of_imageIdeal :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (j : ℕ) (hj : j < T.boundary.length)
        (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData),
        T.mult = 1 →
          (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
                (CategoryTheory.CategoryStruct.comp (T.boundary.get ⟨j, hj⟩).subschemeι
                  T.structMap) J
                (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
                  (T.boundary.eraseIdx j))).Valid →
            T.ideal = imageIdeal (T.boundary.get ⟨j, hj⟩).subschemeι J →
              DivisorRedStep.preIdeal T j hj = ⊤

theorem DivisorRedStepHard.toCore {hres : BlowupRestrictsToClosedSubscheme.{u}}
    {hno : BlowupOfNoetherianIsNoetherian.{u}} (h : DivisorRedStepHard hres hno) :
    DivisorRedStepCore hres hno :=
  { exists_ideal_mul_preIdeal_pow := fun T hV _ j hj =>
      exists_mul_pow_preIdeal_eq_ideal T hV j hj
    isMarked_pushedTop := h.isMarked_pushedTop
    isMarked_pushedPre := h.isMarked_pushedPre
    isBlowup_id_preIdeal := fun T hV j hj => isBlowup_id_preIdeal T hV j hj
    valid_lowerTop := fun T hV hOB hDB j hj hZ =>
      DivisorRedStep.valid_lowerTop_of_untwisted T hV hOB hDB j hj hZ
    valid_lowerPre := h.valid_lowerPre
    orderAt_ctrlIdeal_le_top := h.orderAt_ctrlIdeal_le_top
    orderAt_ctrlIdeal_le_pre := h.orderAt_ctrlIdeal_le_pre
    coSupport_inter_ker_eq_empty_top := h.coSupport_inter_ker_eq_empty_top
    coSupport_inter_ker_eq_empty_pre := h.coSupport_inter_ker_eq_empty_pre
    isPullbackSeq_ambientTower := h.isPullbackSeq_ambientTower
    isStrictPullbackSeq_ambientTower := h.isStrictPullbackSeq_ambientTower
    comap_ctrlIdeal_top := h.comap_ctrlIdeal_top
    comap_ctrlIdeal_pre := h.comap_ctrlIdeal_pre
    preIdeal_baseChange := h.preIdeal_baseChange
    preIdeal_pullbackAlong := h.preIdeal_pullbackAlong
    preIdeal_eq_top_of_imageIdeal := h.preIdeal_eq_top_of_imageIdeal
    smooth_preIdeal := fun T hV j hj => smooth_subschemeι_preIdeal_comp T hV j hj
    divisorReduction_lemma14 := fun T hV j hj => divisorReduction_lemma14 T hV j hj
    support_preIdeal_subset := fun T hV j hj => support_preIdeal_subset_coSupport T hV j hj }

end Hironaka

end
