import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupSmoothness
import Gln.AlgebraicGeometry.Resolution.Charts.SNCBlowup
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdealSheaf
import Gln.AlgebraicGeometry.Resolution.Derivations.LogDerivativeIdealSheaf
import Gln.AlgebraicGeometry.Resolution.ForMathlib.SchemeLemmas
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.BoundaryRestrict
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedRestrict
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpBasics
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpLogDerivEstimate
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpPackage
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.AmbientTower
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ComponentsAlongSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeqLevels
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqLevels
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace DivisorRedStep

theorem pushedStructMap_succ (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters) (t : ℕ) :
    pushedStructMap hres hno T j hj I₀ E₀ s hpr (t + 1) =
      (pushed hres hno T j hj I₀ E₀ s hpr).map t ≫
        pushedStructMap hres hno T j hj I₀ E₀ s hpr t := by
  show (pushed hres hno T j hj I₀ E₀ s hpr).proj (t + 1) ≫ T.structMap =
      (pushed hres hno T j hj I₀ E₀ s hpr).map t ≫
        ((pushed hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structMap)
  rw [BlowupData.proj_succ, Category.assoc]

theorem ker_pushedEmb_succ (hres : BlowupRestrictsToClosedSubscheme.{u})
    (hno : BlowupOfNoetherianIsNoetherian.{u}) (T : MarkedTriple.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (lowerTriple T j hj I₀ E₀).Seq)
    (hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters)
    (t : ℕ) (ht : t < s.length) :
    Scheme.Hom.ker (pushedEmb hres hno T j hj I₀ E₀ s hpr (t + 1)) =
      strictTransform ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
        ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (pushedEmb hres hno T j hj I₀ E₀ s hpr t)) :=
  ker_ambientEmb_succ (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupData.ofMarkedSeq s).toBlowupData hres hno hpr t ht

namespace GoingUpPkg

private theorem getElem_map_append_of_lt_length.{v, w} {α : Type v} {β : Type w} (f : α → β)
    (M : List β) (L : List α) (i : ℕ) (hi : i < L.length)
    (h : i < (L.map f ++ M).length) :
    (L.map f ++ M)[i]'h = f (L[i]'hi) := by
  rw [List.getElem_append_left (by simpa using hi), List.getElem_map]

theorem succ {hres : BlowupRestrictsToClosedSubscheme.{u}}
    {hno : BlowupOfNoetherianIsNoetherian.{u}} {T : MarkedTriple.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (lowerTriple T j hj I₀ E₀).Seq}
    {hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters} {t : ℕ}
    (hpkg : GoingUpPkg hres hno T j hj I₀ E₀ s hpr t)
    (hbal : IsDBalanced T.base T.structMap I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (lowerTriple T j hj I₀ E₀).Valid) (hlift : DivisorReductionDef2.{u})
    (ht : t < s.length) :
    GoingUpPkg hres hno T j hj I₀ E₀ s hpr (t + 1) := by
  have hlen : (pushed hres hno T j hj I₀ E₀ s hpr).length = s.length :=
    pushed_length hres hno T j hj I₀ E₀ s hpr
  have hblow : IsBlowup ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).center t) :=
    (pushed hres hno T j hj I₀ E₀ s hpr).isBlowup t (by rw [hlen]; exact ht)
  have hNt1 : AlgebraicGeometry.IsNoetherian
      ((pushed hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
    isNoetherian_pushed_obj hres hno T j hj I₀ E₀ s hpr (t + 1) (by omega)
  have hNSt1 : TopologicalSpace.NoetherianSpace
      ↥((pushed hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) := inferInstance
  have hLNt1 : AlgebraicGeometry.IsLocallyNoetherian
      ((pushed hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) := inferInstance
  have hNs1 : AlgebraicGeometry.IsNoetherian
      ((MarkedBlowupData.ofMarkedSeq s).toBlowupData.obj (t + 1)) :=
    MarkedBlowupSeq.isNoetherian_obj effectiveCartierNoComponent hV s (t + 1) (by omega)
  have hLNs1 : AlgebraicGeometry.IsLocallyNoetherian
      ((MarkedBlowupData.ofMarkedSeq s).toBlowupData.obj (t + 1)) := inferInstance
  have hsm : AlgebraicGeometry.Smooth (pushedStructMap hres hno T j hj I₀ E₀ s hpr t) :=
    hpkg.smooth_structMap
  have hsncZ : CoordinatesDef1 (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t) :=
    hpkg.divisorReduction_lemma8 hlift ht
  have hsncCons : CoordinatesDef1 (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (pushedEmb hres hno T j hj I₀ E₀ s hpr t) ::
        ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).eraseIdx j) :=
    hpkg.divisorReduction_lemma9 hlift ht
  have hkerle : Scheme.Hom.ker (pushedEmb hres hno T j hj I₀ E₀ s hpr t) ≤
      (pushed hres hno T j hj I₀ E₀ s hpr).center t :=
    ker_pushedEmb_le_center hres hno T j hj I₀ E₀ s hpr t
  have hkersucc : Scheme.Hom.ker (pushedEmb hres hno T j hj I₀ E₀ s hpr (t + 1)) =
      strictTransform ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
        ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (pushedEmb hres hno T j hj I₀ E₀ s hpr t)) :=
    ker_pushedEmb_succ hres hno T j hj I₀ E₀ s hpr t ht
  have hps : pushedStructMap hres hno T j hj I₀ E₀ s hpr (t + 1) =
      (pushed hres hno T j hj I₀ E₀ s hpr).map t ≫
        pushedStructMap hres hno T j hj I₀ E₀ s hpr t :=
    pushedStructMap_succ hres hno T j hj I₀ E₀ s hpr t
  have hsmc : AlgebraicGeometry.Smooth
      ((pushed hres hno T j hj I₀ E₀ s hpr).map t ≫
        pushedStructMap hres hno T j hj I₀ E₀ s hpr t) :=
    smooth_comp_of_isBlowup hsncZ hblow
  have hsmsucc : AlgebraicGeometry.Smooth
      (pushedStructMap hres hno T j hj I₀ E₀ s hpr (t + 1)) := by
    rw [hps]; exact hsmc
  have hsncSucc : CoordinatesDef2 (pushedStructMap hres hno T j hj I₀ E₀ s hpr (t + 1))
      ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ (t + 1)) := by
    rw [hps, BlowupData.bdry_succ]
    exact charts_lemma8
      (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t) hblow hpkg.divisorReductionField1 hsncZ
  have hidxt : j < ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).length := hpkg.idx_lt
  have hidx : j < ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ (t + 1)).length := by
    have h1 : ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).length = E₀.length + t :=
      BlowupData.bdry_length _ _ _
    have h2 : ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ (t + 1)).length
        = E₀.length + (t + 1) := BlowupData.bdry_length _ _ _
    omega
  have hmaplen : j < (((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).map
      (strictTransform ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
        ((pushed hres hno T j hj I₀ E₀ s hpr).center t))).length := by
    rw [List.length_map]; exact hidxt
  have hj2 : j < ((((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).map
        (strictTransform ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
          ((pushed hres hno T j hj I₀ E₀ s hpr).center t))) ++
      [exceptionalIdeal ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
        ((pushed hres hno T j hj I₀ E₀ s hpr).center t)]).length := by
    rw [List.length_append]
    omega
  have hget : ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ (t + 1))[j]'hidx =
      Scheme.Hom.ker (pushedEmb hres hno T j hj I₀ E₀ s hpr (t + 1)) := by
    rw [hkersucc, ← hpkg.bdry_getElem]
    refine (List.getElem_of_eq
      (BlowupData.bdry_succ (pushed hres hno T j hj I₀ E₀ s hpr) E₀ t) hidx).trans ?_
    exact getElem_map_append_of_lt_length
      (strictTransform ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
        ((pushed hres hno T j hj I₀ E₀ s hpr).center t))
      [exceptionalIdeal ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
        ((pushed hres hno T j hj I₀ E₀ s hpr).center t)]
      ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t) j hidxt hj2
  have descentField1 : ((pushed hres hno T j hj I₀ E₀ s hpr).center t).comap
      (pushedEmb hres hno T j hj I₀ E₀ s hpr t) = s.center t := by
    rw [pushed_center_eq_imageIdeal_pushedEmb hres hno T j hj I₀ E₀ s hpr t]
    exact comap_pushforward_of_isClosedImmersion
      (pushedEmb hres hno T j hj I₀ E₀ s hpr t) (s.center t)
  have hA : ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ (t + 1)).eraseIdx j =
      List.map (strictTransform ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
          ((pushed hres hno T j hj I₀ E₀ s hpr).center t))
        (((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).eraseIdx j) ++
        [exceptionalIdeal ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
          ((pushed hres hno T j hj I₀ E₀ s hpr).center t)] := by
    rw [BlowupData.bdry_succ, List.eraseIdx_append_of_lt_length hmaplen, List.eraseIdx_map]
  have hB := comap_bdry_of_closedImmersionSquare
    (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
    ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
    ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
    (pushedEmb hres hno T j hj I₀ E₀ s hpr t)
    (pushedEmb hres hno T j hj I₀ E₀ s hpr (t + 1))
    (s.blowupMap t)
    (pushedEmb_comp_map hres hno T j hj I₀ E₀ s hpr t) hkersucc
    (((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).eraseIdx j) hsncCons hkerle hblow
  have hbdrysucc : List.map
      (fun D => D.comap (pushedEmb hres hno T j hj I₀ E₀ s hpr (t + 1)))
      (((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ (t + 1)).eraseIdx j) =
      s.boundary (t + 1) := by
    rw [hA, hB, hpkg.comap_eraseIdx, descentField1]
    exact (s.boundary_succ t ht).symm
  have hKle : ∀ l, l ≤ T.mult →
      pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t ≤
        (pushed hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) :=
    fun l hl => hpkg.pushedDerivIdeal_le_center_pow hbal hm hV hlift ht l hl
  have hK' : ∀ l, l ≤ T.mult →
      exceptionalIdeal ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
          ((pushed hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) *
          pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l (t + 1) =
        (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t).comap
          ((pushed hres hno T j hj I₀ E₀ s hpr).map t) := fun l hl =>
    BlowupData.pow_mul_ctrlIdeal_succ (pushed hres hno T j hj I₀ E₀ s hpr)
      (derivIdealSheafIter T.base T.structMap l I₀) (T.mult - l) t
      (hpkg.exists_pow_mul_eq_comap_pushedDerivIdeal hbal hm hV hlift ht l hl)
  refine ⟨?_, hidx, ?_, hbdrysucc, hsncSucc, hget, hsmsucc⟩
  · intro l hl i hi
    by_cases hit : i < t
    · exact hpkg.divDeriv l hl i hit
    · have hie : i = t := by omega
      rw [hie]
      exact hpkg.exists_pow_mul_eq_comap_pushedDerivIdeal hbal hm hV hlift ht l hl
  · intro instSm instFt n hn
    have hsmS : AlgebraicGeometry.Smooth
        (pushedStructMap hres hno T j hj I₀ E₀ s hpr (t + 1)) := instSm
    have hftS : AlgebraicGeometry.LocallyOfFiniteType
        (pushedStructMap hres hno T j hj I₀ E₀ s hpr (t + 1)) := instFt
    have hest : ∀ m, m < T.mult →
        derivIdealSheafIter T.base (pushedStructMap hres hno T j hj I₀ E₀ s hpr t) m
            (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr 0 t) ≤
          ⨆ l ≤ m, logDerivIdealSheafIter T.base
            (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
            (Scheme.Hom.ker (pushedEmb hres hno T j hj I₀ E₀ s hpr t)) (m - l)
            (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t) := by
      intro m hm'
      rw [pushedDerivIdeal_zero_eq_ctrlIdeal]
      exact hpkg.deriv_le m hm'
    have key := derivIdealSheafIter_le_biSup_logDerivIdealSheafIter_of_controlledTransform
      T.base (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (pushedEmb hres hno T j hj I₀ E₀ s hpr t))
      (((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).eraseIdx j)
      hsncCons hkerle hblow T.mult
      (fun l => pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t) hKle hest
      (fun l => pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l (t + 1)) hK' n hn
    have h0 : derivIdealSheafIter T.base
          (pushedStructMap hres hno T j hj I₀ E₀ s hpr (t + 1)) n
          ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult (t + 1)) =
        derivIdealSheafIter T.base
          ((pushed hres hno T j hj I₀ E₀ s hpr).map t ≫
            pushedStructMap hres hno T j hj I₀ E₀ s hpr t) n
          (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr 0 (t + 1)) := by
      rw [pushedDerivIdeal_zero_eq_ctrlIdeal]
      exact derivIdealSheafIter_congr_structMap
        (pushedStructMap hres hno T j hj I₀ E₀ s hpr (t + 1))
        ((pushed hres hno T j hj I₀ E₀ s hpr).map t ≫
          pushedStructMap hres hno T j hj I₀ E₀ s hpr t) hps n _
    have h1 : (⨆ l ≤ n, logDerivIdealSheafIter T.base
          ((pushed hres hno T j hj I₀ E₀ s hpr).map t ≫
            pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
          (strictTransform ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
            ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
            (Scheme.Hom.ker (pushedEmb hres hno T j hj I₀ E₀ s hpr t))) (n - l)
          (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l (t + 1))) =
        ⨆ l ≤ n, logDerivIdealSheafIter T.base
          (pushedStructMap hres hno T j hj I₀ E₀ s hpr (t + 1))
          (Scheme.Hom.ker (pushedEmb hres hno T j hj I₀ E₀ s hpr (t + 1))) (n - l)
          (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l (t + 1)) := by
      rw [hkersucc]
      exact iSup_congr fun l => iSup_congr fun _ =>
        logDerivIdealSheafIter_congr_structMap
          ((pushed hres hno T j hj I₀ E₀ s hpr).map t ≫
            pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
          (pushedStructMap hres hno T j hj I₀ E₀ s hpr (t + 1)) hps.symm _ _ _
    exact le_trans (le_of_eq h0) (le_trans key (le_of_eq h1))

end GoingUpPkg

end DivisorRedStep

end Hironaka

end
