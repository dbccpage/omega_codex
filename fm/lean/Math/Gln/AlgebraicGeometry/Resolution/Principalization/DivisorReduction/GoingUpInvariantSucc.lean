import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Saturation
import Gln.AlgebraicGeometry.Resolution.Blowup.StrictTransform
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupSmoothness
import Gln.AlgebraicGeometry.Resolution.Charts.SNCBlowup
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdealSheaf
import Gln.AlgebraicGeometry.Resolution.Derivations.LogDerivativeIdealSheaf
import Gln.AlgebraicGeometry.Resolution.ForMathlib.SchemeLemmas
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.BoundaryRestrict
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpBasics
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpInvariant
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpLogDerivEstimate
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpPackage
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpPropagate
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.GoingUpRestrictedPieces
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

namespace GoingUpInv

private theorem getElem_of_eq_map_append {α β : Type*} (f : α → β) (L : List α) (Lx : List β)
    (L' : List β) (hL : L' = L.map f ++ Lx) (i : ℕ) (hi : i < L.length) (hi' : i < L'.length) :
    L'[i]'hi' = f (L[i]'hi) := by
  subst hL
  have h1 : i < (L.map f).length := by simpa using hi
  rw [List.getElem_append_left h1, List.getElem_map]

theorem succ {hres : BlowupRestrictsToClosedSubscheme.{u}}
    {hno : BlowupOfNoetherianIsNoetherian.{u}} {T : MarkedTriple.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (lowerTriple T j hj I₀ E₀).Seq}
    {hpr : (MarkedBlowupData.ofMarkedSeq s).toBlowupData.ProperCenters}
    {U₀ : (s.toBlowupSeq.obj 0).Opens} {t : ℕ}
    (hinv : GoingUpInv hres hno T j hj I₀ E₀ s hpr U₀ t)
    (hbal : IsDBalanced T.base T.structMap I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (lowerTriple T j hj I₀ E₀).Valid) (hlift : DivisorReductionDef2.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSeq.obj 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSeq.obj 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSeq.obj 0)))
    (ht : t < s.length) :
    GoingUpInv hres hno T j hj I₀ E₀ s hpr U₀ (t + 1) := by
  have hsmT : AlgebraicGeometry.Smooth (pushedStructMap hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.smooth_structMap
  have hNt : AlgebraicGeometry.IsNoetherian ((pushed hres hno T j hj I₀ E₀ s hpr).obj t) :=
    isNoetherian_pushed_obj hres hno T j hj I₀ E₀ s hpr t (by omega)
  have hNt1 : AlgebraicGeometry.IsNoetherian ((pushed hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
    isNoetherian_pushed_obj hres hno T j hj I₀ E₀ s hpr (t + 1) (by omega)
  have hNs1 : AlgebraicGeometry.IsNoetherian (s.toBlowupSeq.obj (t + 1)) :=
    MarkedBlowupSeq.isNoetherian_obj effectiveCartierNoComponent hV s (t + 1) (by omega)
  have hNs : AlgebraicGeometry.IsNoetherian (s.toBlowupSeq.obj t) :=
    MarkedBlowupSeq.isNoetherian_obj effectiveCartierNoComponent hV s t (by omega)
  have hci : AlgebraicGeometry.IsClosedImmersion
      (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t) :=
    isClosedImmersion_restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ hU t
  have hci1 : AlgebraicGeometry.IsClosedImmersion
      (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ (t + 1)) :=
    isClosedImmersion_restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ hU (t + 1)
  have htd : t < (pushed hres hno T j hj I₀ E₀ s hpr).length := by
    rw [pushed_length]; exact ht
  have hπ := (pushed hres hno T j hj I₀ E₀ s hpr).isBlowup t htd
  have hHZ := ker_restrictedEmb_le_center hres hno T j hj I₀ E₀ s hpr U₀ hU hm hsupp t ht
  have hsncC := hinv.divisorReduction_lemma9 hlift hm hV hU hsupp ht
  have hsncZ := hinv.divisorReduction_lemma8 hlift hm hV hU hsupp ht
  have hsmT1 : AlgebraicGeometry.Smooth
      ((pushed hres hno T j hj I₀ E₀ s hpr).map t ≫
        pushedStructMap hres hno T j hj I₀ E₀ s hpr t) :=
    smooth_comp_of_isBlowup hsncC hπ
  have hps : pushedStructMap hres hno T j hj I₀ E₀ s hpr (t + 1) =
      (pushed hres hno T j hj I₀ E₀ s hpr).map t ≫
        pushedStructMap hres hno T j hj I₀ E₀ s hpr t :=
    pushedStructMap_succ hres hno T j hj I₀ E₀ s hpr t
  have hker1 : Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ (t + 1)) =
      strictTransform ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
        ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t)) :=
    ker_restrictedEmb_succ T j hj I₀ E₀ s hres hno hpr U₀ hU t ht
  have hidx : j < ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ (t + 1)).length := by
    have h := hinv.idx_lt
    rw [BlowupData.bdry_length] at h ⊢
    omega
  refine ⟨?_, hidx, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl i hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | h
    · exact hinv.divDeriv l hl i h
    · subst h
      exact hinv.exists_pow_mul_eq_comap_pushedDerivIdeal hbal hm hV hlift hU hsupp ht l hl
  · intro instFt n hn
    have hest : ∀ m, m < T.mult →
        derivIdealSheafIter T.base (pushedStructMap hres hno T j hj I₀ E₀ s hpr t) m
            (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr 0 t) ≤
          ⨆ l, ⨆ _ : l ≤ m, logDerivIdealSheafIter T.base
            (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
            (Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t)) (m - l)
            (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t) := by
      intro m hmlt
      rw [pushedDerivIdeal_zero_eq_ctrlIdeal]
      exact hinv.deriv_le m hmlt
    have hK : ∀ l, l ≤ T.mult →
        pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t ≤
          (pushed hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) := fun l hl =>
      hinv.pushedDerivIdeal_le_center_pow hbal hm hV hlift hU hsupp ht l hl
    have hK' : ∀ l, l ≤ T.mult →
        exceptionalIdeal ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
              ((pushed hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) *
            pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l (t + 1) =
          (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t).comap
            ((pushed hres hno T j hj I₀ E₀ s hpr).map t) := by
      intro l hl
      exact BlowupData.pow_mul_ctrlIdeal_succ _ _ _ _
        (hinv.exists_pow_mul_eq_comap_pushedDerivIdeal hbal hm hV hlift hU hsupp ht l hl)
    have hqc : AlgebraicGeometry.QuasiCompact
        (strictTransformMorphism ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
          ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
          (Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t))) :=
      Hironaka.quasiCompact_strictTransformMorphism _ _ _
    have key := derivIdealSheafIter_le_biSup_logDerivIdealSheafIter_of_controlledTransform
      T.base (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
      ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t))
      (((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).eraseIdx j) hsncC hHZ hπ T.mult
      (fun l => pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t) hK hest
      (fun l => pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l (t + 1)) hK' n hn
    have e1 : derivIdealSheafIter T.base (pushedStructMap hres hno T j hj I₀ E₀ s hpr (t + 1)) n
          ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult (t + 1)) =
        derivIdealSheafIter T.base
          ((pushed hres hno T j hj I₀ E₀ s hpr).map t ≫
            pushedStructMap hres hno T j hj I₀ E₀ s hpr t) n
          ((pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult (t + 1)) :=
      derivIdealSheafIter_congr_structMap _ _ hps _ _
    have e2 : ∀ l : ℕ,
        logDerivIdealSheafIter T.base (pushedStructMap hres hno T j hj I₀ E₀ s hpr (t + 1))
            (Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ (t + 1))) (n - l)
            (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l (t + 1)) =
          logDerivIdealSheafIter T.base
            ((pushed hres hno T j hj I₀ E₀ s hpr).map t ≫
              pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
            (strictTransform ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
              ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
              (Scheme.Hom.ker (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t))) (n - l)
            (pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr l (t + 1)) := by
      intro l
      rw [hker1]
      exact logDerivIdealSheafIter_congr_structMap _ _ hps _ _ _
    rw [e1]
    simp only [e2]
    have h0 : (pushed hres hno T j hj I₀ E₀ s hpr).ctrlIdeal I₀ T.mult (t + 1) =
        pushedDerivIdeal hres hno T j hj I₀ E₀ s hpr 0 (t + 1) :=
      (pushedDerivIdeal_zero_eq_ctrlIdeal hres hno T j hj I₀ E₀ s hpr (t + 1)).symm
    rw [h0]
    exact key
  · have hbs := BlowupData.bdry_succ (pushed hres hno T j hj I₀ E₀ s hpr) E₀ t
    have hlen : j < (List.map (strictTransform ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
        ((pushed hres hno T j hj I₀ E₀ s hpr).center t))
        ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t)).length := by
      simpa using hinv.idx_lt
    have hZι : ((pushed hres hno T j hj I₀ E₀ s hpr).center t).comap
        (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t) =
        (s.center t).comap (piece T j hj I₀ E₀ s U₀ t).ι := by
      rw [pushed_center_eq_imageIdeal_restricted T j hj I₀ E₀ s hres hno hpr U₀ hU hm hsupp t ht]
      exact comap_pushforward_of_isClosedImmersion _ _
    rw [hbs, List.eraseIdx_append_of_lt_length hlen _, List.eraseIdx_map,
      comap_bdry_of_closedImmersionSquare (pushedStructMap hres hno T j hj I₀ E₀ s hpr t)
        ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
        ((pushed hres hno T j hj I₀ E₀ s hpr).center t)
        (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ t)
        (restrictedEmb T j hj I₀ E₀ s hres hno hpr U₀ (t + 1))
        (restrictedMap T j hj I₀ E₀ s U₀ t)
        (restrictedEmb_comp_pushedMap T j hj I₀ E₀ s hres hno hpr U₀ t) hker1
        (((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t).eraseIdx j) hsncC hHZ hπ,
      boundary_comap_piece_succ T j hj I₀ E₀ s U₀ hV t ht, hZι]
    refine nonUnitPart_map_append_congr _ ?_ _ _ _ hinv.comap_eraseIdx
    exact Hironaka.strictTransform_of_top _ _
  · rw [hps, BlowupData.bdry_succ]
    exact charts_lemma8 _ _ _ _ hπ hinv.divisorReductionField1 hsncZ
  · rw [hker1, ← hinv.bdry_getElem]
    exact getElem_of_eq_map_append
      (strictTransform ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
        ((pushed hres hno T j hj I₀ E₀ s hpr).center t))
      ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ t)
      [exceptionalIdeal ((pushed hres hno T j hj I₀ E₀ s hpr).map t)
        ((pushed hres hno T j hj I₀ E₀ s hpr).center t)]
      ((pushed hres hno T j hj I₀ E₀ s hpr).bdry E₀ (t + 1))
      (BlowupData.bdry_succ _ E₀ t) j hinv.idx_lt hidx
  · rw [hps]
    exact hsmT1

end GoingUpInv

end DivisorRedStep

end Hironaka

end
