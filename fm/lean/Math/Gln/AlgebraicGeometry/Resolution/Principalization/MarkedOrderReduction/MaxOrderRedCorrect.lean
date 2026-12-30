import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Descent.StrictPullbackCriterion
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.KollarAlgorithm
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.FieldExtBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.GeomInputs
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderRedAssembly
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderRedBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderRedDegenerate
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PhaseOneLoop
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackComparisonData
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.SmoothLevelSquare
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialRelabel
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialSpecLocal
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.IsoInvariant
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace MaxOrderRed

private theorem orderUnderFieldEnlargement_of_geomInputs (hG : GeomInputs.{u}) :
    OrderUnderFieldEnlargement.{u} := by
  intro T hT L _ _ f B b pB hpB IB EB hTB Q a b' hpb A y
  subst hpB
  have hQ : IsPullback
      (Limits.pullback.fst b (Limits.pullback.fst T.structMap (specMapField T.base L f)))
      (Limits.pullback.snd b (Limits.pullback.fst T.structMap (specMapField T.base L f))) b
      (Limits.pullback.fst T.structMap (specMapField T.base L f)) :=
    IsPullback.of_hasPullback _ _
  let E : Q ≅ Limits.pullback (b ≫ T.structMap) (specMapField T.base L f) :=
    hpb.isoIsPullback B (Limits.pullback T.structMap (specMapField T.base L f)) hQ ≪≫
      Limits.pullbackRightPullbackFstIso T.structMap (specMapField T.base L f) b
  have he : E.hom ≫ Limits.pullback.fst (b ≫ T.structMap) (specMapField T.base L f) = a := by
    simp [E, Iso.trans_hom]
  have hcomp : A.comap a =
      (A.comap
        (Limits.pullback.fst (b ≫ T.structMap) (specMapField T.base L f))).comap E.hom := by
    rw [← he]
    simp [Scheme.IdealSheafData.comap_comp]
  have h1 : orderAt (A.comap a) y
      = orderAt (A.comap (Limits.pullback.fst (b ≫ T.structMap) (specMapField T.base L f)))
          (E.hom.base y) := by
    rw [hcomp]
    exact Hironaka.orderAt_comap_of_isIso E.hom _ y
  have h2 := hG.orderAt_baseChange
    (MarkedTriple.mk T.base B (b ≫ T.structMap) IB T.mult EB) hTB L f A (E.hom.base y)
  have h3 : orderAt A
      ((Limits.pullback.fst (b ≫ T.structMap) (specMapField T.base L f)).base (E.hom.base y))
      = orderAt A (a y) := by
    rw [← he]
    simp
  exact h1.trans (h2.trans h3)

theorem monomialAlgFacts_monomialPrincipalization (hG : GeomInputs.{u})
    (hinv : IsoInvariance.{u}) : MonomialAlgFacts hinv := by
  have h := monomialSpecLocal_monomialPrincipalization hG.monomialInputs hinv
      (orderUnderFieldEnlargement_of_geomInputs hG) (fun _ => True)
  exact
    { cert := fun T hTm i hi => h.cert T hTm trivial i hi
      center_nonempty := fun T hTm i hi => h.center_nonempty T hTm trivial i hi
      resolves := fun T hTm => h.resolves T hTm trivial
      trivial_of_coSupport_empty := fun T hTm hc => h.trivial_of_coSupport_empty T hTm trivial hc }

theorem isMaxOrderRedSpec_orderRedAlg (hG : GeomInputs.{u}) (hinv : IsoInvariance.{u}) (n : ℕ)
    (A B : Principalization.{u}) (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) :
    IsMaxOrderRedSpec (fun d => d ≤ n) (fun T => orderRedAlg hinv T (recCall T A)) A := by
  have hmon : MonomialAlgFacts hinv := monomialAlgFacts_monomialPrincipalization hG hinv
  refine
    { cert := fun T hT hdim i hi => princCert_orderRedAlg hG hinv hmon hspec hT hdim i hi
      orderRed_equiv := fun T hT hdim hE hord =>
        orderRedAlg_equiv_of_boundary_nil hG hinv hmon hspec hT hdim hE hord
      center_nonempty := fun T hT hdim i hi =>
        center_nonempty_orderRedAlg hG hinv hmon hspec hT hdim i hi
      resolves := fun T hT hdim => resolves_orderRedAlg hG hinv hmon hspec hT hdim
      trivial_of_coSupport_empty := fun T hT hdim hc =>
        orderRedAlg_length_eq_zero_of_coSupport_empty hinv T A hc
      base_change := ?_
      base_change_strict := ?_
      smooth_pullback := ?_
      smooth_pullback_strict := ?_ }
  · intro T hT hdim L _ _ f E' hE hT' hdim'
    exact orderRedAlg_isPullbackSeq_pullbackGen hG hinv n A B hspec T hT hdim L
      (fieldExtStructMap T L f) (fieldExtProj T L f) E' hE.symm hT' hdim'
      (baseChangeHyp_of_fieldExt hG hinv n A B hspec T hT hdim L f)
  · intro T hT hdim L _ _ f E' hE hT' hdim'
    have hp := orderRedAlg_isPullbackSeq_pullbackGen hG hinv n A B hspec T hT hdim L
      (fieldExtStructMap T L f) (fieldExtProj T L f) E' hE.symm hT' hdim'
      (baseChangeHyp_of_fieldExt hG hinv n A B hspec T hT hdim L f)
    have hsurj : AlgebraicGeometry.Surjective (fieldExtProj T L f) :=
      instSurjectivePullbackFstSpecMapField T.base L f T.scheme T.structMap
    exact hp.isStrictPullbackSeq_of_surjective fun i hi =>
      (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mp
        (center_nonempty_orderRedAlg hG hinv hmon hspec hT hdim i hi)
  · intro T hT hdim Y q h hsm hq E' hE hT' hdim'
    have := hsm
    exact orderRedAlg_isPullbackSeq_pullbackGen hG hinv n A B hspec T hT hdim T.base q h E'
      hE.symm hT' hdim' (baseChangeHyp_of_smooth hG hinv n A B hspec T hT hdim h q hq)
  · intro T hT hdim Y q h hsm hsurj hq E' hE hT' hdim'
    have := hsm
    have := hsurj
    have hp := orderRedAlg_isPullbackSeq_pullbackGen hG hinv n A B hspec T hT hdim T.base q h E'
      hE.symm hT' hdim' (baseChangeHyp_of_smooth hG hinv n A B hspec T hT hdim h q hq)
    exact hp.isStrictPullbackSeq_of_surjective fun i hi =>
      (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mp
        (center_nonempty_orderRedAlg hG hinv hmon hspec hT hdim i hi)

theorem isMaxOrderRedSpec_kollarRules (hG : GeomInputs.{u})
    (hres : BlowupRestrictsToClosedSubscheme.{u}) (n : ℕ) (A B : Principalization.{u})
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) :
    IsMaxOrderRedSpec (fun d => d ≤ n) ((kollarRules hres).maxOrderFamily A) A :=
  isMaxOrderRedSpec_orderRedAlg hG isoInvariance n A B hspec

end MaxOrderRed

end Hironaka

end
