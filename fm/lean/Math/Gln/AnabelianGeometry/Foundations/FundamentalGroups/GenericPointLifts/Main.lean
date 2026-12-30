import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.SectionsFromLifts

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem push_and_section_of_steps (hRes : GenericPointIsoRestriction) (hNe : PairLiftExists) (hDe : LiftPreservesGeneratorConjugacy)
    (hCont : LiftTrivialNearIdentity) (hSec : TameSectionsThroughLifts)
    (hRestr : AutomorphismRestrictsToTower) (hExtd : TowerAutomorphismExtends) (hOEx : ValuationRingExtendsFromTower) :
    PushAndSectionImplication := by
  intro hBaseEx hConst3 hExt hBar hFac hContS hPolycircleCoefficientBound hPt hLim hIo hSetOf
  have H : GenericPointLiftHypotheses :=
    ⟨hBaseEx, hConst3, hExt, hBar, hFac, hContS, hPolycircleCoefficientBound, hPt, hLim, hIo, hSetOf⟩
  intro k L A _ _ _ _ _ l x z W Wc hD D e hr eb hsw
  have hD0 := hD
  obtain ⟨⟨hk, hCI, hL, hA, hLA, hl, hlk, hS⟩, -, -, hW, -, -⟩ := hD0
  letI : Algebra k A := ((algebraMap L A).comp (algebraMap k L)).toAlgebra
  haveI : IsScalarTower k L A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨F, _, _, _, hB⟩ := hBaseEx k L A hk hL hA hLA
  have hAA : IsAlgClosed (AlgebraicClosure F) := inferInstance
  have hAlg : Algebra.IsAlgebraic F (AlgebraicClosure F) := inferInstance
  obtain ⟨io, hio, -, -⟩ := hIo k L A F (AlgebraicClosure F) l hB hAA hAlg hl hlk ∅ Set.finite_empty
  obtain ⟨O, hO, hOW⟩ := hOEx k L A l x hA hLA W hW
  obtain ⟨hOset, hkO, hres⟩ := hSetOf k L A hk hL hA hLA O x hO
  let φ : k →+* IsLocalRing.ResidueField O :=
    (IsLocalRing.residue O).comp ((algebraMap k A).codRestrict O hkO)
  have hφ : Function.Bijective φ := by
    refine ⟨φ.injective, fun b => ?_⟩
    obtain ⟨c, hc, hcb⟩ := hres b
    exact ⟨c, hcb⟩
  let eqv := RingEquiv.ofBijective φ hφ
  letI : Algebra (IsLocalRing.ResidueField O) L :=
    ((algebraMap k L).comp eqv.symm.toRingHom).toAlgebra
  have hcompat : ∀ (c : k) (h : algebraMap k A c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) =
        algebraMap k L c := by
    intro c h
    show algebraMap k L (eqv.symm (eqv c)) = _
    rw [RingEquiv.symm_apply_apply]
  haveI : IsAlgClosed k := hk
  obtain ⟨G, hG, -⟩ := hConst3 k A O hOset hkO hres L hcompat hL F hB.2.2.2.2.1
    hB.2.2.2.2.2.1 hB.2.2.2.2.2.2
  obtain ⟨R⟩ := hLim k L A F (AlgebraicClosure F) l hB hAA hAlg hl hlk ∅ x Set.finite_empty
    (Set.notMem_empty x) O hO hcompat G hG io hio
  have hctx : GenericPointReductionContext x z W Wc D e hr eb O G io R :=
    ⟨hB, hAA, hAlg, hD, hsw, hio, hO, hcompat, hG, hOW⟩
  have hRestrictedSeriesSubalgebra := hRes H k L A F (AlgebraicClosure F) l x z W Wc D e hr eb O G io R hctx
  have hNeI := hNe H k L A F (AlgebraicClosure F) l x z W Wc D e hr eb O G io R hctx
  have hDeI := hDe H k L A F (AlgebraicClosure F) l x z W Wc D e hr eb O G io R hctx
  have hContI := hCont H k L A F (AlgebraicClosure F) l x z W Wc D e hr eb O G io R hctx
  have hSecI := hSec H k L A F (AlgebraicClosure F) l x z W Wc D e hr eb O G io R hctx
  have hLeviIwahoriFactorization : ∀ si : A ≃ₐ[L] A, (∀ y : twT k L A l (∅ : Set (HPlace k L)), si (y : A) = (y : A)) →
      ∀ α ∈ InducedLiftAutomorphisms io D (GenericPointGroupIso e R) si 1, ∃ j ∈ sdJ D, ∀ x, α x = j * x * j⁻¹ :=
    fun si hsi α hα => inducedLiftAutomorphisms_fac hRestrictedSeriesSubalgebra hFac hB hAA hAlg hl hlk hCI hS hio hsi hα
  obtain ⟨hExtI, hIsOpenLevelIdeal⟩ := hExtd k L A l ∅ hA hLA
  have hRestrI := hRestr k L A l ∅
  refine ⟨PushLiftOfExtension (eb := eb) hExtI hNeI,
    sdPush0_pushLift hRestrictedSeriesSubalgebra hLeviIwahoriFactorization hExtI hNeI hDeI hContI hIsOpenLevelIdeal hl hr, fun c ep hep => ?_⟩
  obtain ⟨ka, hka, h1, h2⟩ := hSecI c ep hep
  refine ⟨ka, hka, fun x0 => ?_, fun Q ph hph => ?_⟩
  · obtain ⟨a, ha, hT⟩ := h1 x0
    exact cntSec_pushLift_of_isTameSection hRestrictedSeriesSubalgebra hLeviIwahoriFactorization hExtI hNeI hRestrI z c ep ka _ (fun _ => 1)
      (fun _ g' => g' = 1) (fun _ _ h => h) a (fun si _ _ => ha si) hT
  · obtain ⟨a, ha, hT⟩ := h2 Q ph hph
    exact cntSec_pushLift_of_isTameSection hRestrictedSeriesSubalgebra hLeviIwahoriFactorization hExtI hNeI hRestrI z c ep ka _
      (DeckConjugation ph hph.2.2.1) (twIsConj ph) (deckConjugation_uniq ph hph.2.2.1) a
      (fun si g hg => ha si g _ hg (deckConjugation_conj ph hph.2.2.1 g)) hT

end G
end PadicSections

end
