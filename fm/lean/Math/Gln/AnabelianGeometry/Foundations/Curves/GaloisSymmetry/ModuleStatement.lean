import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.PermutedWords
import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.ProjectorCongruence

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
  [Finite X.k] (Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X))
  (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (Fs : Finset X.k) (ht : Idx X.J X.t → Kt)
  (ist : Idx X.J X.t) (b : ℕ) (rd : ∀ κ, Gt.A (κ + 1) →+* Kt)
  (act : ∀ κ, (Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt) →* (Gt.A κ ≃ₐ[Wkk X om κ] Gt.A κ))
  (hu : ∀ κ, Idx X.J X.t → (Gt.A κ)ˣ) (j : Fin X.J)

theorem symmetricModelLevelStatement_of_galoisCover [Fintype (ScalingSubgroup X Kt yt ht)] (hGt : Gt.IsGeometricModel)
    (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu)
    (hist : (∃ i, ist = Sum.inr i) ∨ ∃ j', j' ≠ j ∧ ist = Sum.inl (j', 0))
    (hc1 : ∀ g : ScalingSubgroup X Kt yt ht, AutomorphismScalingConstant X Kt yt ht g ist = 1)
    (w1 : List (LetterTuple X)) (hw1 : ∀ d ∈ w1, d ∈ Slj X j)
    (hgood : ∀ w : List (LetterTuple X), (∀ d ∈ w, d ∈ Slj X j) → w1.IsInfix w →
      (∀ g, wordCharacterProduct (ScalingTeichmullerCharacter X om Kt yt ht) g w = 1) → ∀ κ', b + κ' + 1 ≤ w.length →
      IsGoodExponent (p := p) X Kt yt Fs ht ist b κ' w.length (DigitWordValue (qq X) (w.map (LetterToNat X))))
    (hB : GaloisSymmetryLevelConclusion X om Gt Kt yt Fs ht ist b act)
    (hdiv : ∀ κ (D : Polynomial (Wkk X om (κ + 1))), (∃ j, IsUnit (D.coeff j)) →
      rd κ ((D.map (algebraMap _ (Gt.A (κ + 1)))).eval (Gt.D (κ + 1)).y) ≠ 0) :
    SymmetricModelLevelStatement X om Gt.toModel (ScalingSubgroup X Kt yt ht) (LevelLinearAction X om Gt Kt yt ht act)
      (ScalingTeichmullerCharacter X om Kt yt ht) (Slj X j) j := by
  refine ⟨w1, hw1, ?_⟩
  intro κ hκ
  obtain ⟨κ', rfl⟩ : ∃ κ', κ = κ' + 1 := ⟨κ - 1, by omega⟩
  refine ⟨b + κ' + 1, ?_⟩
  intro w hwS hinf hlen hch n hn E' hE1 hE2
  have hGood := hgood w hwS hinf hch κ' hlen
  have hB1 := mem_thetaFixedPoints_digitWordValue_of_Tw_fixed X om Gt ist hGt κ' w n E' hE1
  have hB2 := Tht_digitWordValue_mem X om Gt Kt yt ht ist j hGt hist hc1 κ' w hwS hch n E' hE2
  obtain ⟨Is', hIs1, hIs2⟩ := hB κ' w.length _ hGood n hn E' hB1 hB2
  refine ⟨{i | ∃ i' ∈ Is', ∀ g c,
      Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ (κ' + 1)}) (i g c) = i' (ScalingSubgroupEquiv X Kt yt ht g) c}, ?_, ?_⟩
  · exact cover_permuted_word_difference_mem X om Gt Kt yt ht ist act hGt κ' n w E' Is' hIs1
  · exact cover_matrixAction_annihilation X om Gt Kt yt Fs ht ist b rd act hu hG κ' n E' Is' hIs2 (hdiv κ')

end

end Hzk
end G
end PadicSections
