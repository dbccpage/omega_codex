import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.TorsionCriterionLemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.KummerStep
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.KummerCovers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.RootStabilizersAndGenus
import Gln.AnabelianGeometry.Foundations.Curves.PRankTower.NotPower
import Gln.AnabelianGeometry.Foundations.Curves.PRankTower.KummerStep
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Main
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.InjectivityCriterion
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.FixedFormsTorsionCount
import Gln.AnabelianGeometry.Foundations.Curves.PRank.CartierFixedCount
import Gln.AnabelianGeometry.Foundations.Curves.PRank.CartierFixedFormCount
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCover.SplittingReduction
import Gln.AnabelianGeometry.Foundations.Curves.RegularForms.PullbackRegular
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCover.Splitting
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCover.Independence

noncomputable section

set_option linter.style.haveILetI false

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O


theorem isGenus_fixedLayer_of_card_pic0Tors (hTrG : GenusConstantsChange) (p l : ℕ) (k L A : Type) [Field k] [Field L]
    [Algebra k L] [Field A] [Algebra L A] (hp : p.Prime) (hl : l.Prime) (hlp : l ≠ p)
    (hs : fullTowerHypotheses p l k L A) (S : Subgroup (fullTowerGaloisGroup k L A l)) (hS : IsOpen (S : Set (fullTowerGaloisGroup k L A l)))
    (k₀ : Type) [Field k₀] [Algebra k₀ (fixedLayer S)] (hR : SameAlgebraMapRange (fullTowerLayerConstants (fixedLayer S)) k₀ (fixedLayer S))
    (g : ℕ) (hg : Nat.card (Pic0Tors (fullTowerLayerConstants (fixedLayer S)) (fixedLayer S) l) = l ^ (2 * g)) :
    IsGenus k₀ (fixedLayer S) g := by
  obtain ⟨a1, a2⟩ := layersAreFunFields_holds p l k L A hp hl hlp hs S hS
  obtain ⟨g₀, hg₀⟩ := (@PadicSections.V.CBaseT_base (fullTowerLayerConstants (fixedLayer S)) (fixedLayer S) _ a1 _ _ a2).1
  have hc := (hs.2.2.2.2.2 S hS).2 g₀ hg₀
  rw [Int.toNat_natCast, hg] at hc
  have := Nat.pow_right_injective hl.two_le hc
  have hgg : g = g₀ := by omega
  subst hgg
  exact hTrG _ _ _ hR g hg₀

set_option maxHeartbeats 800000 in
theorem goodTripleIffTorsionCount_of (hLev : LayerFieldHypotheses) (hTrG : GenusConstantsChange) (hCard : PicTorsionCardConstantsChange) :
    GoodTripleIffTorsionCount := by
  intro p l k L A _ _ _ _ _ hp hp2 hl hlp hs H hH k₀ _ _ hk a hpa A₀ B₀ D f hW hf y hy gE gE₁
    hgE hgE₁
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; simp at hpa; exact absurd hpa (by have := hp.two_le; omega)
    · exact h0
  haveI : IsAlgClosed k := hs.1
  obtain ⟨hac, hch, -, hFF⟩ := hLev p l k L A hp hl hlp hs H hH k₀ hk
  haveI := hac
  haveI := hch
  have hnp : ¬ ∃ c : fixedLayer H, c ^ l = f := not_exists_pow_eq_of_not_dvd_divisor hFF hl hf (exists_not_dvd_of_isReducedPair hl ha hW)
  have hy1 : (y ^ l) ^ (l ^ (a - 1)) = (f : maximalProLExtension k L A l) := by
    rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel ha]; exact hy
  obtain ⟨o1, e1⟩ := kummerStepLayer_holds p l k L A hp hl hlp hs H hH (a - 1) (y ^ l) f hy1
  obtain ⟨o2, -⟩ := kummerStepLayer_holds p l k L A hp hl hlp hs H hH a y f hy
  have hmem1 : y ^ l ∈ fixedLayer (stabilizerIn₂ H (y ^ l)) := mem_fixedField_stabilizer H (y ^ l)
  let h1 : fixedLayer (stabilizerIn₂ H (y ^ l)) := ⟨y ^ l, hmem1⟩
  have hnp1 : ¬ ∃ c : fixedLayer (stabilizerIn₂ H (y ^ l)), c ^ l = h1 := by
    rintro ⟨c, hc⟩
    have hcm : (c : maximalProLExtension k L A l) ∈
        IntermediateField.adjoin L ((fixedLayer H : Set (maximalProLExtension k L A l)) ∪ {y ^ l}) := by
      rw [← e1]; exact c.2
    refine not_exists_pow_prime_eq_root_in_adjoin hl hs.1 H f hnp (a - 1) (y ^ l) hy1 ⟨⟨c, hcm⟩, ?_⟩
    have := congrArg Subtype.val hc
    simpa [h1] using this
  have e3 := (kummerStepLayer_holds p l k L A hp hl hlp hs (stabilizerIn₂ H (y ^ l)) o1 1 y h1
    (by simp [h1])).2
  rw [stabilizerIn_stabilizerIn_pow H y l] at e3
  have hle1 : fixedLayer H ≤ fixedLayer (stabilizerIn₂ H (y ^ l)) := fixedField_le_fixedField_stabilizer H (y ^ l)
  have hle2 : fixedLayer (stabilizerIn₂ H (y ^ l)) ≤ fixedLayer (stabilizerIn₂ H y) :=
    IntermediateField.fixedField_antitone (stabilizerIn_le_stabilizerIn_pow H y l)
  have hmemy : y ∈ fixedLayer (stabilizerIn₂ H y) := mem_fixedField_stabilizer H y
  obtain ⟨hgen, hdeg⟩ := kummer_extension_of_not_pow (fixedLayer (stabilizerIn₂ H (y ^ l))) (fixedLayer (stabilizerIn₂ H y)) hle2 y e3
    hl h1 rfl hnp1 hmemy
  have hgen1 := adjoin_root_eq_top_of_pow_eq (fixedLayer H) (fixedLayer (stabilizerIn₂ H (y ^ l))) hle1 (y ^ l) e1
    (m := l ^ (a - 1)) (pow_pos hl.pos _) f hy1 hmem1
  letI iFE1 : Algebra (fixedLayer H) (fixedLayer (stabilizerIn₂ H (y ^ l))) :=
    (IntermediateField.inclusion hle1).toAlgebra
  letI ikE1 : Algebra k₀ (fixedLayer (stabilizerIn₂ H (y ^ l))) :=
    ((IntermediateField.inclusion hle1).toRingHom.comp (algebraMap k₀ (fixedLayer H))).toAlgebra
  haveI t1 := @IsScalarTower.of_algebraMap_eq k₀ (fixedLayer H) (fixedLayer (stabilizerIn₂ H (y ^ l))) _ _ _ _
    iFE1 ikE1 (fun _ => rfl)
  letI iE1E : Algebra (fixedLayer (stabilizerIn₂ H (y ^ l))) (fixedLayer (stabilizerIn₂ H y)) :=
    (IntermediateField.inclusion hle2).toAlgebra
  letI ikE : Algebra k₀ (fixedLayer (stabilizerIn₂ H y)) :=
    ((IntermediateField.inclusion hle2).toRingHom.comp
      (algebraMap k₀ (fixedLayer (stabilizerIn₂ H (y ^ l))))).toAlgebra
  haveI t2 := @IsScalarTower.of_algebraMap_eq k₀ (fixedLayer (stabilizerIn₂ H (y ^ l))) (fixedLayer (stabilizerIn₂ H y))
    _ _ _ _ iE1E ikE (fun _ => rfl)
  have hc1 : isOntoLayerConstants (stabilizerIn₂ H (y ^ l)) k₀ := isOntoLayerConstants_of_le H _ hle1 k₀ hk
  have hc2 : isOntoLayerConstants (stabilizerIn₂ H y) k₀ := isOntoLayerConstants_of_le _ _ hle2 k₀ hc1
  obtain ⟨-, -, -, hFE1⟩ := hLev p l k L A hp hl hlp hs _ o1 k₀ hc1
  obtain ⟨-, -, -, hFE⟩ := hLev p l k L A hp hl hlp hs _ o2 k₀ hc2
  let c : KummerCyclicCover (k := k₀) (F := fixedLayer (stabilizerIn₂ H (y ^ l))) l (fixedLayer (stabilizerIn₂ H y)) :=
    ⟨⟨y, hmemy⟩, h1, Subtype.ext (by rw [SubmonoidClass.coe_pow]; rfl), hgen, hdeg⟩
  obtain ⟨CE, hCE⟩ := (PadicSections.Z.cartier_properties p).1 k₀ (fixedLayer (stabilizerIn₂ H y)) hp hFE
  have hcf : c.f ^ (l ^ (a - 1)) = algebraMap (fixedLayer H) (fixedLayer (stabilizerIn₂ H (y ^ l))) f :=
    Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hy1)
  have hO := cartierInjectivityCriterion_holds p l a k₀ (fixedLayer H) (fixedLayer (stabilizerIn₂ H (y ^ l))) (fixedLayer (stabilizerIn₂ H y))
    hp hp2 hl hlp hpa hFF hFE1 hFE c hgen1 f hcf A₀ B₀ D hW hf CE hCE
  have hR2 := sameAlgebraMapRange_of_isOntoLayerConstants (stabilizerIn₂ H y) k₀ hc2
  have hR1 := sameAlgebraMapRange_of_isOntoLayerConstants (stabilizerIn₂ H (y ^ l)) k₀ hc1
  have gE_ := isGenus_fixedLayer_of_card_pic0Tors hTrG p l k L A hp hl hlp hs _ o2 k₀ hR2 gE hgE
  have gE1_ := isGenus_fixedLayer_of_card_pic0Tors hTrG p l k L A hp hl hlp hs _ o1 k₀ hR1 gE₁ hgE₁
  rw [← hO, torsionCount_of_fixed_forms bPicFix bFixDim (BSplitG_main regular_iff_pullback_regular BSplitE5_main BSplitI_main)
    p l k₀ (fixedLayer (stabilizerIn₂ H (y ^ l))) (fixedLayer (stabilizerIn₂ H y)) hp hl hlp hFE1 hFE c CE hCE
    gE gE₁ gE_ gE1_, card_picTors_eq_card_pic0Tors, card_picTors_eq_card_pic0Tors, ← hCard _ _ _ hR2 p, ← hCard _ _ _ hR1 p]

end G
end PadicSections

end
