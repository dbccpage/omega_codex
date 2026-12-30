import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.KummerCoversStatement
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.GoodTriples

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.O

def GoodTripleIffTorsionCount : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → p ≠ 2 → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    ∀ (k₀ : Type) [Field k₀] [Algebra k₀ (fixedLayer H)], isOntoLayerConstants H k₀ →
    ∀ a : ℕ, p < l ^ a → ∀ (A₀ B₀ D : HDiv k₀ (fixedLayer H)) (f : fixedLayer H), IsReducedPair A₀ B₀ →
      IsDivOf _ _ f (A₀ - B₀ + ((l ^ a : ℕ) : ℤ) • D) →
    ∀ y : maximalProLExtension k L A l, y ^ (l ^ a) = (f : maximalProLExtension k L A l) → ∀ gE gE₁ : ℕ,
      Nat.card (Pic0Tors (fullTowerLayerConstants (fixedLayer (stabilizerIn₂ H y))) (fixedLayer (stabilizerIn₂ H y)) l) = l ^ (2 * gE) →
      Nat.card (Pic0Tors (fullTowerLayerConstants (fixedLayer (stabilizerIn₂ H (y ^ l)))) (fixedLayer (stabilizerIn₂ H (y ^ l))) l) =
        l ^ (2 * gE₁) →
      (NoExactFormTriple p l (l ^ a) A₀ B₀ D ↔
        Nat.card (Pic0Tors (fullTowerLayerConstants (fixedLayer (stabilizerIn₂ H y))) (fixedLayer (stabilizerIn₂ H y)) p) =
          Nat.card (Pic0Tors (fullTowerLayerConstants (fixedLayer (stabilizerIn₂ H (y ^ l)))) (fixedLayer (stabilizerIn₂ H (y ^ l))) p) *
            p ^ (gE - gE₁))

def LayerPicTorsionCard : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ S : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (S : Set (fullTowerGaloisGroup k L A l)) →
      ∃ g : ℕ, Nat.card (Pic0Tors (fullTowerLayerConstants (fixedLayer S)) (fixedLayer S) l) = l ^ (2 * g)

def RootsSameStabilizer : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    l.Prime → ∀ z : ℕ → k, isCompatiblePrimitiveRoots l z →
    ∀ (H : Subgroup (fullTowerGaloisGroup k L A l)) (j : ℕ) (y₁ y₂ : maximalProLExtension k L A l),
      y₁ ^ (l ^ j) = y₂ ^ (l ^ j) → y₂ ≠ 0 → stabilizerIn₂ H y₁ = stabilizerIn₂ H y₂

set_option maxHeartbeats 800000 in
theorem goodTriplesMatched_of (hD : TowerHasPrimePowerRoots) (hSt : KummerStepLayer) (hPa : LayerKummerStepPartner) (hSd : GoodTripleIffTorsionCount)
    (hG : LayerPicTorsionCard) (hRt : RootsSameStabilizer) : GoodTriplesMatched := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' be hp2 hP hK hb hA H hH k₀ k₀' _ _ _ _
    hk hk' β hβ a u hpa hu hSP A₀ B₀ D D' f f' hW hf hR hf'
  obtain ⟨hp, hl, hlp, hs, hs', -, hr⟩ := id hP
  have hz : isCompatiblePrimitiveRoots l z := hK.1
  have hz' : isCompatiblePrimitiveRoots l z' := hK.2.1
  have hH' := partnerSubgroup_isOpen_of_isOpen al H hH
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; simp at hpa; exact absurd hpa (by have := hp.two_le; omega)
    · exact h0
  obtain ⟨y, hy⟩ := hD p l k L A hp hl hlp hs (f : maximalProLExtension k L A l) a
  have hR0 : TowerKummerRelation al z z' H a (f : maximalProLExtension k L A l)
      ((f' ^ u : fixedLayer (partnerSubgroup₂ al H)) : maximalProLExtension k' L' A' l) := hR
  have hy1 : (y ^ l) ^ (l ^ (a - 1)) = (f : maximalProLExtension k L A l) := by
    rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel ha]; exact hy
  have hR1 : TowerKummerRelation al z z' H (a - 1) (f : maximalProLExtension k L A l)
      ((f' ^ u : fixedLayer (partnerSubgroup₂ al H)) : maximalProLExtension k' L' A' l) := by
    have e : a - 1 + 1 = a := Nat.sub_add_cancel ha
    have hRa : TowerKummerRelation al z z' H (a - 1 + 1) (f : maximalProLExtension k L A l)
        ((f' ^ u : fixedLayer (partnerSubgroup₂ al H)) : maximalProLExtension k' L' A' l) := by rw [e]; exact hR0
    exact (hK.2.2 H hH (a - 1)).2.2.2.2.1 _ _ hRa
  obtain ⟨y', hy', eA⟩ := hPa p l k L A k' L' A' al z z' hP hz hz' H hH a u hu f f' hR0 y hy
  obtain ⟨y'', hy'', eB⟩ :=
    hPa p l k L A k' L' A' al z z' hP hz hz' H hH (a - 1) u hu f f' hR1 (y ^ l) hy1
  have hf'0 : (f' : maximalProLExtension k' L' A' l) ≠ 0 := by
    intro h0
    apply hR0.2.1
    rw [IntermediateField.coe_pow, h0, zero_pow]
    rintro rfl
    exact hu (by simp)
  have hy'1 : (y' ^ l) ^ (l ^ (a - 1)) = (f' : maximalProLExtension k' L' A' l) := by
    rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel ha]; exact hy'
  have hyl0 : y' ^ l ≠ 0 := by
    intro h0
    apply hf'0
    rw [← hy'1, h0, zero_pow (pow_ne_zero _ hl.ne_zero)]
  have eS : stabilizerIn₂ (partnerSubgroup₂ al H) y'' = stabilizerIn₂ (partnerSubgroup₂ al H) (y' ^ l) :=
    hRt k' L' A' l hl z' hz' (partnerSubgroup₂ al H) (a - 1) y'' (y' ^ l) (hy''.trans hy'1.symm) hyl0
  rw [eS] at eB
  have o2 := (hSt p l k L A hp hl hlp hs H hH a y f hy).1
  have o1 := (hSt p l k L A hp hl hlp hs H hH (a - 1) (y ^ l) f hy1).1
  have cA := hr _ o2
  have cB := hr _ o1
  change _ ∧ Nat.card (Pic0Tors (fullTowerLayerConstants (fixedLayer (stabilizerIn₂ H y))) (fixedLayer (stabilizerIn₂ H y)) p) =
      Nat.card (Pic0Tors (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al (stabilizerIn₂ H y))))
        (fixedLayer (partnerSubgroup₂ al (stabilizerIn₂ H y))) p) ∧
    Nat.card (Pic0Tors (fullTowerLayerConstants (fixedLayer (stabilizerIn₂ H y))) (fixedLayer (stabilizerIn₂ H y)) l) =
      Nat.card (Pic0Tors (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al (stabilizerIn₂ H y))))
        (fixedLayer (partnerSubgroup₂ al (stabilizerIn₂ H y))) l) at cA
  change _ ∧ Nat.card (Pic0Tors (fullTowerLayerConstants (fixedLayer (stabilizerIn₂ H (y ^ l)))) (fixedLayer (stabilizerIn₂ H (y ^ l))) p) =
      Nat.card (Pic0Tors (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al (stabilizerIn₂ H (y ^ l)))))
        (fixedLayer (partnerSubgroup₂ al (stabilizerIn₂ H (y ^ l)))) p) ∧
    Nat.card (Pic0Tors (fullTowerLayerConstants (fixedLayer (stabilizerIn₂ H (y ^ l)))) (fixedLayer (stabilizerIn₂ H (y ^ l))) l) =
      Nat.card (Pic0Tors (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al (stabilizerIn₂ H (y ^ l)))))
        (fixedLayer (partnerSubgroup₂ al (stabilizerIn₂ H (y ^ l)))) l) at cB
  rw [eA] at cA
  rw [eB] at cB
  obtain ⟨gE, hgE⟩ := hG p l k L A hp hl hlp hs _ o2
  obtain ⟨gE₁, hgE₁⟩ := hG p l k L A hp hl hlp hs _ o1
  have hgE' : Nat.card (Pic0Tors (fullTowerLayerConstants (fixedLayer (stabilizerIn₂ (partnerSubgroup₂ al H) y')))
      (fixedLayer (stabilizerIn₂ (partnerSubgroup₂ al H) y')) l) = l ^ (2 * gE) := by
    rw [← cA.2.2]; exact hgE
  have hgE₁' : Nat.card (Pic0Tors (fullTowerLayerConstants (fixedLayer (stabilizerIn₂ (partnerSubgroup₂ al H) (y' ^ l))))
      (fixedLayer (stabilizerIn₂ (partnerSubgroup₂ al H) (y' ^ l))) l) = l ^ (2 * gE₁) := by
    rw [← cB.2.2]; exact hgE₁
  have s2 := hSd p l k L A hp hp2 hl hlp hs H hH k₀ hk a hpa A₀ B₀ D f hW hf y hy gE gE₁ hgE hgE₁
  have s1 := hSd p l k' L' A' hp hp2 hl hlp hs' (partnerSubgroup₂ al H) hH' k₀' hk' a hpa
    (divisorEquivOfPlaceEquiv β A₀) (divisorEquivOfPlaceEquiv β B₀) D' f' (reducedPair_transport β hW) hf' y' hy' gE gE₁ hgE' hgE₁'
  rw [s2, s1, ← cA.2.1, ← cB.2.1]

end G
end PadicSections

end
