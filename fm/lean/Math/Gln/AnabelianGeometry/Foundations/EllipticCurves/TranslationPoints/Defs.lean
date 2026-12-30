import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section D
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)

def IsTranslationPoint (x y : K) (e : Fin (r + 1) → ℕ) (x₀ y₀ xt yt : S) : Prop :=
  IsChordBasePoint C x e xt yt ∧ ‖xt - x₀‖ = 1 ∧ ∀ j, e j = 0 →
    ‖C.co y j 0 - (yt - y₀) / (xt - x₀) * C.co x j 0 - (y₀ - (yt - y₀) / (xt - x₀) * x₀)‖ = 1
end D

def ChordClassTranslationInvariance : Prop := ∀ (r : ℕ) (O S K : Type) [NormedCommRing O] [NormedField S] [NormedCommRing K] (D : PolarGapData r O) (C : PolarGapLaurentChart D S K)
    (la : S) (x y : K) (e : Fin (r + 1) → ℕ) (ρ₀ : ℝ), ChordMapHypotheses C la x y e ρ₀ →
  ∀ (p₀ p₁ t : Pt la) (x₀ y₀ x₁ y₁ xt yt a₀ b₀ a₁ b₁ : S), HasAffineCoordinates₂ p₀ x₀ y₀ → HasAffineCoordinates₂ p₁ x₁ y₁ → HasAffineCoordinates₂ t xt yt →
    HasAffineCoordinates₂ (p₀ + t) a₀ b₀ → HasAffineCoordinates₂ (p₁ + t) a₁ b₁ → IsChordBasePoint C x e x₀ y₀ → IsChordBasePoint C x e a₀ b₀ →
    ‖x₁ - x₀‖ < 1 → ‖y₁ - y₀‖ < 1 → ‖a₁ - a₀‖ < 1 → ‖b₁ - b₀‖ < 1 → IsTranslationPoint C x y e x₀ y₀ xt yt →
    C.toCe.cl (ChordUnit C x y x₀ y₀ x₁ y₁) - C.toCe.cl (ChordUnit C x y a₀ b₀ a₁ b₁) ∈ C.toCe.G ρ₀

def BasePointsJoinedByTwoTranslations : Prop := ∀ (r : ℕ) (O S K : Type) [NormedCommRing O] [NormedField S] [NormedCommRing K] (D : PolarGapData r O) (C : PolarGapLaurentChart D S K)
    (la : S) (x y : K) (e : Fin (r + 1) → ℕ) (ρ₀ : ℝ), ChordMapHypotheses C la x y e ρ₀ →
  ∀ (p₀ q₀ : Pt la) (x₀ y₀ a₀ b₀ : S), HasAffineCoordinates₂ p₀ x₀ y₀ → IsChordBasePoint C x e x₀ y₀ → HasAffineCoordinates₂ q₀ a₀ b₀ → IsChordBasePoint C x e a₀ b₀ →
    ∃ (t : Pt la) (xt yt m₀ n₀ xs ys : S), HasAffineCoordinates₂ t xt yt ∧ HasAffineCoordinates₂ (p₀ + t) m₀ n₀ ∧ IsChordBasePoint C x e m₀ n₀ ∧
      IsTranslationPoint C x y e x₀ y₀ xt yt ∧ HasAffineCoordinates₂ (q₀ - (p₀ + t)) xs ys ∧ IsTranslationPoint C x y e m₀ n₀ xs ys

theorem basePointIndependence_of_translations (hA : SmallTranslationBound) (hB : NearPointDifferenceSize) (h1 : ChordClassTranslationInvariance) (h2 : BasePointsJoinedByTwoTranslations) : ChordClassBasePointIndependence := by
  intro r O S K _ _ _ D C la x y e ρ₀ H p₀ p₁ q₀ q₁ x₀ y₀ x₁ y₁ a₀ b₀ a₁ b₁ hp0 hp1 hq0 hq1 hb0 hbq hx hy hxq hyq hd
  obtain ⟨-, -, -, htwo, hla, hla1, -⟩ := id H
  have hu : IsUltrametricDist S := C.toLr.ul.1
  obtain ⟨t, xt, yt, m₀, n₀, xs, ys, ht, hm, hbm, hgt, hs, hgs⟩ := h2 r O S K D C la x y e ρ₀ H p₀ q₀ x₀ y₀ a₀ b₀ hp0 hb0 hq0 hbq
  have hdiff : p₁ - p₀ ∈ NearOriginSubgroup la 1 := by
    by_cases hne : p₁ = p₀
    · rw [hne, sub_self]; exact zero_mem _
    obtain ⟨xg, yg, hg, hg1, hg2, -⟩ := hB S la hu htwo hla hla1 p₀ p₁ x₀ y₀ x₁ y₁ hp0 hp1 hb0.1 hb0.2.2 hx hy hne
    refine AddSubgroup.subset_closure ?_
    intro x' y' hc'
    obtain ⟨e1, e2⟩ := coords_unique₂ hg hc'
    rw [← e1, ← e2]
    exact ⟨hg1, by rw [one_mul]; exact hg2⟩
  obtain ⟨m₁, n₁, hm1, hmx, hmy⟩ := hA S la hu htwo hla hla1 (p₀ + t) m₀ n₀ hm hbm.1 hbm.2.2 (p₁ - p₀) hdiff
  have hm1' : HasAffineCoordinates₂ (p₁ + t) m₁ n₁ := by
    have e1 : p₀ + t + (p₁ - p₀) = p₁ + t := by abel
    rwa [e1] at hm1
  have T1 := h1 r O S K D C la x y e ρ₀ H p₀ p₁ t x₀ y₀ x₁ y₁ xt yt m₀ n₀ m₁ n₁ hp0 hp1 ht hm hm1' hb0 hbm hx hy hmx hmy hgt
  have hq0' : HasAffineCoordinates₂ (p₀ + t + (q₀ - (p₀ + t))) a₀ b₀ := by
    have e1 : p₀ + t + (q₀ - (p₀ + t)) = q₀ := by abel
    rwa [e1]
  have hq1' : HasAffineCoordinates₂ (p₁ + t + (q₀ - (p₀ + t))) a₁ b₁ := by
    have e1 : p₁ + t + (q₀ - (p₀ + t)) = q₁ := by
      have e2 : q₁ = q₀ + (p₁ - p₀) := by rw [hd]; abel
      rw [e2]; abel
    rwa [e1]
  have T2 := h1 r O S K D C la x y e ρ₀ H (p₀ + t) (p₁ + t) (q₀ - (p₀ + t)) m₀ n₀ m₁ n₁ xs ys a₀ b₀ a₁ b₁ hm hm1' hs hq0' hq1'
    hbm hbq hmx hmy hxq hyq hgs
  have e3 : C.toCe.cl (ChordUnit C x y x₀ y₀ x₁ y₁) - C.toCe.cl (ChordUnit C x y a₀ b₀ a₁ b₁) =
    (C.toCe.cl (ChordUnit C x y x₀ y₀ x₁ y₁) - C.toCe.cl (ChordUnit C x y m₀ n₀ m₁ n₁)) +
      (C.toCe.cl (ChordUnit C x y m₀ n₀ m₁ n₁) - C.toCe.cl (ChordUnit C x y a₀ b₀ a₁ b₁)) := by abel
  rw [e3]; exact add_mem T1 T2

end PadicSections.G.LocalCurveModels
