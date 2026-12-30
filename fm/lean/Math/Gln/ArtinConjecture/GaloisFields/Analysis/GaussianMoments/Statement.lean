import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.GammaData
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.PW
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW

def HaarProbabilityClause : Prop := PlAx → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (c : Consts), ∃ N₀ : ℕ, ∀ (Tw : Tower2 k) (n : ℕ)
  (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw), BaseField k → Tw.N = 2 * n + 1 → N₀ ≤ Tw.N →
  let W := worldOfWeightMass T Tw n gc D
  (∀ v, MeasureTheory.IsProbabilityMeasure (W.hμ v)) ∧ (∀ v, (W.hμ v).IsMulLeftInvariant)
def SupNormBoundClause : Prop := PlAx → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (c : Consts), ∃ N₀ : ℕ, ∀ (Tw : Tower2 k) (n : ℕ)
  (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw), BaseField k → Tw.N = 2 * n + 1 → N₀ ≤ Tw.N →
  let W := worldOfWeightMass T Tw n gc D
  ∃ K, ∀ i l, 1 ≤ l → ∀ f ∈ W.LenK i l, ∀ g, ‖f g‖ ≤ K * l * W.integralLpNorm 2 f
def FirstCompactGroupLemmaClause : Prop := PlAx → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (c : Consts), ∃ N₀ : ℕ, ∀ (Tw : Tower2 k) (n : ℕ)
  (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw), BaseField k → Tw.N = 2 * n + 1 → N₀ ≤ Tw.N →
  let W := worldOfWeightMass T Tw n gc D
  ∀ p ≥ (1 : ℝ), ∀ ε > (0 : ℝ), ∃ K, ∀ i l, 1 ≤ l → ∀ f ∈ W.LenK i l, W.integralLpNorm p f ≤ K * l ^ ε * W.integralLpNorm 1 f
def SecondCompactGroupLemmaClause : Prop := PlAx → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (c : Consts), ∃ N₀ : ℕ, ∀ (Tw : Tower2 k) (n : ℕ)
  (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw), BaseField k → Tw.N = 2 * n + 1 → N₀ ≤ Tw.N →
  let W := worldOfWeightMass T Tw n gc D
  ∀ M : ℝ, ∃ K, ∀ i, let ball := {a : (base T).P → ℂ | ∀ p, ‖a p‖ ≤ M * (Places.nm p : ℝ) ^ (-c.ϑ / 2)}
    (∀ a ∈ ball, ‖W.placewiseMean i 1 a‖ ≤ K) ∧ ∀ l, 1 ≤ l → ∀ f ∈ W.LenK i l,
      TendstoUniformlyOn (fun t a => W.meanTr i f t a) (W.placewiseMean i f) atTop ball ∧
      ∀ a ∈ ball, ∀ x ≥ (0 : ℝ), Summable (fun p => ‖Places.sh a x p‖ ^ 2) →
        ‖W.placewiseMean i f a‖ ≤ K * W.integralLpNorm 2 f * l ^ x * Real.exp (Places.nsq (Places.sh a x) / 2)
def CompactGroupMomentBoundsOfClauses : Prop := HaarProbabilityClause → SupNormBoundClause → FirstCompactGroupLemmaClause → SecondCompactGroupLemmaClause → PlAx → CompactGroupMomentBounds
end ArtinGalois.PW
