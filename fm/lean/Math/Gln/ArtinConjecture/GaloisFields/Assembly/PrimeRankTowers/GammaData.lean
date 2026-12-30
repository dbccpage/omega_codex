import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.Families
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.PW
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW

structure WeightMassData {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) where
  ω : Fam Tw → (base T).Form → ℂ → ℂ
  mass : ∀ i, Mem Tw i → ℝ

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K}

def worldOfWeightMass (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw) :
    TowerWithFamilies (base T) := world T Tw n gc D.ω D.mass

def ComplexGammaFactor (z : ℂ) : ℂ := 2 * (2 * Real.pi : ℂ) ^ (-z) * Complex.Gamma z

def gamInf {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) (P : NumberField.InfinitePlace k → Multiset (ℤ × ℂ))
    (s : ℂ) : ℂ :=
  ∏ w : NumberField.InfinitePlace k, ((Tw.l w.embedding ×ˢ P w).map fun x =>
    let m : ℤ := |2 * x.1 + x.2.1|
    Complex.I ^ m.natAbs * ComplexGammaFactor (1 / 2 - s - x.2.2 + (m : ℂ) / 2) / ComplexGammaFactor (1 / 2 + s + x.2.2 + (m : ℂ) / 2)).prod

def PlAx : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k], (places k).HasBoundedNormMultiplicity

def A4true : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (C₁ : ℝ) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw),
    (worldOfWeightMass T Tw n gc D).A4 ⟨A, C₁, C⟩

def G1true : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw),
  BaseField k → Tw.N = 2 * n + 1 → gc.C₀ = T.d * Module.finrank ℚ k → (worldOfWeightMass T Tw n gc D).G1

def PrimeRankSupercuspidalTowerBound : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS), BaseField k → ∀ A : ℕ, 1 ≤ A → ∃ C₁ : ℝ, 1 ≤ C₁ ∧
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ 2 * n + 1 → ∃ g₀ : ℕ, ∀ (Tw : Tower2 k) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants),
    Tw.N = 2 * n + 1 → g₀ ≤ Tw.Gap → ∃ D : WeightMassData T Tw,
      let W := worldOfWeightMass T Tw n gc D
      W.A5 ⟨A, C₁, C⟩ ∧
      (∀ ε > (0 : ℝ), ∃ c : ℝ, 0 < c ∧ ∀ i (t : Mem Tw i),
        c * Tw.T i.1 ^ (-((Tw.N * (Tw.N - 1) : ℕ) / 4 : ℝ) - ε) ≤ D.mass i t)

def CompactGroupMomentBounds : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (c : Consts), ∃ N₀ : ℕ, ∀ (Tw : Tower2 k) (n : ℕ)
  (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw), BaseField k → Tw.N = 2 * n + 1 → N₀ ≤ Tw.N →
  let W := worldOfWeightMass T Tw n gc D
  (∀ v, MeasureTheory.IsProbabilityMeasure (W.hμ v)) ∧ (∀ v, (W.hμ v).IsMulLeftInvariant) ∧
  (∃ K, ∀ i l, 1 ≤ l → ∀ f ∈ W.LenK i l, ∀ g, ‖f g‖ ≤ K * l * W.integralLpNorm 2 f) ∧
  (∀ p ≥ (1 : ℝ), ∀ ε > (0 : ℝ), ∃ K, ∀ i l, 1 ≤ l → ∀ f ∈ W.LenK i l, W.integralLpNorm p f ≤ K * l ^ ε * W.integralLpNorm 1 f) ∧
  ∀ M : ℝ, ∃ K, ∀ i, let ball := {a : (base T).P → ℂ | ∀ p, ‖a p‖ ≤ M * (Places.nm p : ℝ) ^ (-c.ϑ / 2)}
    (∀ a ∈ ball, ‖W.placewiseMean i 1 a‖ ≤ K) ∧ ∀ l, 1 ≤ l → ∀ f ∈ W.LenK i l,
      TendstoUniformlyOn (fun t a => W.meanTr i f t a) (W.placewiseMean i f) atTop ball ∧
      ∀ a ∈ ball, ∀ x ≥ (0 : ℝ), Summable (fun p => ‖Places.sh a x p‖ ^ 2) →
        ‖W.placewiseMean i f a‖ ≤ K * W.integralLpNorm 2 f * l ^ x * Real.exp (Places.nsq (Places.sh a x) / 2)

def OftenTrue : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K), BaseField' k → H' k k' L K (hS.le1.trans hS.le2) → ∀ T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS,
  ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ 2 * n + 1 ∧ ∀ g₀ : ℕ, ∃ (Tw : Tower2 k) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants), Tw.N = 2 * n + 1 ∧
    g₀ ≤ Tw.Gap ∧ gc.C₀ = T.d * Module.finrank ℚ k ∧ gc.d = T.d ∧ ∀ D : WeightMassData T Tw,
      (∀ ε > (0 : ℝ), ∃ c : ℝ, 0 < c ∧ ∀ i (t : Mem Tw i),
        c * Tw.T i.1 ^ (-((Tw.N * (Tw.N - 1) : ℕ) / 4 : ℝ) - ε) ≤ D.mass i t) →
      (worldOfWeightMass T Tw n gc D).Often
end ArtinGalois.PW
