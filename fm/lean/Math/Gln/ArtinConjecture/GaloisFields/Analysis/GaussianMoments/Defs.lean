import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianMoments.Statement
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.GaussianLocalMoments
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies
section abstract
variable {B : Base} (W : TowerWithFamilies B)
def loc (v : B.V) (a : B.P → ℂ) : B.P → ℂ := fun p => if pl p = v then a p else 0
def associatedPoint (v : B.V) (h : grp W.n (B.split v)) : W.K := Function.update (fun _ => 1) v h
def LocalGroupFactor (i : W.Fam) (v : B.V) (a : B.P → ℂ) (h : grp W.n (B.split v)) : ℂ := W.NormalizedExponentialFunction i (loc v a) (associatedPoint W v h)
def zs (b : B.P → ℂ) (z : ℂ) : B.P → ℂ := fun p => b p * z ^ deg p
def phi (i : W.Fam) (v : B.V) (b : B.P → ℂ) (z : ℂ) : ℂ := ∫ h, LocalGroupFactor W i v (zs b z) h ∂W.hμ v
def LocalMeanExpansion : Prop := ∀ (i : W.Fam) (v : B.V) (b : B.P → ℂ) (F : Finset B.P), (∀ p, b p ≠ 0 → p ∈ F) →
  ∃ C, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖phi W i v b z - 1‖ ≤ C * ‖z‖ ^ (W.n + 1)
def GaussianMomentBallBound (c : Consts) : Prop := ∀ M : ℝ, ∃ K, ∀ i,
  let ball := {a : B.P → ℂ | ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)}
  ∀ l, 1 ≤ l → ∀ f ∈ W.LenK i l, ∀ a ∈ ball, ∀ x ≥ (0 : ℝ), Summable (fun p => ‖sh a x p‖ ^ 2) →
    ‖W.placewiseMean i f a‖ ≤ K * W.integralLpNorm 2 f * l ^ x * Real.exp (nsq (sh a x) / 2)
end abstract
open ArtinGalois.PW DworkFamily.St ArtinGalois.FieldTowers NumberField
def LocalHaarProbabilities : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw),
  ∀ v, IsProbabilityMeasure ((worldOfWeightMass T Tw n gc D).hμ v)
def LowDegreeMomentsGaussian : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw),
  (∀ v, IsProbabilityMeasure ((worldOfWeightMass T Tw n gc D).hμ v)) → LocalMeanExpansion (worldOfWeightMass T Tw n gc D)
def LargeRankCauchySchwarzBound : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (c : Consts), ∃ N₀ : ℕ, ∀ (Tw : Tower2 k) (n : ℕ)
  (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw), BaseField k → Tw.N = 2 * n + 1 → N₀ ≤ Tw.N →
  GaussianMomentBallBound (worldOfWeightMass T Tw n gc D) c
def MomentLemmaOfLargeRankBound : Prop := LocalHaarProbabilities → LowDegreeMomentsGaussian → LargeRankCauchySchwarzBound → ArtinGalois.PW.SecondCompactGroupLemmaClause
end ArtinGalois.GaussianLocalMoments
